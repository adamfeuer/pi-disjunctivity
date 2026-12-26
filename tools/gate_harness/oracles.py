# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Exact-arithmetic, symbolic CAS (SymPy/mpmath), and optional GP/Z3 oracle adapters.

Operates strictly in pre-Lean discovery layers (Gate 0 / Gate 1). Optional local
binaries (`gp` for Pari/GP and `z3` for Z3 SMT) fall back cleanly to pure-Python
and SymPy exact arithmetic when absent, malformed, or timing out; live `gp`/`z3`
compatibility is qualified as optional until verified on a host where those binaries
are installed. Every oracle call emits a complete, replayable OracleReceipt.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import subprocess
import time
from typing import Any, Sequence

import mpmath
import sympy as sp
from sympy.ntheory.primetest import isprime
from sympy.ntheory.residue_ntheory import n_order

FINITE_EVIDENCE_CAVEAT = (
    "Pre-Lean Gate 1 computational receipt only; finite-scale exact or interval "
    "calculations never establish universal visitation (V) or asymptotic proof claims."
)

SCRIPT_PATH = str(Path(__file__).resolve().relative_to(Path(__file__).resolve().parents[2]))
MAX_SUBPROCESS_OUTPUT_BYTES = 65_536
DECIMAL_FORMAT_BIT_LIMIT = 8192  # ~2466 decimal digits, safely below Python's 4300-digit default limit
MAX_DENOM_POWER = 256


class OracleResourceLimitError(RuntimeError):
    """Raised when an oracle input or subprocess output exceeds a configured resource bound."""


def format_exact_int(value: int, decimal_bit_limit: int = DECIMAL_FORMAT_BIT_LIMIT) -> int | str:
    """Return `int` below `decimal_bit_limit`, or reversible `"0x..."` hex string above it (`D10`, `D31`).

    Rejects `bool` and non-`int` inputs (`D31`) so scale or configuration parameters
    are never silently coerced (`True -> 1`, `1.5 -> 1`). Keeps normal-sized receipt
    integers as native JSON `int` values while preventing `json.dumps` from exceeding
    Python's 4,300-digit `int_max_str_digits` cap on huge integers.
    """
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"Expected int (not bool), got {type(value).__name__}: {value!r}")
    if abs(value).bit_length() <= decimal_bit_limit:
        return value
    return f"-0x{(-value):x}" if value < 0 else f"0x{value:x}"


def sanitize_large_ints(obj: Any, decimal_bit_limit: int = DECIMAL_FORMAT_BIT_LIMIT) -> Any:
    """Recursively format any Python `int` (excluding `bool`) above `decimal_bit_limit` bits (`D10`)."""
    if isinstance(obj, bool):
        return obj
    if isinstance(obj, int):
        return format_exact_int(obj, decimal_bit_limit)
    if isinstance(obj, Fraction):
        return format_exact_rational(obj, decimal_bit_limit)
    if isinstance(obj, dict):
        return {
            (
                str(format_exact_int(k, decimal_bit_limit))
                if isinstance(k, int) and not isinstance(k, bool)
                else k
            ): sanitize_large_ints(v, decimal_bit_limit)
            for k, v in obj.items()
        }
    if isinstance(obj, (list, tuple)):
        return [sanitize_large_ints(v, decimal_bit_limit) for v in obj]
    return obj


def _require_int(value: Any, name: str, *, min_value: int | None = None) -> int:
    """Validate that `value` is a genuine `int` (rejecting `bool` and `float`) (`D31`, `I30`)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be an int (not {type(value).__name__}), got {value!r}")
    if min_value is not None and value < min_value:
        raise ValueError(f"{name} must be >= {format_exact_int(min_value)}, got {format_exact_int(value)}")
    return value


def parse_exact_int(value: int | str) -> int:
    """Inverse of `format_exact_int`, accepting `int`, decimal string, or `"0x..."` hex string."""
    if isinstance(value, bool):
        raise TypeError(f"Expected int or str (not bool), got {value!r}")
    if isinstance(value, int):
        return value
    if not isinstance(value, str):
        raise TypeError(f"Expected int or str, got {type(value).__name__}: {value!r}")
    return int(value.strip(), 0)


def format_exact_rational(value: int | Fraction, decimal_bit_limit: int = DECIMAL_FORMAT_BIT_LIMIT) -> str:
    """Serialize an exact int or Fraction reversibly without hitting Python's 4300-digit decimal cap.

    Uses standard decimal `"num/den"` (or `"num"`) when both bit-lengths are <= `decimal_bit_limit`,
    switching to `O(bit_length)` hexadecimal `"0x.../0x..."` representation for huge integers
    (such as `r = 3`, `N = 1953` accelerated shadows).
    """
    q = Fraction(value)
    num, den = q.numerator, q.denominator
    if max(abs(num).bit_length(), den.bit_length()) <= decimal_bit_limit:
        return str(num) if den == 1 else f"{num}/{den}"
    num_hex = f"-0x{(-num):x}" if num < 0 else f"0x{num:x}"
    if den == 1:
        return num_hex
    return f"{num_hex}/0x{den:x}"


def parse_exact_rational(text: str | int | Fraction) -> Fraction:
    """Inverse of `format_exact_rational`, supporting both decimal and `0x...` hex rational strings."""
    if isinstance(text, bool):
        raise TypeError(f"Expected Fraction, int, or str (not bool), got {text!r}")
    if isinstance(text, Fraction):
        return text
    if isinstance(text, int):
        return Fraction(text, 1)
    s = str(text).strip()
    if "/" not in s:
        return Fraction(int(s, 0), 1)
    num_s, den_s = s.split("/", 1)
    return Fraction(int(num_s.strip(), 0), int(den_s.strip(), 0))


def _validate_affine_target(target_r: Any, target_s: Any) -> tuple[Fraction, Fraction]:
    """Normalize and validate affine target `(r, s)` for `theta = r * pi + s` (`r != 0`) (`D37`)."""
    if isinstance(target_r, bool) or isinstance(target_s, bool):
        raise ValueError("Affine target parameters target_r and target_s cannot be bool")
    if isinstance(target_r, float) and not math.isfinite(target_r):
        raise ValueError(f"target_r must be finite, got {target_r!r}")
    if isinstance(target_s, float) and not math.isfinite(target_s):
        raise ValueError(f"target_s must be finite, got {target_s!r}")
    r_frac = parse_exact_rational(target_r) if isinstance(target_r, str) else Fraction(target_r)
    s_frac = parse_exact_rational(target_s) if isinstance(target_s, str) else Fraction(target_s)
    if r_frac == 0:
        raise ValueError("Affine multiplier r must be nonzero")
    return r_frac, s_frac


@dataclass(frozen=True)
class OracleReceipt:
    """Auditable, replayable receipt for an exact-arithmetic, CAS, or SMT oracle query."""

    operation: str
    backend: str
    requested_backend: str
    fallback_used: bool
    exactness_mode: str
    parameters: dict[str, Any]
    result: Any
    script_path: str = SCRIPT_PATH
    command_output: str | None = None
    caveat: str = FINITE_EVIDENCE_CAVEAT

    def to_dict(self) -> dict[str, Any]:
        return sanitize_large_ints(
            {
                "operation": self.operation,
                "backend": self.backend,
                "requested_backend": self.requested_backend,
                "fallback_used": self.fallback_used,
                "exactness_mode": self.exactness_mode,
                "parameters": self.parameters,
                "result": self.result,
                "script_path": self.script_path,
                "command_output": self.command_output,
                "caveat": self.caveat,
            }
        )


def _terminate_process_group(proc: subprocess.Popen[bytes]) -> None:
    """Terminate an isolated process group without hanging on descendant pipe holders."""
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError, OSError):
        try:
            proc.kill()
        except OSError:
            pass
    for pipe in (proc.stdin, proc.stdout, proc.stderr):
        if pipe is not None:
            try:
                pipe.close()
            except OSError:
                pass
    try:
        proc.wait(timeout=0.5)
    except subprocess.TimeoutExpired:
        pass


def run_bounded_subprocess(
    cmd: Sequence[str],
    stdin_text: str | bytes,
    timeout_sec: float,
    max_output_bytes: int = MAX_SUBPROCESS_OUTPUT_BYTES,
    *,
    deadline_monotonic: float | None = None,
) -> tuple[int, str, str]:
    """Execute a subprocess in its own process group with streaming output caps and single deadline.

    - Accepts either UTF-8 `str` or raw `bytes` on `stdin_text` (`D17`), encoding before `Popen` (`I27`).
    - Accepts an explicit `deadline_monotonic` so caller framing overhead is never added back (`D30`).
    - Places all post-`Popen` selector initialization inside the process-group cleanup boundary (`I27`).
    - Streams `stdin`, `stdout`, and `stderr` in chunks via `selectors` and kills the entire
      process group immediately if output exceeds `max_output_bytes`.
    - Kills the entire process group (`os.killpg`) and closes pipes on deadline expiry
      (including post-`wait()` elapsed verification, `D5`) so background descendants cannot hang.
    """
    if isinstance(timeout_sec, bool) or not isinstance(timeout_sec, (int, float)):
        raise ValueError(f"timeout_sec must be a finite number, got {timeout_sec!r}")
    if not math.isfinite(timeout_sec):
        raise ValueError(f"timeout_sec must be finite, got {timeout_sec!r}")
    if timeout_sec <= 0:
        raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec)
    _require_int(max_output_bytes, "max_output_bytes", min_value=1)

    if deadline_monotonic is not None:
        if (
            isinstance(deadline_monotonic, bool)
            or not isinstance(deadline_monotonic, (int, float))
            or not math.isfinite(deadline_monotonic)
        ):
            raise ValueError(
                f"deadline_monotonic must be a finite number when set, got {deadline_monotonic!r}"
            )

    if isinstance(stdin_text, str):
        in_bytes = stdin_text.encode("utf-8") if stdin_text else b""
    else:
        in_bytes = bytes(stdin_text)

    now_before_spawn = time.monotonic()
    rel_deadline = now_before_spawn + float(timeout_sec)
    deadline = (
        min(rel_deadline, float(deadline_monotonic))
        if deadline_monotonic is not None
        else rel_deadline
    )
    if deadline - now_before_spawn <= 0:
        raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec)

    proc = subprocess.Popen(
        list(cmd),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    sel: selectors.BaseSelector | None = None
    in_view = memoryview(in_bytes)
    in_offset = 0
    out_chunks: list[bytes] = []
    err_chunks: list[bytes] = []
    out_total = 0
    err_total = 0

    def _close_stdin() -> None:
        if proc.stdin is None:
            return
        if sel is not None:
            try:
                sel.unregister(proc.stdin)
            except (KeyError, ValueError, OSError):
                pass
        try:
            proc.stdin.close()
        except OSError:
            pass

    try:
        sel = selectors.DefaultSelector()
        assert proc.stdin is not None and proc.stdout is not None and proc.stderr is not None
        os.set_blocking(proc.stdin.fileno(), False)
        os.set_blocking(proc.stdout.fileno(), False)
        os.set_blocking(proc.stderr.fileno(), False)
        if in_bytes:
            sel.register(proc.stdin, selectors.EVENT_WRITE, "stdin")
        else:
            _close_stdin()
        sel.register(proc.stdout, selectors.EVENT_READ, "stdout")
        sel.register(proc.stderr, selectors.EVENT_READ, "stderr")

        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                _terminate_process_group(proc)
                raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec)

            child_done = proc.poll() is not None
            if child_done and in_offset < len(in_bytes):
                in_offset = len(in_bytes)
                _close_stdin()
                if not sel.get_map():
                    break

            # If the direct child exited and no pipe data is immediately ready, drain once and exit
            # so orphan descendants holding inherited fds cannot stall past child completion.
            wait_slice = 0.02 if child_done else min(0.1, remaining)
            events = sel.select(timeout=wait_slice)
            if not events and child_done:
                break

            for key, _ in events:
                fileobj = key.fileobj
                if key.data == "stdin":
                    try:
                        written = os.write(
                            fileobj.fileno(),
                            in_view[in_offset : in_offset + 16_384],
                        )
                    except BlockingIOError:
                        continue
                    except (BrokenPipeError, OSError):
                        in_offset = len(in_bytes)
                        _close_stdin()
                        continue
                    in_offset += written
                    if in_offset >= len(in_bytes):
                        _close_stdin()
                    continue

                try:
                    chunk = os.read(fileobj.fileno(), 16_384)
                except BlockingIOError:
                    continue
                if not chunk:
                    sel.unregister(fileobj)
                    continue
                if key.data == "stdout":
                    out_total += len(chunk)
                    if out_total > max_output_bytes:
                        _terminate_process_group(proc)
                        raise OracleResourceLimitError(
                            f"Subprocess stdout exceeded {max_output_bytes} bytes"
                        )
                    out_chunks.append(chunk)
                else:
                    err_total += len(chunk)
                    if err_total > max_output_bytes:
                        _terminate_process_group(proc)
                        raise OracleResourceLimitError(
                            f"Subprocess stderr exceeded {max_output_bytes} bytes"
                        )
                    err_chunks.append(chunk)

        remaining = deadline - time.monotonic()
        if remaining <= 0:
            _terminate_process_group(proc)
            raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec)
        try:
            rc = proc.wait(timeout=remaining)
        except subprocess.TimeoutExpired:
            _terminate_process_group(proc)
            raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec) from None
        if time.monotonic() > deadline:
            _terminate_process_group(proc)
            raise subprocess.TimeoutExpired(cmd=list(cmd), timeout=timeout_sec)
    finally:
        if sel is not None:
            sel.close()
        if proc.poll() is None:
            _terminate_process_group(proc)
        else:
            # Ensure any lingering background descendants in the session are cleaned up too.
            _terminate_process_group(proc)

    return (
        rc,
        b"".join(out_chunks).decode("utf-8", errors="replace"),
        b"".join(err_chunks).decode("utf-8", errors="replace"),
    )


def _bbp_term(m: int) -> Fraction:
    return (
        Fraction(4, 8 * m + 1)
        - Fraction(2, 8 * m + 4)
        - Fraction(1, 8 * m + 5)
        - Fraction(1, 8 * m + 6)
    )


def _binary_rational_sum(terms: Sequence[tuple[int, int]]) -> Fraction:
    if not terms:
        return Fraction(0, 1)

    def combine(lo: int, hi: int) -> tuple[int, int]:
        if hi - lo == 1:
            return terms[lo]
        mid = (lo + hi) // 2
        n1, d1 = combine(lo, mid)
        n2, d2 = combine(mid, hi)
        g = math.gcd(d1, d2)
        num = n1 * (d2 // g) + n2 * (d1 // g)
        den = (d1 // g) * d2
        g2 = math.gcd(abs(num), den)
        return (num // g2, den // g2)

    num, den = combine(0, len(terms))
    return Fraction(num, den)


def certified_pi_interval(hex_digits: int = 40) -> tuple[Fraction, Fraction, OracleReceipt]:
    """Return certified rational bounds (lo, hi) with lo < pi < hi and hi - lo <= 16^(-hex_digits)."""
    _require_int(hex_digits, "hex_digits", min_value=1)
    m_terms = hex_digits + 2
    terms = []
    for m in range(m_terms + 1):
        q = _bbp_term(m)
        terms.append((q.numerator, q.denominator * (16 ** m)))
    partial = _binary_rational_sum(terms)
    rem_upper = Fraction(8, 15 * (8 * m_terms + 9) * (16 ** m_terms))
    lo = partial
    hi = partial + rem_upper
    if hi - lo > Fraction(1, 16 ** hex_digits):
        raise AssertionError("Certified pi interval width exceeded target bound")

    iv_ctx = mpmath.iv
    old_prec = iv_ctx.prec
    try:
        iv_ctx.prec = max(128, 4 * hex_digits + 64)
        pi_iv = +iv_ctx.pi
        lo_iv = iv_ctx.mpf(lo.numerator) / iv_ctx.mpf(lo.denominator)
        hi_iv = iv_ctx.mpf(hi.numerator) / iv_ctx.mpf(hi.denominator)
        if lo_iv.a > pi_iv.b or hi_iv.b < pi_iv.a:
            raise AssertionError("Certified rational pi enclosure disagrees with mpmath.iv.pi")
    finally:
        iv_ctx.prec = old_prec

    receipt = OracleReceipt(
        operation="certified_pi_interval",
        backend="python_exact+mpmath_iv",
        requested_backend="python_exact+mpmath_iv",
        fallback_used=False,
        exactness_mode="certified_rational_interval",
        parameters={"hex_digits": hex_digits, "bbp_terms": m_terms + 1},
        result={
            "lo": format_exact_rational(lo),
            "hi": format_exact_rational(hi),
            "max_width_hex_exp": -hex_digits,
        },
    )
    return lo, hi, receipt


def certified_affine_pi_interval(
    r: Fraction = Fraction(1, 1),
    s: Fraction = Fraction(0, 1),
    hex_digits: int = 40,
) -> tuple[Fraction, Fraction, OracleReceipt]:
    """Return certified rational bounds (lo, hi) enclosing theta = r * pi + s (r != 0)."""
    r, s = _validate_affine_target(r, s)
    _require_int(hex_digits, "hex_digits", min_value=1)
    abs_num = abs(r.numerator)
    den = r.denominator
    bit_upper = abs_num.bit_length() - (den.bit_length() - 1)
    extra_hex = max(0, (bit_upper + 3) // 4) + 2
    pi_lo, pi_hi, _ = certified_pi_interval(hex_digits + extra_hex)
    if r > 0:
        lo, hi = r * pi_lo + s, r * pi_hi + s
    else:
        lo, hi = r * pi_hi + s, r * pi_lo + s
    if hi - lo > Fraction(1, 16 ** hex_digits):
        raise AssertionError("Certified affine pi interval width exceeded 16^(-hex_digits)")
    receipt = OracleReceipt(
        operation="certified_affine_pi_interval",
        backend="python_exact+mpmath_iv",
        requested_backend="python_exact+mpmath_iv",
        fallback_used=False,
        exactness_mode="certified_rational_interval",
        parameters={
            "r": format_exact_rational(r),
            "s": format_exact_rational(s),
            "hex_digits": hex_digits,
        },
        result={
            "lo": format_exact_rational(lo),
            "hi": format_exact_rational(hi),
            "max_width_hex_exp": -hex_digits,
        },
    )
    return lo, hi, receipt


def dyadic_odd_split(q: int) -> tuple[int, int, int]:
    """Split q > 0 into q = 2^a * q_odd with q_odd odd; return (a, q_odd, ceil(a / 4))."""
    _require_int(q, "q", min_value=1)
    tz = (q & -q).bit_length() - 1
    q_odd = q >> tz
    preperiod_16 = (tz + 3) // 4
    return tz, q_odd, preperiod_16


def padic_valuation(x: int | Fraction, p: int) -> tuple[int, OracleReceipt]:
    """Compute the exact p-adic valuation v_p(x) for prime p >= 2 and nonzero int/Fraction x.

    Uses `format_exact_rational` so huge rational shadows (e.g. > 4,300 decimal digits at
    anchor `r = 3`, `N = 1953`) serialize reversibly in hexadecimal without hitting
    `sys.get_int_max_str_digits()`.
    """
    _require_int(p, "p", min_value=2)
    if not isprime(p):
        raise ValueError(f"p must be prime, got {format_exact_int(p)}")
    q = Fraction(x)
    if q == 0:
        raise ValueError("p-adic valuation of 0 is +infinity (unsupported finite int return)")

    def _val_int(n: int) -> int:
        n = abs(n)
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v

    val = _val_int(q.numerator) - _val_int(q.denominator)
    receipt = OracleReceipt(
        operation="padic_valuation",
        backend="python_exact",
        requested_backend="python_exact",
        fallback_used=False,
        exactness_mode="exact_rational",
        parameters={"x": format_exact_rational(q), "p": format_exact_int(p)},
        result=format_exact_int(val),
    )
    return val, receipt


def _is_minimal_multiplicative_order(base: int, modulus: int, candidate_order: int) -> bool:
    """Certify that 1 <= candidate_order < modulus is the minimal multiplicative order mod modulus."""
    if modulus <= 1:
        return candidate_order == 1
    # ord_M(b) <= phi(M) <= M - 1; bounding candidate_order < modulus prevents unbounded factorint calls.
    if not (1 <= candidate_order < modulus):
        return False
    if pow(base, candidate_order, modulus) != 1:
        return False
    for prime_div in sp.factorint(candidate_order):
        if pow(base, candidate_order // int(prime_div), modulus) == 1:
            return False
    return True


def multiplicative_order(
    base: int,
    modulus: int,
    *,
    prefer_gp: bool = True,
    gp_binary: str | None = None,
    timeout_sec: float = 5.0,
    max_modulus_bits: int = 256,
) -> tuple[int, OracleReceipt]:
    """Compute ord_{modulus}(base) = min{t >= 1 : base^t == 1 (mod modulus)}."""
    _require_int(base, "base", min_value=1)
    _require_int(modulus, "modulus", min_value=1)
    _require_int(max_modulus_bits, "max_modulus_bits", min_value=1)
    if math.gcd(base, modulus) != 1:
        raise ValueError(
            f"base={format_exact_int(base)} and modulus={format_exact_int(modulus)} are not coprime"
        )
    if modulus.bit_length() > max_modulus_bits:
        raise OracleResourceLimitError(
            f"modulus bit_length {modulus.bit_length()} exceeds max_modulus_bits={max_modulus_bits}"
        )
    requested = "pari_gp" if prefer_gp else "sympy_exact"
    base_serialized = format_exact_int(base)
    mod_str = format_exact_rational(modulus)
    if modulus == 1:
        receipt = OracleReceipt(
            operation="multiplicative_order",
            backend="python_exact",
            requested_backend=requested,
            fallback_used=False,
            exactness_mode="exact_rational",
            parameters={
                "base": base_serialized,
                "modulus": mod_str,
                "max_modulus_bits": max_modulus_bits,
            },
            result=1,
        )
        return 1, receipt

    fallback_used = False
    gp_output: str | None = None
    if prefer_gp:
        gp_path = gp_binary if gp_binary is not None else shutil.which("gp")
        if gp_path:
            try:
                base_mod = base % modulus
                rc, stdout_s, _ = run_bounded_subprocess(
                    [gp_path, "-q", "-f"],
                    f"print(znorder(Mod({base_mod},{modulus})));quit\n",
                    timeout_sec=timeout_sec,
                )
                gp_output = stdout_s.strip()
                nonempty = [ln.strip() for ln in gp_output.splitlines() if ln.strip()]
                if rc == 0 and nonempty and len(nonempty[-1]) <= max_modulus_bits:
                    order = int(nonempty[-1])
                    if _is_minimal_multiplicative_order(base, modulus, order):
                        receipt = OracleReceipt(
                            operation="multiplicative_order",
                            backend="pari_gp",
                            requested_backend="pari_gp",
                            fallback_used=False,
                            exactness_mode="exact_rational",
                            parameters={
                                "base": base_serialized,
                                "modulus": mod_str,
                                "max_modulus_bits": max_modulus_bits,
                            },
                            result=order,
                            command_output=gp_output,
                        )
                        return order, receipt
            except (OSError, subprocess.SubprocessError, ValueError, OracleResourceLimitError):
                pass
        fallback_used = True

    order = int(n_order(base, modulus))
    receipt = OracleReceipt(
        operation="multiplicative_order",
        backend="sympy_exact",
        requested_backend=requested,
        fallback_used=fallback_used,
        exactness_mode="exact_rational",
        parameters={
            "base": base_serialized,
            "modulus": mod_str,
            "max_modulus_bits": max_modulus_bits,
        },
        result=order,
        command_output=gp_output,
    )
    return order, receipt


def _exact_euclidean_cf(q: Fraction, max_terms: int) -> list[int]:
    out: list[int] = []
    num, den = q.numerator, q.denominator
    while den != 0 and len(out) < max_terms:
        a = num // den
        out.append(a)
        num, den = den, num - a * den
    return out


def continued_fraction_convergents(
    value: Fraction,
    max_terms: int = 20,
    *,
    prefer_gp: bool = True,
    gp_binary: str | None = None,
    timeout_sec: float = 5.0,
) -> tuple[list[int], list[Fraction], OracleReceipt]:
    """Compute exact continued-fraction partial quotients and convergents of a rational."""
    _require_int(max_terms, "max_terms", min_value=1)
    q = Fraction(value)
    requested = "pari_gp" if prefer_gp else "python_exact"
    fallback_used = False
    backend = "python_exact"
    gp_output: str | None = None
    expected_quotients = _exact_euclidean_cf(q, max_terms)
    quotients: list[int] | None = None
    routing_note: str | None = None

    if prefer_gp and max(abs(q.numerator).bit_length(), q.denominator.bit_length(), max_terms.bit_length()) <= 8192:
        gp_path = gp_binary if gp_binary is not None else shutil.which("gp")
        if gp_path:
            try:
                expr = f"print(contfrac({q.numerator}/{q.denominator},,{max_terms}));quit\n"
                rc, stdout_s, _ = run_bounded_subprocess(
                    [gp_path, "-q", "-f"],
                    expr,
                    timeout_sec=timeout_sec,
                )
                gp_output = stdout_s.strip()
                if rc == 0:
                    match = re.search(r"\[([0-9,\-\s]+)\]", gp_output)
                    if match:
                        parsed = [
                            int(tok.strip())
                            for tok in match.group(1).split(",")
                            if tok.strip()
                        ]
                        if parsed == expected_quotients:
                            quotients = parsed
                            backend = "pari_gp"
            except (OSError, subprocess.SubprocessError, ValueError, OracleResourceLimitError):
                quotients = None
        if quotients is None:
            fallback_used = True
    elif prefer_gp:
        # I23: Explicit size-based bypass sets `fallback_used=True` with provenance note.
        fallback_used = True
        routing_note = "bypassed_pari_gp_input_exceeds_8192_bits"

    if quotients is None:
        quotients = expected_quotients

    convergents: list[Fraction] = []
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    for a in quotients:
        p_cur = a * p_prev1 + p_prev2
        q_cur = a * q_prev1 + q_prev2
        convergents.append(Fraction(p_cur, q_cur))
        p_prev2, p_prev1 = p_prev1, p_cur
        q_prev2, q_prev1 = q_prev1, q_cur

    cf_params: dict[str, Any] = {
        "value": format_exact_rational(q),
        "max_terms": format_exact_int(max_terms),
    }
    if routing_note is not None:
        cf_params["backend_routing_note"] = routing_note

    receipt = OracleReceipt(
        operation="continued_fraction_convergents",
        backend=backend,
        requested_backend=requested,
        fallback_used=fallback_used,
        exactness_mode="exact_rational",
        parameters=cf_params,
        result={
            "quotients": [format_exact_int(a) for a in quotients],
            "convergents": [format_exact_rational(c) for c in convergents],
        },
        command_output=gp_output,
    )
    return quotients, convergents, receipt


def exact_wronskian_and_rank(
    rows: Sequence[Sequence[int | Fraction]],
) -> tuple[dict[str, Any], OracleReceipt]:
    """Compute exact rank, square rational determinant `W`, cleared determinant, and row GCDs via SymPy (`D33`).

    For each rational row `r_i`, let `L_i = lcm_{j} den(r_{i,j})` and `cleared_i = L_i * r_i in Z^n`.
    Then `cleared_row_gcds[i] = gcd(cleared_i)` divides the denominator-cleared integer determinant
    `cleared_determinant = (prod_i L_i) * det(rows)` (which equals `det(rows)` when all entries are integers).
    """
    if not rows or not rows[0]:
        raise ValueError("Matrix rows must be non-empty")
    ncols = len(rows[0])
    if any(len(r) != ncols for r in rows):
        raise ValueError("All matrix rows must have equal length")

    frac_rows = [[Fraction(entry) for entry in row] for row in rows]
    sp_rows = [[sp.Rational(f.numerator, f.denominator) for f in row] for row in frac_rows]
    mat = sp.Matrix(sp_rows)
    rank = int(mat.rank())
    det_val: Fraction | None = None
    if mat.rows == mat.cols:
        det_sp = sp.Rational(mat.det())
        det_val = Fraction(int(det_sp.p), int(det_sp.q))

    row_lcms: list[int] = []
    row_int_gcds: list[int | None] = []
    cleared_row_gcds: list[int] = []
    for frow in frac_rows:
        lcm_den = 1
        for f in frow:
            lcm_den = math.lcm(lcm_den, f.denominator)
        row_lcms.append(lcm_den)
        cleared = [int(f * lcm_den) for f in frow]
        cg = 0
        for val in cleared:
            cg = math.gcd(cg, abs(val))
        cleared_row_gcds.append(cg)
        if all(f.denominator == 1 for f in frow):
            row_int_gcds.append(cg)
        else:
            row_int_gcds.append(None)

    cleared_det_int: int | None = None
    if det_val is not None:
        lcm_prod = math.prod(row_lcms)
        cleared_det_frac = det_val * lcm_prod
        assert cleared_det_frac.denominator == 1
        cleared_det_int = int(cleared_det_frac.numerator)

    det_str = format_exact_rational(det_val) if det_val is not None else None
    cleared_det_serialized = (
        format_exact_int(cleared_det_int) if cleared_det_int is not None else None
    )
    serialized_row_int_gcds = [
        format_exact_int(g) if g is not None else None for g in row_int_gcds
    ]
    serialized_cleared_gcds = [format_exact_int(g) for g in cleared_row_gcds]
    summary = {
        "shape": [mat.rows, mat.cols],
        "rank": rank,
        "determinant": det_str,
        "determinant_fraction": det_val,
        "cleared_determinant": cleared_det_serialized,
        "nonvanishing_determinant": (det_val != 0) if det_val is not None else None,
        "row_integer_gcds": row_int_gcds,
        "cleared_row_gcds": cleared_row_gcds,
    }
    receipt = OracleReceipt(
        operation="exact_wronskian_and_rank",
        backend="sympy_exact",
        requested_backend="sympy_exact",
        fallback_used=False,
        exactness_mode="exact_symbolic",
        parameters={
            "shape": [mat.rows, mat.cols],
            "rows": [[format_exact_rational(f) for f in row] for row in frac_rows],
        },
        result={
            "shape": [mat.rows, mat.cols],
            "rank": rank,
            "determinant": det_str,
            "cleared_determinant": cleared_det_serialized,
            "nonvanishing_determinant": (det_val != 0) if det_val is not None else None,
            "row_integer_gcds": serialized_row_int_gcds,
            "cleared_row_gcds": serialized_cleared_gcds,
        },
    )
    return summary, receipt


def _poly_in_u_minus_1(coeffs_in_t: Sequence[Fraction]) -> list[Fraction]:
    """Given P(t) = sum_k c_k t^k, return coefficients of P(u - 1) = sum_j d_j u^j."""
    if not coeffs_in_t:
        return [Fraction(0, 1)]
    deg = len(coeffs_in_t) - 1
    out = [Fraction(0, 1)] * (deg + 1)
    for k, c_k in enumerate(coeffs_in_t):
        if c_k == 0:
            continue
        for j in range(k + 1):
            sign = -1 if ((k - j) % 2 == 1) else 1
            out[j] += c_k * sign * math.comb(k, j)
    return out


def rational_period_integral_pi(
    numerator_poly_coeffs: Sequence[int | Fraction],
    denom_power: int = 1,
    *,
    max_denom_power: int = MAX_DENOM_POWER,
) -> tuple[Fraction, Fraction, Fraction, OracleReceipt]:
    """Evaluate I = int_0^1 (sum_{k=0}^d c_k x^k) / (1 + x^2)^m dx = A * pi - B + C * log(2)."""
    _require_int(denom_power, "denom_power", min_value=1)
    _require_int(max_denom_power, "max_denom_power", min_value=1)
    if denom_power > max_denom_power:
        raise OracleResourceLimitError(
            f"denom_power={format_exact_int(denom_power)} exceeds max_denom_power={format_exact_int(max_denom_power)}"
        )
    if not numerator_poly_coeffs:
        raise ValueError("numerator_poly_coeffs must be non-empty")

    coeffs = [Fraction(c) for c in numerator_poly_coeffs]
    even_t = coeffs[0::2]
    odd_t = coeffs[1::2]

    e_u = _poly_in_u_minus_1(even_t)
    o_u = _poly_in_u_minus_1(odd_t) if odd_t else []

    j_pi = [Fraction(0, 1)] * (denom_power + 1)
    j_rat = [Fraction(0, 1)] * (denom_power + 1)
    j_pi[1] = Fraction(1, 4)
    j_rat[1] = Fraction(0, 1)
    for r in range(1, denom_power):
        factor = Fraction(2 * r - 1, 2 * r)
        j_pi[r + 1] = factor * j_pi[r]
        j_rat[r + 1] = factor * j_rat[r] + Fraction(1, 2 * r * (2 ** r))

    a_pi = Fraction(0, 1)
    const_rat = Fraction(0, 1)
    c_log2 = Fraction(0, 1)

    for j, e_j in enumerate(e_u):
        if e_j == 0:
            continue
        if j < denom_power:
            r = denom_power - j
            a_pi += e_j * j_pi[r]
            const_rat += e_j * j_rat[r]
        else:
            p_deg = j - denom_power
            poly_int = sum(
                Fraction(math.comb(p_deg, s), 2 * s + 1) for s in range(p_deg + 1)
            )
            const_rat += e_j * poly_int

    for j, o_j in enumerate(o_u):
        if o_j == 0:
            continue
        exp = j - denom_power + 1
        if exp == 0:
            c_log2 += o_j * Fraction(1, 2)
        else:
            two_pow = Fraction(2 ** exp, 1) if exp > 0 else Fraction(1, 2 ** (-exp))
            const_rat += o_j * (two_pow - 1) / (2 * exp)

    b_rat = -const_rat
    receipt = OracleReceipt(
        operation="rational_period_integral_pi",
        backend="python_exact",
        requested_backend="python_exact",
        fallback_used=False,
        exactness_mode="exact_rational",
        parameters={
            "degree": len(coeffs) - 1,
            "denom_power": denom_power,
            "numerator_poly_coeffs": [format_exact_rational(c) for c in coeffs],
        },
        result={
            "A_pi": format_exact_rational(a_pi),
            "B_rat": format_exact_rational(b_rat),
            "C_log2": format_exact_rational(c_log2),
            "approximant_B_over_A": (
                format_exact_rational(b_rat / a_pi) if (a_pi != 0 and c_log2 == 0) else None
            ),
        },
    )
    return a_pi, b_rat, c_log2, receipt


def pade_rational_approximant(
    series_coeffs: Sequence[int | Fraction],
    p_deg: int,
    q_deg: int,
    eval_point: Fraction | None = None,
) -> tuple[dict[str, Any], OracleReceipt]:
    """Compute exact [p_deg / q_deg] Pade approximant P(z) / Q(z) with Q(0) = 1 via SymPy."""
    _require_int(p_deg, "p_deg", min_value=0)
    _require_int(q_deg, "q_deg", min_value=0)
    needed = p_deg + q_deg + 1
    if len(series_coeffs) < needed:
        raise ValueError(f"Need at least {needed} series coefficients, got {len(series_coeffs)}")

    frac_series = [Fraction(v) for v in series_coeffs[:needed]]
    c = [sp.Rational(f.numerator, f.denominator) for f in frac_series]
    underdetermined = False
    if q_deg == 0:
        q_coeffs = [sp.Rational(1)]
    else:
        mat_rows = []
        rhs_rows = []
        for k in range(p_deg + 1, p_deg + q_deg + 1):
            row = [c[k - j] if (k - j) >= 0 else sp.Rational(0) for j in range(1, q_deg + 1)]
            mat_rows.append(row)
            rhs_rows.append([-c[k]])
        mat = sp.Matrix(mat_rows)
        rhs = sp.Matrix(rhs_rows)
        try:
            sol, params = mat.gauss_jordan_solve(rhs)
        except ValueError as exc:
            raise ValueError(
                "Inconsistent Toeplitz system: normalized Q(0)=1 Pade approximant does not exist"
            ) from exc
        if len(params) > 0:
            underdetermined = True
            subs_zero = {param: sp.Rational(0) for param in params}
            sol = sol.subs(subs_zero)
        q_coeffs = [sp.Rational(1)] + [sp.Rational(sol[idx, 0]) for idx in range(q_deg)]

    p_coeffs = []
    for k in range(p_deg + 1):
        acc = sp.Rational(0)
        for j in range(min(k, q_deg) + 1):
            acc += q_coeffs[j] * c[k - j]
        p_coeffs.append(acc)

    for k in range(needed):
        qk_sum = sum(q_coeffs[j] * c[k - j] for j in range(min(k, q_deg) + 1))
        pk = p_coeffs[k] if k <= p_deg else sp.Rational(0)
        if pk != qk_sum:
            raise AssertionError(f"Pade formal power-series check failed at z^{k}")

    p_fracs = [Fraction(int(v.p), int(v.q)) for v in p_coeffs]
    q_fracs = [Fraction(int(v.p), int(v.q)) for v in q_coeffs]

    eval_val: Fraction | None = None
    if eval_point is not None:
        z0 = Fraction(eval_point)
        p_val = sum(p_fracs[k] * (z0 ** k) for k in range(p_deg + 1))
        q_val = sum(q_fracs[j] * (z0 ** j) for j in range(q_deg + 1))
        if q_val == 0:
            raise ZeroDivisionError("Pade denominator vanishes at eval_point")
        eval_val = p_val / q_val

    payload = {
        "p_coeffs": p_fracs,
        "q_coeffs": q_fracs,
        "underdetermined_canonical": underdetermined,
        "evaluated": eval_val,
    }
    receipt = OracleReceipt(
        operation="pade_rational_approximant",
        backend="sympy_exact",
        requested_backend="sympy_exact",
        fallback_used=False,
        exactness_mode="exact_symbolic",
        parameters={
            "series_coeffs": [format_exact_rational(f) for f in frac_series],
            "p_deg": p_deg,
            "q_deg": q_deg,
            "eval_point": format_exact_rational(eval_point) if eval_point is not None else None,
        },
        result={
            "p_coeffs": [format_exact_rational(v) for v in p_fracs],
            "q_coeffs": [format_exact_rational(v) for v in q_fracs],
            "underdetermined_canonical": underdetermined,
            "evaluated": format_exact_rational(eval_val) if eval_val is not None else None,
        },
    )
    return payload, receipt


def check_shift_pattern_feasibility(
    modulus: int,
    base: int,
    shifts: Sequence[int],
    forbidden_intervals_mod: Sequence[tuple[int, int]],
    *,
    prefer_z3: bool = True,
    z3_binary: str | None = None,
    timeout_sec: float = 5.0,
    max_python_domain: int = 250_000,
    trust_unverified_external_unsat: bool = False,
) -> tuple[dict[str, Any], OracleReceipt]:
    """Check whether some x in {0, ..., modulus - 1} avoids all forbidden residue intervals.

    - Any `sat` witness returned by `z3` is verified directly in Python.
    - When `z3` returns `unsat` (note: no `(get-value ...)` is issued in the initial
      satisfiability query so a live `z3` binary never errors on `unsat`), if
      `modulus <= max_python_domain` and `trust_unverified_external_unsat=False` (the
      default), `unsat` is exhaustively cross-checked in Python so a faulty external
      `unsat` cannot produce a false `feasible=False` verdict (`D12`).
    - If `modulus > max_python_domain` and `z3` returns `unsat` without
      `trust_unverified_external_unsat=True`, `feasible` is reported as `None`
      (`verification = "unresolved_unverified_external_unsat"`) rather than an
      unverified `False`.
    """
    _require_int(modulus, "modulus", min_value=1)
    _require_int(base, "base", min_value=1)
    _require_int(max_python_domain, "max_python_domain", min_value=0)
    norm_shifts = sorted({_require_int(t, "shift", min_value=0) for t in shifts})
    norm_intervals: list[tuple[int, int]] = []
    for interval in forbidden_intervals_mod:
        if not isinstance(interval, (tuple, list)) or len(interval) != 2:
            raise ValueError(f"Each forbidden residue interval must be a 2-tuple (lo, hi), got {interval!r}")
        lo = _require_int(interval[0], "interval_lo")
        hi = _require_int(interval[1], "interval_hi")
        if not (0 <= lo <= hi < modulus):
            raise ValueError(
                f"Invalid forbidden residue interval [{format_exact_int(lo)}, {format_exact_int(hi)}] "
                f"for modulus {format_exact_int(modulus)}"
            )
        norm_intervals.append((lo, hi))

    def _is_valid_residue(x: int) -> bool:
        for t in norm_shifts:
            r_t = (x * pow(base, t, modulus)) % modulus
            for lo, hi in norm_intervals:
                if lo <= r_t <= hi:
                    return False
        return True

    requested = "z3_smt" if prefer_z3 else "python_exact"
    modulus_serialized = format_exact_int(modulus)
    base_serialized = format_exact_int(base)
    shifts_serialized = [format_exact_int(t) for t in norm_shifts]
    intervals_serialized = [[format_exact_int(lo), format_exact_int(hi)] for lo, hi in norm_intervals]
    max_domain_serialized = format_exact_int(max_python_domain)
    fallback_used = False
    z3_output: str | None = None

    if prefer_z3 and modulus.bit_length() <= 8192:
        z3_path = z3_binary if z3_binary is not None else shutil.which("z3")
        if z3_path:
            base_lines = [
                "(set-option :produce-models true)",
                "(set-logic QF_LIA)",
                "(declare-const x Int)",
                f"(assert (and (>= x 0) (< x {modulus})))",
            ]
            for idx, t in enumerate(norm_shifts):
                mult = pow(base, t, modulus)
                base_lines.append(f"(declare-const q_{idx} Int)")
                base_lines.append(f"(declare-const r_{idx} Int)")
                base_lines.append(f"(assert (and (>= r_{idx} 0) (< r_{idx} {modulus})))")
                base_lines.append(f"(assert (= (* {mult} x) (+ (* {modulus} q_{idx}) r_{idx})))")
                for lo, hi in norm_intervals:
                    base_lines.append(f"(assert (or (< r_{idx} {lo}) (> r_{idx} {hi})))")

            # Step 1: check-sat alone so live Z3 never emits a `(get-value)` error on `unsat` (`Q3`).
            check_query = "\n".join(base_lines + ["(check-sat)"]) + "\n"
            try:
                rc, stdout_s, _ = run_bounded_subprocess(
                    [z3_path, "-in"],
                    check_query,
                    timeout_sec=timeout_sec,
                )
                z3_output = stdout_s.strip()
                nonempty = [ln.strip() for ln in z3_output.splitlines() if ln.strip()]
                first_line = nonempty[0] if nonempty else ""
                if rc == 0 and first_line == "unsat":
                    if modulus <= max_python_domain and not trust_unverified_external_unsat:
                        # Cross-check across the full `max_python_domain` threshold (`D12`).
                        if any(_is_valid_residue(cand) for cand in range(modulus)):
                            raise ValueError("External z3 reported unsat on a satisfiable domain")
                        res = {
                            "feasible": False,
                            "witness_residue": None,
                            "avoiding_count": 0,
                            "verification": "python_cross_checked_unsat",
                        }
                    elif trust_unverified_external_unsat:
                        res = {
                            "feasible": False,
                            "witness_residue": None,
                            "avoiding_count": None,
                            "verification": "caller_accepted_unverified_external_z3_unsat",
                        }
                    else:
                        res = {
                            "feasible": None,
                            "witness_residue": None,
                            "avoiding_count": None,
                            "verification": "unresolved_unverified_external_unsat",
                        }
                    receipt = OracleReceipt(
                        operation="check_shift_pattern_feasibility",
                        backend="z3_smt",
                        requested_backend="z3_smt",
                        fallback_used=False,
                        exactness_mode="exact_finite_domain",
                        parameters={
                            "modulus": modulus_serialized,
                            "base": base_serialized,
                            "shifts": shifts_serialized,
                            "forbidden_intervals_mod": intervals_serialized,
                            "max_python_domain": max_domain_serialized,
                            "trust_unverified_external_unsat": trust_unverified_external_unsat,
                        },
                        result=res,
                        command_output=z3_output,
                    )
                    return res, receipt

                if rc == 0 and first_line == "sat":
                    # Check if witness was already printed (e.g. by a single-shot mock) or query `(get-value (x))`.
                    m = re.search(r"\(\s*x\s+(-?\d+|\(-\s*\d+\))\s*\)", z3_output)
                    if m is None:
                        model_query = "\n".join(base_lines + ["(check-sat)", "(get-value (x))"]) + "\n"
                        rc2, stdout_m, _ = run_bounded_subprocess(
                            [z3_path, "-in"],
                            model_query,
                            timeout_sec=timeout_sec,
                        )
                        if rc2 == 0:
                            z3_output = stdout_m.strip()
                            m = re.search(r"\(\s*x\s+(-?\d+|\(-\s*\d+\))\s*\)", z3_output)
                    if m:
                        raw_x = m.group(1).replace("(", "").replace(")", "").replace(" ", "")
                        witness = int(raw_x)
                        if 0 <= witness < modulus and _is_valid_residue(witness):
                            res = {
                                "feasible": True,
                                "witness_residue": witness,
                                "avoiding_count": None,
                                "verification": "python_verified_sat_witness",
                            }
                            receipt = OracleReceipt(
                                operation="check_shift_pattern_feasibility",
                                backend="z3_smt",
                                requested_backend="z3_smt",
                                fallback_used=False,
                                exactness_mode="exact_finite_domain",
                                parameters={
                                    "modulus": modulus_serialized,
                                    "base": base_serialized,
                                    "shifts": shifts_serialized,
                                    "forbidden_intervals_mod": intervals_serialized,
                                    "max_python_domain": max_domain_serialized,
                                    "trust_unverified_external_unsat": trust_unverified_external_unsat,
                                },
                                result=res,
                                command_output=z3_output,
                            )
                            return res, receipt
            except (OSError, subprocess.SubprocessError, ValueError, OracleResourceLimitError):
                pass
        fallback_used = True
    elif prefer_z3:
        fallback_used = True

    if modulus > max_python_domain:
        raise OracleResourceLimitError(
            f"modulus (bit_length={modulus.bit_length()}) exceeds max_python_domain without working z3"
        )

    witness = None
    avoiding_count = 0
    mults = [pow(base, t, modulus) for t in norm_shifts]
    for x in range(modulus):
        ok = True
        for mult in mults:
            r_t = (x * mult) % modulus
            for lo, hi in norm_intervals:
                if lo <= r_t <= hi:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            avoiding_count += 1
            if witness is None:
                witness = x

    res = {
        "feasible": witness is not None,
        "witness_residue": witness,
        "avoiding_count": avoiding_count,
        "verification": "python_exhaustive_scan",
    }
    receipt = OracleReceipt(
        operation="check_shift_pattern_feasibility",
        backend="python_exact",
        requested_backend=requested,
        fallback_used=fallback_used,
        exactness_mode="exact_finite_domain",
        parameters={
            "modulus": modulus_serialized,
            "base": base_serialized,
            "shifts": shifts_serialized,
            "forbidden_intervals_mod": intervals_serialized,
            "max_python_domain": max_domain_serialized,
            "trust_unverified_external_unsat": trust_unverified_external_unsat,
        },
        result=res,
        command_output=z3_output,
    )
    return res, receipt
