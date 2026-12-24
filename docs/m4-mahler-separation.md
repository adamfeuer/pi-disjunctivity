# M4 Cycle 6: Separating $\pi$ from $16$-automatic and $2$-Mahler numbers (Priority 2 audit)

Research record for [M4-P1 cycle 6](research-log.md#2026-12-23--m4-p1-cycle-6)
(Priority 2 of [m4-non-shadow-obstructions.md §6.3](m4-non-shadow-obstructions.md#63-dark-horse-non-bbp-domain-audit--prioritized-directions-for-cycles-5)).

**Status:** `V` and `PiHexadecimalDisjunctivity` remain **open (0% of a proof)**,
and even the strictly weaker open milestone *"$\pi$ is not $16$-automatic / not
a $2$-Mahler number"* remains **open**. No Lean files are modified here.
Cycle 6 establishes two concrete deliverables:
1. **New exact $2$-adic closed form & transcendence for $H(16) \in \mathbb{Z}_2^\times$
   (Track 2A):** Proves an exact five-logarithm identity for $H(16)$ over
   $\mathbb{Q}(\zeta_8)$ (verified mod $2^{100}$), identifies the reflected
   zero $B(-1) = 0$ geometrically as $H_\infty(1/16) = 0$ on $|z|_2 > 1$, and
   proves $H(16)$ is transcendental over $\mathbb{Q}$ via the $p$-adic Analytic
   Subgroup Theorem on $\mathbb{G}_a \times \mathbb{G}_m^5$.
2. **Sharp closure of Priority 2 as a standalone route (Tracks 2A & 2B):**
   Shows that $2$-adic evaluation at $z = 16$, radial $z \to 1^-$ asymptotics
   (Bell–Coons 2017; Poulet–Rivoal 2024), hybrid differential/Mahler
   transcendence engines (blocked by $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$
   and $G$-function denominator growth $\sigma(H) = e^6 \approx 403.43 \gg 16$),
   and finite-prefix Hankel/Padé/$2$-Mahler exclusions (certified over
   $\mathbb{Q}$ through $r = 10$ at $M = 600$ and $2$-kernel size
   $|\mathrm{ker}_2(b)| \ge 254$ on $\pi$'s $0$-indexed fractional bits) all
   hit structural barriers separating function-level from value-level
   disjointness.

Frozen self-contained verification packet:
`/tmp/pi-m4-p1-cycle6-20261223/checker.py`
(SHA-256 `e31765dea7f6619eb882ddf80cf2b6dd2d338fa63b46c71e7787b43e1e6b5895`,
invoking its sibling Track 2A exact verifier
`/tmp/pi-m4-p1-cycle6-20261223/verify_track2a.py`, SHA-256
`c2cd130ae4f70ff7e3ec3e3711763f7a61ad07359076350c4cb1e66913671354`) and
`/tmp/pi-m4-p1-cycle6-20261223/receipt.txt`
(SHA-256 `2d4521b3e2de7c8b24dc460ab393297271c8ea16f0f0c027a0cfc158980333e7`,
exit 0, recording full Track 2A & 2B witness output).

---

## 1. Track 2A: Exact $2$-adic closed form for $H(16)$ and countermodel collapse at $z = 16$

### 1.1 Exact $2$-adic identity and transcendence of $H(16)$

From the exact BBP carry identity $(1 - 16 z) Y(z) = z(H(z) - K(z))$ in
$\mathbb{Z}_{(2)}[[z]]$ ([m4-generating-functions.md](m4-generating-functions.md)),
all three series $H(z) = \sum_{n \ge 0} A(n) z^n$, $K(z) = \sum_{n \ge 0} k_n z^n$,
and $Y(z) = \sum_{n \ge 0} y_n z^n$ converge in $\mathbb{Z}_2$ at $z = 16$
(`checker.py` `[2A]` verifies $H(16) - K(16) = -\frac{255}{16} Y(16)$ mod
$2^{100}$, with $H(16) \bmod 2^{64} = \texttt{0x052d9f7cda62cbc1}$).

**Proposition 1.1 (Exact $2$-adic closed form for $H(16)$ and geometric form of $B(-1) = 0$, paper proof + exact check `[2A]`):**
Working in $\mathbb{Q}_2(t)$ ($t^2 = 2$, $v_2(t) = 1/2$, $t^8 = 16$), let
$H_r(u) := \sum_{n=0}^\infty \frac{u^{8n+r}}{8n+r}$ and
$F(u) := \frac{4}{t} H_1(u) - \frac{1}{2} H_4(u) - \frac{1}{4t} H_5(u) - \frac{1}{8} H_6(u)$,
so $H(16) = F(t)$. Setting $L(w) := \log(1+w)$ and $T(w) := \arctan(w)$, the
zero-constant formal series
$$\Phi(u) := -\frac{1}{16}\bigl(L(u^4)-L(-u^4)\bigr) - \frac{1}{64}\bigl(L(u^2)-L(-u^2)\bigr) + \frac{1}{32} T(u^2) + \frac{17}{64}\bigl(L(tu+u^2)-L(-tu+u^2)\bigr) + \frac{17}{32} T\!\left(\frac{tu}{1-u^2}\right) + \frac{15}{32t}\bigl(L(u)-L(-u)\bigr) + \frac{15}{16t} T(u)$$
satisfies $\Phi'(u) = F'(u)$ identically in $\mathbb{Q}(t)(u)$ (verified
symbolically at 20 points, uniquely determining degree-$\le 7$ numerators over
$1 - u^8$). Because every argument of $L$ and $T$ has $2$-adic valuation
$\ge 1/2 > 0$ on $v_2(u) \ge 1/2$, evaluating at $u = t$ with Iwasawa $2$-adic
logarithm ($\log_2(-1) = 0$, $L(-4) = L(2) = \log_2(3)$, $T(-2) = -T(2)$) yields
the exact identity in $\mathbb{Q}_2$ (verified mod $2^{100}$; $v_2(H(16)) = 0$):
$$64\, H(16) = 13\log_2(5) + 3\log_2(3) - 32\arctan_2(2) + 60\left(\frac{\log_2(1+\sqrt{2})}{\sqrt{2}} + \frac{\arctan_2(\sqrt{2})}{\sqrt{2}}\right),$$
equivalently $+ 120 S_4$ with $S_4 = \sum_{k=0}^\infty \frac{4^k}{4k+1} \in \mathbb{Z}_2$.

**Transcendence over $\mathbb{Q}$ (paper proof + external $p$-adic Baker citation):**
In $L = \mathbb{Q}(\zeta_8) = \mathbb{Q}(i, \sqrt{2})$, writing
$\arctan_2(w) = \frac{1}{2i}\log_2\!\left(\frac{1+iw}{1-iw}\right)$ (convergent
since $v_2(2i) = 1 > 0$ and $v_2(i\sqrt{2}) = 1/2 > 0$) gives
$$H(16) = \frac{13}{64}\log_2(5) + \frac{3}{64}\log_2(3) - \frac{1}{4i}\log_2\!\left(\frac{1+2i}{1-2i}\right) + \frac{15}{16\sqrt{2}}\log_2(1+\sqrt{2}) + \frac{15}{32i\sqrt{2}}\log_2\!\left(\frac{1+i\sqrt{2}}{1-i\sqrt{2}}\right),$$
with all five algebraic coefficients in $L^\times$ nonzero. The five $2$-adic
units $\alpha_1 = 5$, $\alpha_2 = 3$, $\alpha_3 = \frac{1+2i}{1-2i}$,
$\alpha_4 = 1+\sqrt{2}$, $\alpha_5 = \frac{1+i\sqrt{2}}{1-i\sqrt{2}}$ are
multiplicatively independent modulo roots of unity:
- $5 \equiv 5 \pmod 8$ splits into two primes $\mathfrak{P}_5 = (1+2i)\mathcal{O}_L$
  and $\overline{\mathfrak{P}}_5 = (1-2i)\mathcal{O}_L$ ($f = 2$ over
  $\mathbb{Q}$), where $(\alpha_1, \alpha_3)$ have valuation vectors $(1, 1)$
  and $(1, -1)$ while $\alpha_2, \alpha_4, \alpha_5$ are units.
- $3 \equiv 3 \pmod 8$ splits into two primes $\mathfrak{P}_3 = (1+i\sqrt{2})\mathcal{O}_L$
  and $\overline{\mathfrak{P}}_3 = (1-i\sqrt{2})\mathcal{O}_L$ ($f = 2$ over
  $\mathbb{Q}$), where $(\alpha_2, \alpha_5)$ have valuation vectors $(1, 1)$
  and $(1, -1)$ while $\alpha_1, \alpha_3, \alpha_4$ are units.
- $\alpha_4 = 1+\sqrt{2}$ is a global unit of infinite order ($|1+\sqrt{2}|_\infty > 1$).

Hence $\log_2(\alpha_1), \dots, \log_2(\alpha_5)$ are $\mathbb{Q}$-linearly
independent, and by Brumer (*Mathematika* 14 (1967), 121–124) they are
$\overline{\mathbb{Q}}$-linearly independent (confirming $H(16) \neq 0$). To
place all five values inside the convergence disk $v_2(w - 1) > \frac{1}{2-1} = 1$
of $\exp_2$, raise each to the $N = 4$-th power: direct computation gives
$v_2(\alpha_1^4 - 1) = 4$, $v_2(\alpha_2^4 - 1) = 4$,
$v_2(\alpha_3^4 - 1) \ge 4$, $v_2(\alpha_4^4 - 1) = 5/2$, and
$v_2(\alpha_5^4 - 1) = 7/2$, so $\exp_2(4\log_2 \alpha_j) = \alpha_j^4 \in L^\times$
for every $j = 1, \dots, 5$. Applying the **$p$-adic Analytic Subgroup Theorem**
(Fuchs–Pham, *p-Adic Numbers Ultrametric Anal. Appl.* 7 (2015), 143–156,
`arXiv:1502.00768`; *Glas. Mat.* 51 (2016), `arXiv:1412.1248`, generalizing
Bertrand 1977/1979 and Wüstholz 1989) to $G = \mathbb{G}_a \times \mathbb{G}_m^5$
at $u = (1, 4\log_2 \alpha_1, \dots, 4\log_2 \alpha_5) \in \operatorname{Lie}(G)(\mathbb{C}_2)$
(where $\exp_G(u) = (1, \alpha_1^4, \dots, \alpha_5^4) \in G(\overline{\mathbb{Q}})$):
if $H(16) = \beta_0 \in \overline{\mathbb{Q}}$, then $u$ lies in the
$\overline{\mathbb{Q}}$-hyperplane $V = \{-\beta_0 x_0 + \sum_{j=1}^5 \frac{\beta_j}{4} x_j = 0\}$,
hence in $\operatorname{Lie}(H)(\mathbb{C}_2) \subseteq V$ for a connected
algebraic subgroup $H \subsetneq G$ over $\overline{\mathbb{Q}}$. Because
$\operatorname{Hom}(\mathbb{G}_a, \mathbb{G}_m) = 0$, $H = H_a \times H_m$;
$x_0 = 1 \neq 0$ forces $H_a = \mathbb{G}_a$, whence
$(1, 0, \dots, 0) \in \operatorname{Lie}(H) \subseteq V$ gives $\beta_0 = 0$,
and then $(4\log_2 \alpha_1, \dots, 4\log_2 \alpha_5) \in \operatorname{Lie}(H_m) \subseteq V \cap \{x_0 = 0\}$
contradicts $\mathbb{Q}$-linear independence of $\log_2(\alpha_j)$ (as
$\operatorname{Lie}(H_m)$ is cut out by $\mathbb{Q}$-linear equations).
Therefore **$H(16) \in \mathbb{Z}_2^\times$ is transcendental over $\mathbb{Q}$**
(consistent with degree $1 \dots 5$ $2$-adic LLL screens mod $2^{64}$ failing
mod $2^{100}$, explicitly asserted in `[1C]`).

**Geometric interpretation of $B(-1) = 0$:** The unique formal solution in
$\mathbb{Q}[[z^{-1}]]$ of the inhomogeneous BBP ODE
$L_{\mathrm{BBP}} f(z) = R(z)$ (where
$L_{\mathrm{BBP}} = (8\theta+1)(8\theta+4)(8\theta+5)(8\theta+6)$ has indicial
roots $1/8, 1/2, 5/8, 3/4 \notin \mathbb{Z}_{\ge 0}$ at $\infty$ and
$R(z) = \sum_{n \ge 0} Q(n) z^n = -\sum_{m \ge 1} Q(-m) z^{-m}$), namely
$H_\infty(z) := -\sum_{m=1}^\infty A(-m) z^{-m}$,
converges $2$-adically on $|z|_2 > 1$ (which contains $z = 1/16$ since
$|1/16|_2 = 16 > 1$), and satisfies
$$H_\infty(1/16) = -\sum_{m=1}^\infty A(-m) 16^m = -16\, B(-1) = 0$$
(verified mod $2^{120}$ in `[2A]`).

### 1.2 Why $z = 16$ imposes zero $2$-adic obstruction on $2$-Mahler $K(z)$

Because $1 - 16 \cdot 16 = -255 \in \mathbb{Z}_2^\times$ is a unit (unlike
$1 - 16(1/16) = 0$ over $\mathbb{R}$), dividing by $1 - 16z$ converges on
$|z|_2 < 16$ and imposes **zero** compatibility condition on $H(z) - K(z)$ in
$\mathbb{Z}_2[[z]]$. Two explicit $2$-Mahler countermodels verified in `[2A]`
seal this:
1. **Altered-seed Thue–Morse $K_{\mathrm{TM}}(z) = 19 + \frac{2z}{1-z} + z T(z)$:**
   Exact $2$-Mahler ($T(z) = (1-z)T(z^2) + \frac{z}{1-z^2}$ verified mod
   $2^{100}$ at $z = 16$); the formal zero-seed $2$-adic series
   $Y^*(z) = \frac{z}{1-16z}(H(z) - K_{\mathrm{TM}}(z)) \in \mathbb{Z}_{(2)}[[z]]$
   (which is a $2$-adic formal series rather than real-bounded in $[0,1)$,
   unlike the altered-seed real orbit $Y^{(\alpha)}(z)$ with $y_0 = \alpha \neq 0$)
   satisfies $(-255) Y^*(16) = 16(H(16) - K_{\mathrm{TM}}(16))$ mod $2^{100}$.
2. **Zero-seed all-jets $2$-adic analytic Thue–Morse model ([m4-two-adic-models.md](m4-two-adic-models.md)):**
   Retains $y_0 = 0$, $y_n \in (0, 1/5) \cap \mathbb{Z}_{(2)}$, $B_g(-1) = 0$,
   all $z \to 1^-$ singularity jets of $H(z)$, AND exact $2$-Mahler
   $K_g(z) = 3 + \frac{2z}{1-z} + z T(z)$ with $(-255) Y_g(16) = 16(H_g(16) - K_g(16))$
   mod $2^{80}$.

---

## 2. Track 2A: Radial asymptotics ($z \to 1^-$) and the operator non-commutation barrier

### 2.1 Exact tail decoupling as $z \to 1^-$

By Gauss's digamma theorem (`[2A]`, verified to $4.44 \times 10^{-16}$):
$$H(1) = \frac{\pi}{16}(4 + 5\sqrt{2}) + \frac{5}{8}\log 2 + \frac{5\sqrt{2}}{8}\log(1+\sqrt{2}) \approx 3.386047619597192,$$
with $H(1 - \varepsilon) = H(1) + \frac{15}{64}\varepsilon\log\varepsilon + c_1 \varepsilon + O(\varepsilon^2\log\varepsilon)$
($c_1 \approx -0.03554037$). The BBP tail generating function
$E(z) := \sum_{n=0}^\infty R(n) z^n$ satisfies the exact identity
$$(1 - 16 z) E(z) = \pi - H(z)$$
(verified to $2.78 \times 10^{-17}$ at $z = 1/2$, with finite
$E(1) = (H(1) - \pi)/15 \approx 0.016297$), yielding the exact radial decoupling
$$Y(z) = \frac{z(K(z) - \pi)}{16z - 1} - z E(z), \qquad (1 - z) Y(z) = \frac{1}{15}(1 - z) K(z) + O(1 - z).$$
Hence $H(z)$ is absorbed into the smooth $O(1)$ term $-z E(z)$, remaining
completely consistent with Bell–Coons (*Proc. AMS* 145 (2017)) and
Poulet–Rivoal (*Int. J. Number Theory* 20 (2024), 2187–2226) log-periodic
$2$-Mahler asymptotics—verified explicitly in `[2A]` on both constant-mean
Thue–Morse and the genuinely $4$-log-periodic $2$-automatic avoiding model
$k_n = 2 + \mathbf{1}_{\lfloor \log_2 n \rfloor \text{ even}}$
(leading term $\frac{1}{15}(1-z)K_{\mathrm{osc}}(z) \in [0.16651, 0.16682] \subset (2/15, 3/15)$,
matching $(1-z)Y_{\mathrm{osc}}(z)$ up to $O(1-z)$).

### 2.2 Hybrid $G$-function / Mahler transcendence barrier

Literature scout + Track 2A audit pinpoints why no existing transcendence
engine separates $H(1/16) = \pi$ from a $2$-Mahler value $D(1/16)$:
- **Function-level disjointness** (Bézivin 1994; Adamczewski–Bell 2013/2017;
  Schäfke–Singer, *J. Eur. Math. Soc.* 21 (2019) for non-$D$-finiteness;
  **Adamczewski–Dreyfus–Hardouin**, *J. Amer. Math. Soc.* 34 (2021), 475–503
  for full differential hypertranscendence) proves $H(z) \neq D(z)$ as
  functions, with no value-level transfer at $z_0 = 1/16$.
- **Pure Mahler's method** (Nishioka 1996; Philippon, *J. LMS* 92 (2015);
  Adamczewski–Faverjon, *Proc. LMS* 115 (2017), *Ann. of Math.* 204 (2026),
  455–533, proving no irrational is automatic in two multiplicatively
  independent bases) iterates $\sigma_2: z \mapsto z^2$, which blows up the
  $\sigma_2$-hypertranscendental $G$-function $H(z)$ immediately at step $n = 1$.
- **$G$-function engines** (Galochkin 1974; Bombieri 1981; Chudnovsky 1984;
  André 1989) fail twice: (i) differentiating $\theta = z\frac{d}{dz}$ blows up
  any non-rational (hence differentially hypertranscendental by
  Adamczewski–Dreyfus–Hardouin 2021) $2$-Mahler $D(z)$; and (ii) even for
  $H(1/16)$ alone, the denominator growth constant
  $\sigma(H) = e^6 \approx 403.43$ exceeds $1/|z_0| = 16$ by a factor of
  $25.21\times$ (`[2A]`, mirroring Cycle 4's $\rho = 6/\log 16 > 1$).
- **Nesterenko (1996)** and **Adamczewski–Bugeaud (*Ann. of Math.* 165 (2007))**
  fail respectively by differential hypertranscendence of $D(z)$ (and
  unrelated $q = e^{-2\pi}$ vs. $z = 1/16$) and restriction to algebraic
  irrationals.
- **Root obstruction:** Because $\theta \circ \sigma_2 = 2\,\sigma_2 \circ \theta$,
  no finitely generated ring containing both $H(z)$ and $D(z)$ is closed under
  either $\theta$ or $\sigma_2$.

---

## 3. Track 2B: Exact carry alignment, Hankel/Padé diagnostics, and finite-prefix $2$-Mahler exclusion

1. **Carry–digit identity (`checker.py` `[2B-1]`):** Writing
   $e_n := \mathbf{1}[\{16^n \pi\} < R(n)]$, the BBP carries $k_n$ and hex
   digits $d_n$ satisfy
   $$k_n - d_n = 16 e_{n-1} - e_n \quad (e_{-1} = 0), \qquad K_\pi(z) - D_\pi(z) = (16z - 1)\sum_{n=0}^\infty e_n z^n.$$
   Exact Machin + BBP checks verify $0$ discrepancies over $n < 80$ (exact
   `Fraction`), certified zero wrap-arounds over $n < 594$ (`[2B-1]`), and
   non-frozen scratch scans find zero wrap-arounds through $n < 5000$
   (closest approach ratio $\{16^n \pi\}/R(n) = 17.14$ at $n = 0$).
2. **Exact Hankel determinants & Padé heights (`checker.py` `[2B-2]`):**
   For $m = 1 \dots 25$ (and $m \le 45$ in non-frozen scratch diagnostics),
   $D_\pi(z)$ has generic random-ensemble Hankel growth
   ($\log_{10}|H_{25}(D_\pi)| = 30.12$; $\log_{10}|H_{45}| = 59.92$ vs. random
   $60.72 \pm 1.22$) with no Padé denominator GCD collapse, contrasting sharply
   with Bugeaud–Han–Wen–Yao (*IMRN* 2016) $2$-automatic signatures verified in
   `[2B-2]`: exact $v_2(H_m(\text{TM}_{\pm 1})) = m - 1$ for all $m \le 25$,
   exact period-2 $\mathbb{F}_2$ parity for $\text{TM}_{2+}$, and
   $\log_{10}|H_{25}(\text{TM}_{2+})| = 3.51$ ($26.6$ orders of magnitude below
   $D_\pi$). Because $D_\pi$ lacks Padé GCD collapse, diagonal Padé
   approximants have super-exponential denominators $\sim m^{m/2} 16^m$ vs.
   error $O(16^{-2m})$, yielding no Diophantine leverage.
3. **Unconditional finite-prefix $2$-Mahler exclusion & $2$-kernel lower bound
   (`checker.py` `[2B-3, 2B-4]`):**
   - Full-rank $\mathbb{F}_p$ certification at both $p_1 = 10^9+7$ and
     $p_2 = 10^9+9$ unconditionally excludes over $\mathbb{Q}$ every nontrivial
     homogeneous $2$-Mahler equation $\sum_{j=0}^r P_j(z) D_\pi(z^{2^j}) = 0$
     for all $1 \le r \le 10$ up to the exact saturation limit
     $d \le \lfloor 600/(r+1) \rfloor - 1$ (`r=1: d<=299`, ..., `r=10: d<=53`).
   - Direct $2$-kernel counting over $\pi$'s first $2396$ $0$-indexed
     fractional binary bits ($k \le 7$, window $W = 16$) finds $254$ distinct
     subsequences, proving **$|\mathrm{ker}_2(b)| \ge 254$** for $\pi$'s
     $0$-indexed fractional binary expansion (hence $\ge 254$ states for any
     **LSB-first** $2$-DFAO and $\ge \lceil \log_2 254 \rceil = 8$ states for
     any **MSB-first** $2$-DFAO, vs. $2$-kernel sizes $2, 3, 4$ for
     Thue–Morse, Baum–Sweet, Rudin–Shapiro).
   - **Exact barrier to all $(r, d)$:** Any finite prefix of length $M$ hits
     parameter saturation once $(r+1)(d+1) > M$ and universal shift collapse
     $F(z^{2^{r-1}}) - F(z^{2^r}) \equiv 0 \pmod{z^M}$ once $2^{r-1} \ge M$
     (requiring $\Omega(2^r)$ digits for order $r$).

**Decision:** Close Priority 2 as a standalone attack route to `V` and advance
immediately to **Priority 3** (non-autonomous perturbed-shift rigidity
restricted to rational orbits $y_n \in \mathbb{Q}$) in Cycle 7.
