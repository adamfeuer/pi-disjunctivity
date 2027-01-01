# Copyright (c) 2026 Adam Feuer. All rights reserved.
# SPDX-License-Identifier: MIT
"""Check repository Markdown links, MathJax hygiene, and public/private boundaries."""

import argparse
import importlib
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from markdown_it import MarkdownIt

PRIVATE_PATHS = (
    Path("docs/private"),
    Path("PiDisjunctivity/Private"),
    Path("tools/private"),
    Path("tests/private"),
    Path("vendor"),
    Path("site"),
    Path(".agents"),
    Path(".codex"),
    Path("skills"),
    Path("GEMINI.md"),
    Path("docs/.obsidian"),
    Path(".obsidian"),
)

MARKER = "<!-- current-prompt -->"
MARKDOWN = MarkdownIt("commonmark")
DISALLOWED_MATH_MACRO = re.compile(r"\\operatorname\b")
PRIVATE_LEAN_IMPORT_RE = re.compile(r"\bPiDisjunctivity\.Private\b")
PRIVATE_LAKE_VENDOR_RE = re.compile(r"(?:^|[\"'/\s])vendor(?:[\"'/\s]|$)")


def is_private_path(relative: Path) -> bool:
    """Return True if a repo-relative path lies in or equals any private path."""
    parts = relative.parts
    for private in PRIVATE_PATHS:
        p_parts = private.parts
        if len(parts) >= len(p_parts) and parts[:len(p_parts)] == p_parts:
            return True
    return False


def slug(text):
    # GitHub-style heading IDs for this repository's Markdown vocabulary.
    return re.sub(r"[^\w\- ]", "", text.lower()).replace(" ", "-")


def parse(text):
    """Return heading/HTML anchors, headings, links and marked destinations.

    MarkdownIt handles fences, reference links, titles and escaped destinations.
    The marker must immediately precede its link on the same line.
    """
    tokens = MARKDOWN.parse(text)
    anchors, headings, links, marked = set(), [], [], []
    counts = {}
    for i, token in enumerate(tokens):
        if token.type == "heading_open":
            inline = tokens[i + 1]
            title = "".join(t.content for t in inline.children or []
                            if t.type in ("text", "code_inline"))
            base = slug(title)
            suffix = counts.get(base, 0)
            anchor = base if suffix == 0 else f"{base}-{suffix}"
            while anchor in anchors:
                suffix += 1
                anchor = f"{base}-{suffix}"
            counts[base] = suffix + 1
            anchors.add(anchor)
            headings.append((token.tag, title, anchor))
        children = token.children or [token]
        pending = False
        for child in children:
            if child.type in ("html_inline", "html_block"):
                anchors.update(re.findall(r'<a\s+(?:id|name)=["\']([^"\']+)["\']',
                                          child.content))
                if child.content.strip() == MARKER:
                    pending = True
                    continue
            if child.type in ("link_open", "image"):
                target = child.attrGet("href" if child.type == "link_open" else "src")
                links.append(target)
                if pending:
                    marked.append(target)
                    pending = False
            elif pending and not (child.type == "text" and not child.content.strip()):
                marked.append(None)
                pending = False
        if pending:
            marked.append(None)
    return anchors, headings, links, marked


def disallowed_math_lines(text):
    """Return 1-indexed block start lines containing disallowed MathJax macros outside code."""
    lines = []
    for token in MARKDOWN.parse(text):
        if token.type != "inline":
            continue
        if any(child.type == "text" and DISALLOWED_MATH_MACRO.search(child.content)
               for child in token.children or []):
            line = token.map[0] + 1 if token.map else 1
            lines.append(line)
    return lines


def local_target(root, source, href):
    url = urlsplit(href)
    if url.scheme or url.netloc:
        return None
    path = unquote(url.path)
    target = (root / path.lstrip("/") if path.startswith("/")
              else source.parent / path) if path else source
    return target.resolve(), unquote(url.fragment)


def check_public_lean_imports(root: Path) -> list[str]:
    """Ensure no public Lean file imports or references PiDisjunctivity.Private."""
    errors = []
    candidates: list[Path] = []
    for name in ("PiDisjunctivity.lean", "Test.lean"):
        p = root / name
        if p.is_file():
            candidates.append(p)
    pkg = root / "PiDisjunctivity"
    if pkg.is_dir():
        for lean_file in sorted(pkg.rglob("*.lean")):
            rel = lean_file.relative_to(root)
            if not is_private_path(rel):
                candidates.append(lean_file)
    for lean_file in candidates:
        rel = lean_file.relative_to(root)
        text = lean_file.read_text(encoding="utf-8")
        for idx, line in enumerate(text.splitlines(), start=1):
            if PRIVATE_LEAN_IMPORT_RE.search(line):
                errors.append(
                    f"{rel}:{idx}: public Lean file references PiDisjunctivity.Private"
                )
    return errors


def check_public_lakefile(root: Path) -> list[str]:
    """Ensure public Lake configuration files do not reference private or vendored targets."""
    errors = []
    for name in ("lakefile.toml", "lakefile.lean"):
        p = root / name
        if not p.is_file():
            continue
        for idx, line in enumerate(p.read_text(encoding="utf-8").splitlines(), start=1):
            stripped = line.split("#", 1)[0] if name.endswith(".toml") else line.split("--", 1)[0]
            if PRIVATE_LEAN_IMPORT_RE.search(stripped) or PRIVATE_LAKE_VENDOR_RE.search(stripped):
                errors.append(
                    f"{name}:{idx}: public Lake configuration references private or vendored path"
                )
    return errors


def check_public_presence(root: Path) -> list[str]:
    """Fail if any private path exists on disk or in the Git index."""
    errors = []
    for private in PRIVATE_PATHS:
        candidate = root / private
        if candidate.exists() or candidate.is_symlink():
            errors.append(f"Private path present in public tree: {private}")
    if (root / ".git").exists():
        try:
            raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
        except (OSError, subprocess.CalledProcessError):
            raw = b""
        for entry in raw.decode("utf-8", errors="replace").split("\0"):
            if not entry:
                continue
            rel = Path(entry)
            if is_private_path(rel):
                errors.append(f"Private path tracked in public Git index: {rel}")
    return errors


def _load_private_checker():
    try:
        return importlib.import_module("tools.private.check_private_docs")
    except ModuleNotFoundError:
        return None


def check(root, files, entry_points=None, mode="public"):
    if mode not in ("public", "private"):
        raise ValueError(f"Unsupported mode: {mode!r}")
    root = root.resolve()
    errors = []
    parsed = {}

    def document(path):
        if path not in parsed:
            parsed[path] = parse(path.read_text(encoding="utf-8"))
        return parsed[path]

    if mode == "public":
        errors.extend(check_public_presence(root))
        errors.extend(check_public_lakefile(root))
        errors.extend(check_public_lean_imports(root))
        all_files = sorted(set(files) | (set(entry_points) if entry_points is not None else set()))
        for relative in all_files:
            path = root / relative
            if not path.is_file():
                errors.append(f"{relative}: missing document")
                continue
            if is_private_path(relative):
                errors.append(f"{relative}: private document is forbidden in public mode")
                continue
            for line in disallowed_math_lines(path.read_text(encoding="utf-8")):
                errors.append(
                    f"{relative}:{line}: disallowed GitHub-MathJax macro \\operatorname (use \\mathrm instead)"
                )
            _, _, links, marked = document(path)
            if marked:
                errors.append(f"{relative}: unexpected current-prompt marker in public document")
            for href in links:
                resolved = local_target(root, path, href)
                if resolved is None:
                    continue
                target, anchor = resolved
                if not target.is_relative_to(root):
                    errors.append(f"{relative}: link escapes checkout: {href}")
                    continue
                rel_target = target.relative_to(root)
                if is_private_path(rel_target):
                    errors.append(f"{relative}: public document links to private path: {href}")
                if not target.exists():
                    errors.append(f"{relative}: missing target: {href}")
                elif anchor and target.suffix == ".md" and anchor not in document(target)[0]:
                    errors.append(f"{relative}: missing anchor: {href}")
        return errors

    private_mod = _load_private_checker()
    if private_mod is not None:
        return private_mod.check_private(root, files, entry_points=entry_points)

    # Generic fallback when private extension module is absent: enforce one-way boundary and links.
    errors.extend(check_public_lean_imports(root))
    all_files = sorted(set(files) | (set(entry_points) if entry_points is not None else set()))
    for relative in all_files:
        path = root / relative
        if not path.is_file():
            errors.append(f"{relative}: missing document")
            continue
        for line in disallowed_math_lines(path.read_text(encoding="utf-8")):
            errors.append(
                f"{relative}:{line}: disallowed GitHub-MathJax macro \\operatorname (use \\mathrm instead)"
            )
        _, _, links, _ = document(path)
        source_is_private = is_private_path(relative)
        for href in links:
            resolved = local_target(root, path, href)
            if resolved is None:
                continue
            target, anchor = resolved
            if not target.is_relative_to(root):
                errors.append(f"{relative}: link escapes checkout: {href}")
                continue
            rel_target = target.relative_to(root)
            if not source_is_private and is_private_path(rel_target):
                errors.append(f"{relative}: public document links to private path: {href}")
            if not target.exists():
                errors.append(f"{relative}: missing target: {href}")
            elif anchor and target.suffix == ".md" and anchor not in document(target)[0]:
                errors.append(f"{relative}: missing anchor: {href}")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--mode", choices=("public", "private"), default="public")
    args = parser.parse_args()
    paths = subprocess.check_output(["git", "ls-files", "-z", "--", "*.md"], cwd=args.root)
    files = [Path(p) for p in paths.decode().split("\0") if p]
    errors = check(args.root, files, mode=args.mode)
    print("\n".join(errors) if errors else f"Documentation OK ({args.mode} mode): {len(files)} tracked Markdown files")
    return bool(errors)


if __name__ == "__main__":
    raise SystemExit(main())
