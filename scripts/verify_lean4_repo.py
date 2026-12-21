#!/usr/bin/env python3
"""
Reusable, zero-dependency Lean 4 anti-cheat and foundational-axiom verifier.

Usage:
    python verify_lean4_repo.py [--root PATH] [--allow-mathlib] [--allow-no-axioms-check] [--files FILE1 FILE2 ...]

Checks:
1. Static banned-syntax scan across all `.lean` files under `--root` (excluding `.lake/`,
   `.git/`, and `lakefile.lean`) after stripping nested `/- ... -/` block comments, `--`
   line comments, and string literals. Fails if zero `.lean` files are found.
2. Live `lake env lean` execution on every specified file (or, by default, every `.lean`
   file containing `#print axioms`), rejoining multi-line wrapped axiom outputs and
   verifying 0 errors, 0 warnings, at least one verified theorem, and exclusively standard
   Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`, or none).
   Fails by default if no `#print axioms` target files are found (unless
   `--allow-no-axioms-check` is explicitly passed).
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def build_banned_patterns(allow_mathlib: bool) -> list[tuple[str, re.Pattern[str]]]:
    patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("axiom", re.compile(r"(?<!#print\s)\baxiom\b")),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
        ("unsafe", re.compile(r"\bunsafe\b")),
        ("partial", re.compile(r"\bpartial\b")),
        ("opaque", re.compile(r"\bopaque\b")),
        ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
        ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
        ("CSimp", re.compile(r"\bCSimp\b")),
        ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
        ("env_extension", re.compile(r"\benv_extension\b")),
    ]
    if not allow_mathlib:
        patterns.append(("Mathlib", re.compile(r"\bMathlib\b")))
    return patterns


def strip_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if i + 1 < n and text[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif i + 1 < n and text[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and text[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i] == '"':
            out.append('""')
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def scan_banned(root: pathlib.Path, allow_mathlib: bool) -> tuple[list[pathlib.Path], list[str]]:
    lean_files = sorted(
        p
        for p in root.rglob("*.lean")
        if ".lake" not in p.parts and ".git" not in p.parts and p.name != "lakefile.lean"
    )
    banned_patterns = build_banned_patterns(allow_mathlib)
    violations: list[str] = []
    if not lean_files:
        violations.append(f"{root.as_posix()}: no .lean files found under --root")
    for path in lean_files:
        cleaned = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        rel = path.relative_to(root).as_posix()
        for name, pat in banned_patterns:
            for m in pat.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{line_no}: forbidden token `{name}`")
    print(f"[1/2] Static banned-syntax scan: {len(lean_files)} Lean files checked, {len(violations)} violations.")
    return lean_files, violations


def check_axioms(root: pathlib.Path, targets: list[str], allow_no_axioms: bool) -> list[str]:
    errors: list[str] = []
    if not targets:
        if allow_no_axioms:
            print("[2/2] Live `#print axioms` audit: skipped (0 targets, --allow-no-axioms-check set).")
            return errors
        errors.append(
            "No target files with `#print axioms` found. Add `#print axioms <theorem>` to exported "
            "theorem files, specify --files, or pass --allow-no-axioms-check explicitly."
        )
        print("[2/2] Live `#print axioms` audit: 0 files checked, 1 error (no #print axioms targets).")
        return errors

    total_theorems = 0
    for rel in targets:
        proc = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=str(root),
            capture_output=True,
            text=True,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode != 0:
            errors.append(f"{rel}: lake env lean exited {proc.returncode}:\n{combined}")
            continue
        merged_lines: list[str] = []
        for raw in combined.splitlines():
            s = raw.strip()
            if not s:
                continue
            if merged_lines and merged_lines[-1].endswith(",") and not s.startswith("'"):
                merged_lines[-1] = merged_lines[-1] + " " + s
            elif merged_lines and ("depends on axioms: [" in merged_lines[-1]) and not merged_lines[-1].endswith("]"):
                merged_lines[-1] = merged_lines[-1] + " " + s
            else:
                merged_lines.append(s)
        for s in merged_lines:
            if "warning:" in s.lower() or "error:" in s.lower():
                errors.append(f"{rel}: unexpected diagnostic: {s}")
                continue
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", s)
            if m_none:
                total_theorems += 1
                continue
            m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
            if m_dep:
                total_theorems += 1
                thm = m_dep.group(1)
                axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
                bad = axs - ALLOWED_AXIOMS
                if bad:
                    errors.append(f"{rel}: theorem `{thm}` uses disallowed axioms: {sorted(bad)}")
                continue
            errors.append(f"{rel}: unrecognized output line: {s}")

    if total_theorems == 0 and not errors:
        errors.append("Checked target files produced 0 verified `#print axioms` theorem reports.")
    print(f"[2/2] Live `#print axioms` audit: {len(targets)} files, {total_theorems} exported theorems checked, {len(errors)} errors.")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean 4 repository cleanliness and foundational axioms.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path.cwd(), help="Lean project root containing lakefile.lean/toml")
    parser.add_argument("--allow-mathlib", action="store_true", help="Allow Mathlib imports (default: banned)")
    parser.add_argument(
        "--allow-no-axioms-check",
        action="store_true",
        help="Allow passing when no `#print axioms` targets are present (default: fail)",
    )
    parser.add_argument("--files", nargs="*", help="Explicit relative .lean files to run #print axioms audit on")
    args = parser.parse_args()

    root = args.root.resolve()
    lean_files, violations = scan_banned(root, args.allow_mathlib)
    if args.files:
        targets = args.files
    else:
        targets = []
        for p in lean_files:
            cleaned = strip_comments_and_strings(p.read_text(encoding="utf-8"))
            if re.search(r"#print\s+axioms\b", cleaned):
                targets.append(p.relative_to(root).as_posix())
    errors = check_axioms(root, targets, args.allow_no_axioms_check)
    if violations or errors:
        for item in violations + errors:
            print("FAIL:", item, file=sys.stderr)
        return 1
    print("ALL CHECKS PASSED: zero banned syntax, zero warnings, standard Lean 4 axioms only.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
