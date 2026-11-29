#!/usr/bin/env python3
"""AxiomAudit: fail if any Lean source in the package relies on `sorry`/`admit`.

The formal package must be gap-free: a proof closed by `sorry` would type-check
while proving nothing. This scanner is the CI-friendly half of the audit; the
Lean-side half (`#print axioms`, see AxiomAudit.lean) confirms at the .olean
level that properties reduce only to Lean's standard axioms, never `sorryAx`.

Exit code 0 = no gaps, non-zero = at least one sorry/admit token found.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
# Match whole-word sorry/admit, including `sorryAx?` style usage in real code.
GAP = re.compile(r"\b(sorry|admit|sorryAx)\b")
def strip_comments_and_strings(src: str) -> str:
    """Remove Lean line comments, NESTED block comments, and string literals.

    Doc comments legitimately mention the word "sorry"; only code tokens count,
    so non-code spans must be erased before matching.
    """
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif src.startswith("--", i):  # line comment to end of line
            j = src.find("\n", i)
            i = n if j == -1 else j
        elif src[i] == '"':  # string literal (skip escaped quotes)
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def main() -> int:
    gaps = []
    files = sorted(ROOT.rglob("*.lean"))
    for f in files:
        code = strip_comments_and_strings(f.read_text())
        for lineno, line in enumerate(code.splitlines(), 1):
            if GAP.search(line):
                gaps.append(f"{f.relative_to(ROOT)}:{lineno}")
    print(f"AxiomAudit scanned {len(files)} Lean files")
    if gaps:
        print(f"sorry/admit count = {len(gaps)} (must be 0)")
        for g in gaps:
            print("  " + g)
        return 1
    print("sorry = 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
