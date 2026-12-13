"""Check that an aligned assembly file differs from the printer's output only in alignment.

    python3 scripts/check_align_diff.py PRINTED.s ALIGNED.s

`scripts/align_functions.py` edits the assembly that CompCert4Lean's printer produced,
which puts it in the trusted print-and-assemble step. This check, written separately from
the rewrite, keeps that trust claim mechanical: the two files must have the same lines, except
that a line may change from one `.align` directive to another. Alignment only inserts padding,
which is never executed. Any other difference fails with the first offending line.
"""
import re
import sys

ALIGN = re.compile(r"\t\.align\t[0-9]+")

before = open(sys.argv[1]).read().split("\n")
after = open(sys.argv[2]).read().split("\n")
if len(before) != len(after):
    sys.exit(f"alignment check: {len(before)} printed lines but {len(after)} aligned lines")
changed = 0
for i, (a, b) in enumerate(zip(before, after), 1):
    if a == b:
        continue
    if ALIGN.fullmatch(a) and ALIGN.fullmatch(b):
        changed += 1
        continue
    sys.exit(f"alignment check: line {i} changed beyond an .align directive:\n- {a!r}\n+ {b!r}")
print(f"alignment check: only {changed} .align lines changed")
