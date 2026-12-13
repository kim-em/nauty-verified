"""Check that an aligned assembly file differs from the printer's output only in alignment.

    python3 scripts/check_align_diff.py PRINTED.s ALIGNED.s
    python3 scripts/check_align_diff.py --insert SOURCE.S ALIGNED.S

`scripts/align_functions.py` edits the assembly that CompCert4Lean's printer produced,
which puts it in the trusted print-and-assemble step. This check, written separately from
the rewrite, keeps that trust claim mechanical: the two files must have the same lines, except
that a line may change from one `.align` directive to another. Alignment only inserts padding,
which is never executed. Any other difference fails with the first offending line.

With --insert (track 2's hand-written routines, experiments/hybrid/link.py), ALIGNED must be
SOURCE with `.align` lines inserted and nothing else changed: it puts the padding before the
routine's first instruction, between it and the preceding code, where it is never executed.
"""
import re
import sys

ALIGN = re.compile(r"\t\.align\t[0-9]+")

args = sys.argv[1:]
insert = args[:1] == ["--insert"]
if insert:
    args = args[1:]
before = open(args[0]).read().split("\n")
after = open(args[1]).read().split("\n")
if insert:
    kept = [b for b in after if not ALIGN.fullmatch(b)]
    if kept != before:
        sys.exit("alignment check: the aligned routine differs from its source beyond inserted .align lines")
    print(f"alignment check: only {len(after) - len(before)} .align lines inserted")
    sys.exit(0)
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
