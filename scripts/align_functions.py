"""Align every function of a CompCert-printed x86-64 assembly file to 64 bytes.

    python3 scripts/align_functions.py FILE.s

CompCert's printer starts each function with `.text` and `.align 16`. This rewrites that
`.align 16` to `.align 64`, in place, and changes nothing else. The padding is placed
between functions and is never executed, so the program the theorems are about is
unchanged. What changes is only where each function starts. Functions then keep their
offset within a cache line when other functions change size, so a change to one function
no longer moves the code of the others by 16, 32 or 48 bytes. Such moves swing total
cycles by up to 3%. Data alignment is not touched.
"""
import sys

path = sys.argv[1]
lines = open(path).read().split("\n")
n = 0
for i in range(1, len(lines)):
    if lines[i] == "\t.align\t16" and lines[i - 1] == "\t.text":
        lines[i] = "\t.align\t64"
        n += 1
if n == 0:
    sys.exit(f"{path}: no function starts found")
open(path, "w").write("\n".join(lines))
print(f"aligned {n} functions to 64 bytes")
