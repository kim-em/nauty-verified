"""Drop the .text content of a gcc .s file, keeping every other section.
Prints the function symbols that were removed (one per line) to stderr."""
import re, sys
src, dst = sys.argv[1:]
out, removed, sec = [], [], ".text"
secre = re.compile(r'^\s*(\.text\b|\.data\b|\.bss\b|\.section\s+([^,\s]+))')
for line in open(src):
    m = secre.match(line)
    if m:
        sec = m.group(2) or m.group(1)
        out.append(line); continue
    if sec.startswith(".text"):
        mm = re.match(r'^([A-Za-z_][\w.$]*):', line)
        if mm: removed.append(mm.group(1))
        # keep .globl/.type? drop: they would make undefined symbols
        continue
    # jump tables in data sections that point into the removed code
    line = re.sub(r'^(\s*\.(?:quad|long)\s+)\.L\w+\s*$', r'\g<1>0\n', line)
    out.append(line)
open(dst, "w").writelines(out)
print("\n".join(removed), file=sys.stderr)
