"""spills.py A.s B.s [funcs...]: static (%rsp) loads/stores per function (all text lines between labels)."""
import re, sys
def parse(path):
    funcs, cur = {}, None
    for line in open(path):
        m = re.match(r'^([A-Za-z_][\w.]*):', line)
        if m: cur = m.group(1); funcs.setdefault(cur, [0, 0, 0]); continue
        if cur is None: continue
        s = line.strip()
        if not s or s.startswith('.'): continue
        funcs[cur][2] += 1
        if re.match(r'mov\w*\s+-?\d+\(%rsp\),\s*%', s): funcs[cur][0] += 1
        elif re.match(r'mov\w*\s+%\w+,\s*-?\d+\(%rsp\)', s): funcs[cur][1] += 1
    return funcs
a, b = parse(sys.argv[1]), parse(sys.argv[2])
names = sys.argv[3:] or sorted(a)
print(f"{'function':32} {'loadsA':>7} {'loadsB':>7} {'storesA':>7} {'storesB':>7} {'insnA':>6} {'insnB':>6}")
for n in names:
    x, y = a.get(n, [0,0,0]), b.get(n, [0,0,0])
    if x[2] == 0 and y[2] == 0: continue
    print(f"{n:32} {x[0]:7} {y[0]:7} {x[1]:7} {y[1]:7} {x[2]:6} {y[2]:6}")
tot = lambda d: [sum(v[i] for v in d.values()) for i in range(3)]
print("TOTAL", tot(a), tot(b))
