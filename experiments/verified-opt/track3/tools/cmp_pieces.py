"""cmp_pieces.py OLDDIR NEWDIR NEWCHUNK : split NEWCHUNK's expected list at the old chunk
boundaries and compare each slice with the old chunk literal."""
import re, sys, glob
def load(d):
    ch = {}
    for f in sorted(glob.glob(d + "/Code*.lean")):
        cur = None
        for line in open(f):
            m = re.match(r"/-! ## (chunk\d+): \[0x([0-9a-f]+), 0x([0-9a-f]+)\)", line)
            if m: name, lo, hi = m[1], int(m[2], 16), int(m[3], 16); ch[name] = [lo, hi, []]; continue
            if line.startswith("noncomputable def chunk") and "_expected :" in line:
                mm = re.match(r"noncomputable def (chunk\d+)_expected", line)
                if mm: cur = ch[mm[1]][2]
                continue
            if cur is not None:
                s = line.strip()
                if s.startswith("("):
                    last = s.endswith("]")
                    s = s.rstrip("]").rstrip(",")
                    cur.append(s)
                    if last: cur = None
                else: cur = None
    return ch
old, new = load(sys.argv[1]), load(sys.argv[2])
lo, hi, lines = new[sys.argv[3]]
def size(s): return int(re.search(r", (\d+)\)$", s)[1])
addr = lo; withaddr = []
for s in lines: withaddr.append((addr, s)); addr += size(s)
assert addr == hi, (hex(addr), hex(hi))
olds = sorted((v[0], v[1], k, v[2]) for k, v in old.items() if lo <= v[0] < hi)
for olo, ohi, k, ol in olds:
    sl = [s for a, s in withaddr if olo <= a < ohi]
    # labels at olo with size 0 belong where? report
    if sl == ol: print(f"{k} [{olo:x},{ohi:x}) SAME ({len(ol)})"); continue
    print(f"{k} [{olo:x},{ohi:x}) DIFF old {len(ol)} new {len(sl)}")
    import difflib
    for d in list(difflib.unified_diff(ol, sl, lineterm="", n=0))[2:40]: print("   ", d[:220])
print("new tail beyond old:", [(hex(a), s[:120]) for a, s in withaddr if a >= max(o[1] for o in olds)][:3], "...")
