"""Compare two static ELFs by virtual address: for each PT_LOAD of OLD, report the address
ranges whose bytes differ in NEW (or are missing). Usage: layout_check.py OLD NEW"""
import struct, sys
def segs(p):
    d = open(p, "rb").read()
    phoff, = struct.unpack_from("<Q", d, 32); n, = struct.unpack_from("<H", d, 56)
    out = []
    for i in range(n):
        t, f, off, va, _, fs, ms = struct.unpack_from("<IIQQQQQ", d, phoff + 56 * i)
        if t == 1: out.append((va, f, d[off:off + fs] + bytes(ms - fs)))
    return out
def byte_at(ss, a):
    for va, f, b in ss:
        if va <= a < va + len(b): return b[a - va]
    return None
old, new = segs(sys.argv[1]), segs(sys.argv[2])
for va, f, b in old:
    runs, start = [], None
    for i in range(len(b) + 1):
        diff = i < len(b) and byte_at(new, va + i) != b[i]
        if diff and start is None: start = i
        if not diff and start is not None: runs.append((va + start, va + i)); start = None
    span = " in %#x..%#x" % (runs[0][0], runs[-1][1]) if runs else ""
    print("segment %#x..%#x flags %d: %d differing ranges%s" % (va, va + len(b), f, len(runs), span))
    for lo, hi in runs[:8]: print("   %#x..%#x (%d bytes)" % (lo, hi, hi - lo))
for va, f, b in new:
    print("new segment %#x..%#x flags %d" % (va, va + len(b), f))
