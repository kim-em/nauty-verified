"""Test scaffolding (ps_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
testcanlab and updatecan call `long permset_core(set *set1, set *set2, int m, int n, int *perm)`
through nv_trace_ps (ps_trace.inc, appended). If c/opt has no permset_core yet, the frozen
C (CORE below, the text of the proposed c/opt change) is inserted before testcanlab and the
two calls of nautil's permset are replaced, as the proposed change does. permset_core counts
its paths in the global nv_cov (written only; the counters do not change any tested value).
The categories "m>1", "empty", "dirty" (set2 nonzero at entry) and "updatecan" are counted
by the tracer.

usage: ps_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

CORE = "/*****************************************************************************\n*                                                                            *\n*  permset_core(set1,set2,m,n,perm) is nautil's permset(set1,set2,m,perm):   *\n*  set2 = {perm[i] | i in set1}, where set1 has no element >= n and perm     *\n*  has n entries.  It reads no global table.                                 *\n*                                                                            *\n*****************************************************************************/\n\nlong\npermset_core(set *set1, set *set2, int m, int n, int *perm)\n{\n    int w,b,pos;\n    setword setw,x;\n\n    for (w = 0; w < m; ++w) set2[w] = 0;\n    for (w = 0; w < m; ++w)\n    {\n        setw = set1[w];\n        while (setw)\n        {\n            x = setw;\n            b = 0;\n            if ((x & 0xFFFFFFFF00000000UL) == 0) { b = 32; x <<= 32; }\n            if ((x & 0xFFFF000000000000UL) == 0) { b += 16; x <<= 16; }\n            if ((x & 0xFF00000000000000UL) == 0) { b += 8; x <<= 8; }\n            if ((x & 0xF000000000000000UL) == 0) { b += 4; x <<= 4; }\n            if ((x & 0xC000000000000000UL) == 0) { b += 2; x <<= 2; }\n            if ((x & 0x8000000000000000UL) == 0) b += 1;\n            setw &= BITMASK(b);\n            pos = perm[TIMESWORDSIZE(w) + b];\n            NV_ADD(set2,pos);\n        }\n    }\n    return 0;\n}\n\n"

# (category, anchor text in permset_core's body, replacement)
COV = [
    ("m>1", None, None),
    ("empty", None, None),
    ("dirty", None, None),
    ("updatecan", None, None),
    ("two-bits-word", "setw &= BITMASK(b);", "setw &= BITMASK(b); if (setw) nv_cov[4]++;"),
    ("bit-63", "if ((x & 0x8000000000000000UL) == 0) b += 1;",
     "if ((x & 0x8000000000000000UL) == 0) b += 1; if (b == 63) nv_cov[5]++;"),
    ("image-later-word", "NV_ADD(set2,pos);", "if (SETWD(pos) > w) nv_cov[6]++; NV_ADD(set2,pos);"),
    ("empty-word", "setw = set1[w];", "setw = set1[w]; if (!setw) nv_cov[7]++;"),
]

SIG = "long\npermset_core(set *set1, set *set2, int m, int n, int *perm)\n{"
CALLS = [("permset(GRAPHROW(g,lab[i],M),workset,M,workperm);",
          "permset_core(GRAPHROW(g,lab[i],M),workset,M,n,workperm);",
          "nv_trace_ps(GRAPHROW(g,lab[i],M),workset,M,n,workperm,0);"),
         ("permset(GRAPHROW(g,lab[i],M),ph,M,workperm);",
          "permset_core(GRAPHROW(g,lab[i],M),ph,M,n,workperm);",
          "nv_trace_ps(GRAPHROW(g,lab[i],M),ph,M,n,workperm,1);")]
TESTCANLAB = "/*****************************************************************************\n*                                                                            *\n*  testcanlab("


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    if SIG not in src:
        assert src.count(TESTCANLAB) == 1
        src = src.replace(TESTCANLAB, CORE + TESTCANLAB)
        for old, new, _ in CALLS:
            assert src.count(old) == 1, old
            src = src.replace(old, new)
    for _, new, traced in CALLS:
        assert src.count(new) == 1, new
        src = src.replace(new, traced)
    a = src.index(SIG)
    b = src.index("\n}\n", a)
    body = src[a:b]
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, rep)
    pre = (f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
           "long permset_core(set *set1, set *set2, int m, int n, int *perm);\n"
           "long nv_trace_ps(set *set1, set *set2, int m, int n, int *perm, int upd);\n")
    src = src[:a] + pre + body + src[b:]
    src += f'\n#include "{HERE / "ps_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
