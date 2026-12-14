"""Test scaffolding (ia_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
isautom's body runs as `long isautom_core(graph *g, int *perm, int digraph, int m, int n)`
(c/opt's own isautom_core if it has one, else isautom's body moved into one, as ia_split.py
does) and isautom calls it through nv_trace_ia (ia_trace.inc, appended). isautom_core counts
its paths in the global nv_cov (written only; the counters do not change any tested value).
The categories "true", "false" and "m>1" are counted by the tracer.

usage: ia_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor texts in isautom's body (the first one present is used), replacement
# of the anchor's own text appended after it or put before it)
COV = [
    ("true", None, None),
    ("false", None, None),
    ("digraph", ["w = 0;\n"], "nv_cov[2]++; w = 0;\n"),
    ("w0>0", ["w = SETWD(pos);"], "w = SETWD(pos); if (w > 0) nv_cov[3]++;"),
    ("false-later-word", ["if (!ISELEMENT(pgp,posp)) return FALSE;", "if (!ISELEMENT(pgp,posp)) return 0;"],
     "if (!ISELEMENT(pgp,posp)) { if (w > (pos < 0 ? 0 : SETWD(pos))) nv_cov[4]++; return 0; }"),
    ("empty-next-word", ["setwd = pg[w];"], "setwd = pg[w]; if (!setwd) nv_cov[5]++;"),
    ("m>1", None, None),
    ("two-bits-word", ["setwd &= BITMASK(b);"], "setwd &= BITMASK(b); if (setwd) nv_cov[7]++;"),
]

HEAD = "boolean\nisautom(graph *g, int *perm, boolean digraph, int m, int n)\n{"
CORE = "long\nisautom_core(graph *g, int *perm, int digraph, int m, int n)\n{"


def instrument(body):
    for _, anchors, rep in COV:
        if anchors is None:
            continue
        hits = [a for a in anchors if body.count(a) == 1]
        assert hits, anchors
        body = body.replace(hits[0], rep)
    return body


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    pre = (f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
           "long isautom_core(graph *g, int *perm, int digraph, int m, int n);\n"
           "long nv_trace_ia(graph *g, int *perm, int digraph, int m, int n);\n")
    if CORE in src:
        a = src.index(CORE)
        b = src.index("\n}\n", a)
        src = src[:a] + instrument(src[a:b]) + src[b:]
        call = "isautom_core(g,perm,digraph,m,n)"
        w = src.index(HEAD)
        assert src.count(call) == 1 and src.index(call) > w
        src = src.replace(call, "nv_trace_ia(g,perm,digraph,m,n)")
        h = src.index(CORE)
        src = src[:h] + pre + src[h:]
    else:
        a = src.index(HEAD)
        b = src.index("/*****", a)
        body = src[a + len(HEAD):b]
        body = body.replace("return FALSE;", "return 0;").replace("return TRUE;", "return 1;")
        new = (pre + CORE + instrument(body) + "\n" + HEAD +
               "\n    return (boolean)nv_trace_ia(g,perm,digraph,m,n);\n}\n\n")
        src = src[:a] + new + src[b:]
    src += f'\n#include "{HERE / "ia_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
