"""Test scaffolding (bc_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
bestcell's body runs as `long bestcell_core(struct nv_bc *a)` (design: c/opt's own
bestcell_core if it has one, else bestcell's body moved into one, loading the struct's
fields into locals of the same names) and bestcell calls it through nv_trace_bc
(bc_trace.inc, appended). bestcell_core counts its paths in the global nv_cov (written
only; the counters do not change any tested value).

usage: bc_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor text in bestcell's body, replacement)
COV = [
    ("nnt0", "if (nnt == 0) return n;", "if (nnt == 0) { nv_cov[0]++; return n; }\n"
     "    if (nnt == 1) nv_cov[1]++;"),
    ("nnt1", None, None),
    ("pair", "wlo = lab[i];\n", "nv_cov[2]++; wlo = lab[i];\n"),
    ("pair-bump", "& 1)\n                {\n                    ++bucket[v1];",
     "& 1)\n                {\n                    nv_cov[3]++; ++bucket[v1];"),
    ("window", "EMPTYSET(workset,m);", "nv_cov[4]++; EMPTYSET(workset,m);"),
    ("window-bump", "if (setword1 != 0 && setword2 != 0)\n            {",
     "if (setword1 != 0 && setword2 != 0)\n            {\n                nv_cov[5]++;"),
    ("window-wide", "for (wn = m; workset[wn-1] == 0; --wn) {}",
     "for (wn = m; workset[wn-1] == 0; --wn) {}\n"
     "        if (wn - wlo > 1) nv_cov[6]++; if (wlo > 0) nv_cov[7]++;"),
    ("window-wlo>0", None, None),
    ("argmax-new", "v1 = i;\n            v2 = bucket[i];", "nv_cov[8]++; v1 = i;\n            v2 = bucket[i];"),
    ("argmax-tie", "if (bucket[i] > v2)", "if ((bucket[i] == v2 && ++nv_cov[9] && 0) || bucket[i] > v2)"),
    ("v1>0", "return (int)workperm[v1];", "if (v1 > 0) nv_cov[10]++;\n    return (int)workperm[v1];"),
]

STRUCT = """struct nv_bc
{
    graph *g;
    int *lab,*ptn,*workperm;
    set *workset;
    int *bucket;
    int level,m,n;
};
long bestcell_core(struct nv_bc *a);
"""

HEAD = "static int\nbestcell(const graph *g, const int *lab, const int *ptn, int level,\n         int tc_level, int m, int n)\n{"


def instrument(body):
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, rep)
    return body


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    core = "long\nbestcell_core(struct nv_bc *a)\n{"
    pre = f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\nlong nv_trace_bc(struct nv_bc *a);\n"
    if core in src:
        a = src.index(core)
        b = src.index("\n}\n", a)
        src = src[:a] + instrument(src[a:b]) + src[b:]
        call = "bestcell_core(&nv_bc_arg)"
        assert src.count(call) == 1
        src = src.replace(call, "nv_trace_bc(&nv_bc_arg)")
        proto = "long bestcell_core(struct nv_bc *a);\n"
        assert src.count(proto) == 1
        src = src.replace(proto, proto + pre)
    else:
        a = src.index(HEAD)
        b = src.index("\n}\n", a)
        fn = src[a:b]
        e = fn.index("#endif\n") + len("#endif\n")
        decls = fn[len(HEAD):fn.index("#if !MAXN")]
        body = instrument(fn[e:])
        new = (fn[:e] +
               "    struct nv_bc s;\n    s.g = (graph*)g; s.lab = (int*)lab; s.ptn = (int*)ptn;\n"
               "    s.workperm = workperm; s.workset = workset; s.bucket = bucket;\n"
               "    s.level = level; s.m = m; s.n = n;\n"
               "    return (int)nv_trace_bc(&s);\n}\n\n"
               "long\nbestcell_core(struct nv_bc *a)\n{\n"
               "    const graph *g = a->g; const int *lab = a->lab, *ptn = a->ptn;\n"
               "    int *workperm = a->workperm; set *workset = a->workset; int *bucket = a->bucket;\n"
               "    int level = a->level, m = a->m, n = a->n;\n" + decls + body)
        src = src[:a] + STRUCT + pre + new + src[b:]
    src += f'\n#include "{HERE / "bc_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
