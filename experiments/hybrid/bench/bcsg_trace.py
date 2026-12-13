"""Test scaffolding (bcsg_model_test.sh): writes a scratch copy of c/opt/nausparse.c in which
bestcell_sg's body runs as `long bestcell_sg_core(struct nv_bcsg *a)` (bcsg_split.py's split,
compiled with -DBCSG_C) and the wrapper bestcell_sg calls it through nv_trace_bcsg
(bcsg_trace.inc, appended). The core and bestcell_sg_count count their paths in the global
nv_cov (written only; the counters do not change any tested value).

usage: bcsg_trace.py OUT.c   (prints the path categories)"""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor text in the C core, replacement); None: counted elsewhere
COV = [
    ("nnt0", "if (nnt == 0) return n;",
     "if (nnt == 0) { nv_cov[0]++; return n; }\n    if (nnt == 1) nv_cov[1]++;"),
    ("nnt1", None, None),
    ("break", "if (maxcnt >= nnt) break;", "if (maxcnt >= nnt) { nv_cov[2]++; break; }"),
    ("skip", "if (di > maxcnt)\n", "if (!(di > maxcnt)) nv_cov[3]++;\n        if (di > maxcnt)\n"),
    ("di0", "hitcells = 0;\n", "hitcells = 0;\n    if (di <= 0) nv_cov[4]++;\n"),
    ("hit-single", "if (k != n)\n", "if (k == n) nv_cov[5]++;\n            if (k != n)\n"),
    ("push", "if (hts[k] == 0) stack[hitcells++] = k;",
     "if (hts[k] == 0) { nv_cov[6]++; stack[hitcells++] = k; } else nv_cov[7]++;"),
    ("repeat", None, None),
    ("nohits", "    cnt = 0;\n", "    if (hitcells == 0) nv_cov[8]++;\n    cnt = 0;\n"),
    ("join", "if (hts[k] < sz[k]) ++cnt;", "if (hts[k] < sz[k]) { nv_cov[9]++; ++cnt; } else nv_cov[10]++;"),
    ("full", None, None),
    ("better-i>0", "j = i;\n                maxcnt = k;",
     "if (i > 0) nv_cov[11]++;\n                j = i;\n                maxcnt = k;"),
    ("tie", "if (k > maxcnt)", "if (k == maxcnt) nv_cov[12]++;\n            if (k > maxcnt)"),
    ("e0", None, None),           # bcsg_trace.inc: the e = nv_bcsg_e0, elen = 1 convention
    ("synth", None, None),        # bcsg_trace.inc: a synthetic all-singleton call
]


def main():
    out = Path(sys.argv[1])
    tmp = out.with_suffix(".split.c")
    subprocess.run([sys.executable, str(HERE / "bcsg_split.py"), str(ROOT / "c/opt/nausparse.c"), str(tmp)],
                   check=True)
    src = tmp.read_text()
    a = src.index("#ifdef BCSG_C\n")
    b = src.index("#endif\n", a)
    core = src[a:b]
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert core.count(anchor) == 1, anchor
        core = core.replace(anchor, rep)
    src = src[:a] + core + src[b:]
    proto = "long bestcell_sg_core(struct nv_bcsg *a);\n"
    assert src.count(proto) == 1
    src = src.replace(proto, proto + f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
                      "long nv_trace_bcsg(struct nv_bcsg *a);\n")
    call = "return (int)bestcell_sg_core(&nv_bcsg_arg);"
    assert src.count(call) == 1
    src = src.replace(call, "return (int)nv_trace_bcsg(&nv_bcsg_arg);")
    src += f'\n#include "{HERE / "bcsg_trace.inc"}"\n'
    out.write_text(src)
    tmp.unlink()
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
