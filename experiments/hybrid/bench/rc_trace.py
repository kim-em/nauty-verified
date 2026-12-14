"""Test scaffolding (rc_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
refine's body after its allocations (refine_core's part) is bracketed by nv_rc_pre and
nv_rc_post (rc_trace.inc, appended), which snapshot its inputs and dump them with its
outputs, and in which the body counts its paths in the global nv_cov (written only; no
tested value changes).

usage: rc_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor text in refine's body, replacement)
COV = [
    ("trivial", "longcode = refine_trivial(&nv_triv_arg);",
     "nv_cov[0]++; longcode = refine_trivial(&nv_triv_arg);"),
    ("nontrivial", "longcode = refine_cells(&nv_cells_arg);",
     "nv_cov[1]++; longcode = refine_cells(&nv_cells_arg);"),
    ("pick-hint", "(split1 = hint, ISELEMENT(active,split1))",
     "(split1 = hint, ISELEMENT(active,split1) && ++nv_cov[2])"),
    ("pick-next", "|| (split1 = nextelement(active,M,split1)) >= 0",
     "|| ((split1 = nextelement(active,M,split1)) >= 0 && ++nv_cov[3])"),
    ("pick-wrap", "|| (split1 = nextelement(active,M,-1)) >= 0",
     "|| ((split1 = nextelement(active,M,-1)) >= 0 && ++nv_cov[4])"),
    ("exit-noactive", "    longcode = MASH(longcode,*numcells);\n    *code",
     "    if (*numcells < n) nv_cov[5]++; else nv_cov[6]++;\n"
     "    longcode = MASH(longcode,*numcells);\n    *code"),
    ("exit-discrete", None, None),
    ("wlo>0", "wn -= wlo;", "wn -= wlo; if (wlo > 0) nv_cov[7]++; if (wn > 1) nv_cov[8]++;"),
    ("wn>1", None, None),
    ("cellscan-link", "count[prev] = cell1;\n", "nv_cov[9]++; count[prev] = cell1;\n"),
]

PRE_ANCHOR = '    DYNALLOC1(int,bucket,bucket_sz,2*n+2,"refine");\n#endif\n'
POST_ANCHOR = "    *code = CLEANUP(longcode);\n}"


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    a = src.index("void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    b = src.index("#endif /* else case of MAXM==1 */", a)
    body = src[a:b]
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, rep)
    assert body.count(PRE_ANCHOR) == 1 and body.count(POST_ANCHOR) == 1
    body = body.replace(PRE_ANCHOR, PRE_ANCHOR +
                        "    nv_rc_pre(g,lab,ptn,level,numcells,count,active,workset,bucket,"
                        "workperm,m,n);\n")
    body = body.replace(POST_ANCHOR, "    *code = CLEANUP(longcode);\n    nv_rc_post(*code);\n}")
    src = src[:a] + body + src[b:]
    proto = "long refine_trivial(struct nv_triv *a);\n"
    assert src.count(proto) == 1
    src = src.replace(proto, proto + f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
                      "void nv_rc_pre(graph *g, int *lab, int *ptn, int level, int *numcells,"
                      " int *count, set *active, set *workset, int *bucket, int *workperm,"
                      " int m, int n);\nvoid nv_rc_post(int code);\n")
    src += f'\n#include "{HERE / "rc_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
