"""Test scaffolding (cells_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
refine calls nv_trace_cells (cells_trace.inc, appended) instead of refine_cells, and
refine_cells counts its paths in the global nv_cov (written only; no test's value changes).

usage: cells_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor text in refine_cells, replacement)
COV = [
    ("unlink", "if (cell1 != 0) count[prev] = next;",
     "if (cell1 != 0) { nv_cov[0]++; count[prev] = next; } else nv_cov[1]++;"),
    ("single0", None, None),
    ("uniform", "longcode = MASH(longcode,bmin+cell1);",
     "nv_cov[2]++; longcode = MASH(longcode,bmin+cell1);"),
    ("split", "for (i = bmin; i <= bmax; ++i) bucket[i] = 0;",
     "nv_cov[3]++; for (i = bmin; i <= bmax; ++i) bucket[i] = 0;"),
    ("frag", "NV_ADD(active,c1);", "nv_cov[4]++; NV_ADD(active,c1);"),
    ("hint", "if (c2-c1 == 1) hint = c1;", "if (c2-c1 == 1) { nv_cov[5]++; hint = c1; }"),
    ("ptn-store", "if (c2 <= cell2) ptn[c2-1] = level;",
     "if (c2 <= cell2) { nv_cov[6]++; ptn[c2-1] = level; } else nv_cov[7]++;"),
    ("last-frag", None, None),
    ("swap-active", "NV_DEL(active,maxpos);", "nv_cov[8]++; NV_DEL(active,maxpos);"),
    ("relink", "count[prev] = c1;\n", "nv_cov[9]++; count[prev] = c1;\n"),
    ("relink-single", "if (c1 != c2 && c1 != cell1)",
     "if (c1 == c2) nv_cov[10]++;\n            if (c1 != c2 && c1 != cell1)"),
]


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    a = src.index("long\nrefine_cells(struct nv_cells *a)\n{")
    b = src.index("\n}\n", a)
    body = src[a:b]
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, rep)
    src = src[:a] + body + src[b:]
    call = "longcode = refine_cells(&nv_cells_arg);"
    assert src.count(call) == 1
    src = src.replace(call, "longcode = nv_trace_cells(&nv_cells_arg);")
    proto = "long refine_cells(struct nv_cells *a);\n"
    assert src.count(proto) == 1
    src = src.replace(proto, proto + f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
                      "long nv_trace_cells(struct nv_cells *a);\n")
    src += f'\n#include "{HERE / "cells_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
