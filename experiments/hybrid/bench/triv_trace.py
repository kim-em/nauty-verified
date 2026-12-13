"""Test scaffolding (triv_model_test.sh): writes a scratch copy of c/opt/naugraph.c in which
refine calls nv_trace_triv (triv_trace.inc, appended) instead of refine_trivial, and
refine_trivial counts its paths in the global nv_cov (written only; the boolean of the
active test is unchanged, as the counter is incremented only when NV_IS holds).

usage: triv_trace.py OUT.c"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, anchor text in refine_trivial, replacement)
COV = [
    ("unlink", "if (cell1 != 0) count[prev] = next;",
     "if (cell1 != 0) { nv_cov[0]++; count[prev] = next; } else nv_cov[1]++;"),
    ("single0", None, None),
    ("split", "ptn[c2] = level;", "nv_cov[2]++; ptn[c2] = level;"),
    ("isact", "if (NV_IS(active,cell1) || c2-cell1 >= cell2-c1)",
     "if ((NV_IS(active,cell1) && ++nv_cov[3]) || c2-cell1 >= cell2-c1)"),
    ("add-c1", "NV_ADD(active,c1);", "nv_cov[4]++; NV_ADD(active,c1);"),
    ("add-cell1", "NV_ADD(active,cell1);", "nv_cov[5]++; NV_ADD(active,cell1);"),
    ("hint-c1", "if (c1 == cell2) hint = c1;", "if (c1 == cell2) { nv_cov[6]++; hint = c1; }"),
    ("hint-cell1", "if (c2 == cell1) hint = cell1;",
     "if (c2 == cell1) { nv_cov[7]++; hint = cell1; }"),
    ("nosplit-in", "        prev = cell1;\n",
     "        if (!(c2 >= cell1 && c1 <= cell2)) nv_cov[c2 >= cell1 ? 8 : 9]++;\n"
     "        prev = cell1;\n"),
    ("nosplit-out", None, None),
]


def main():
    out = Path(sys.argv[1])
    src = (ROOT / "c/opt/naugraph.c").read_text()
    a = src.index("long\nrefine_trivial(struct nv_triv *a)\n{")
    b = src.index("\n}\n", a)
    body = src[a:b]
    for _, anchor, rep in COV:
        if anchor is None:
            continue
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, rep)
    src = src[:a] + body + src[b:]
    call = "longcode = refine_trivial(&nv_triv_arg);"
    assert src.count(call) == 1
    src = src.replace(call, "longcode = nv_trace_triv(&nv_triv_arg);")
    proto = "long refine_trivial(struct nv_triv *a);\n"
    assert src.count(proto) == 1
    src = src.replace(proto, proto + f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
                      "long nv_trace_triv(struct nv_triv *a);\n")
    src += f'\n#include "{HERE / "triv_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _, _ in COV))


if __name__ == "__main__":
    main()
