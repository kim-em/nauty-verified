"""Test scaffolding (sg_model_test.sh): writes a scratch copy of c/opt/nausparse.c in which
refine_sg calls nv_trace_pure (sg_trace.inc, appended) instead of refine_sg_pure, and
refine_sg_pure counts its rare paths in the global nv_cov (written only).

usage: sg_trace.py OUT.c [THRESHOLDS]

THRESHOLDS "small" also lowers the mark wraparound from 32000 to 40 (in the copy only; the
model's 32000 is then wrong, so that build is only for exercising the C, not checked)."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

# (category, unique anchor text in refine_sg_pure, counter inserted before it)
COV = [
    ("init", "cst[lab[i]] = j;"),
    ("trivsplit", "trivsplit = 1;"),
    ("nontriv-pick", "trivsplit = ptn[isplit] <= level;"),
    ("mv1-reset", "mv1 = 1;"),
    ("mv2-reset", "mv2 = 1;"),
    ("extra", "/* sortindirect(lab+v3,hits,j-v3)"),
    ("insertion", "t1 = lab[x0+si];"),
    ("partition", "if (nn < 320)"),
    ("median9", "p1 = hits[lab[x0]]; p2 = hits[lab[x0+1]];"),
    ("frag", "ptn[k] = level;\n                            ++numcells;"),
    ("bigpos-swap", "NV_SGDEL(act[bigpos]);"),
    ("triv-split", "if (v2 == v1+1) cst[lab[v1]] = n;"),
    ("nt-two", "if (j == v3)"),
    ("hit-zero", "hits[lab[k]] = 0;"),
]


def main():
    out = Path(sys.argv[1])
    small = len(sys.argv) > 2 and sys.argv[2] == "small"
    src = (ROOT / "c/opt/nausparse.c").read_text()
    a = src.index("refine_sg_pure(struct nv_sg *a)\n{")
    b = src.index("\nvoid\nrefine_sg(", a)
    body = src[a:b]
    for i, (_, anchor) in enumerate(COV):
        assert body.count(anchor) == 1, anchor
        body = body.replace(anchor, f"nv_cov[{i}]++; " + anchor)
    if small:
        assert body.count(">= 32000") == 2
        body = body.replace(">= 32000", ">= 40")
    src = src[:a] + body + src[b:]
    # The caller passes the graph's elen, which the harness never sets (SG_INIT then
    # malloc: elen = 0), while e holds nde entries (SparseGraphAt knows nde, not elen).
    # Until c/opt/nausparse.c passes nde, the copy does (caller side only).
    elen = "nv_sg_arg.elen = ((sparsegraph*)g)->elen;"
    if elen in src:
        src = src.replace(elen, "nv_sg_arg.elen = ((sparsegraph*)g)->nde;")
        print("PATCHED: caller passes nde as elen", file=sys.stderr)
    call = "longcode = refine_sg_pure(&nv_sg_arg);"
    assert src.count(call) == 1
    src = src.replace(call, "longcode = nv_trace_pure(&nv_sg_arg);")
    proto = "long refine_sg_pure(struct nv_sg *a);\n"
    assert src.count(proto) == 1
    src = src.replace(proto, proto + f"#define NV_NCOV {len(COV)}\nlong nv_cov[NV_NCOV];\n"
                      "long nv_trace_pure(struct nv_sg *a);\n")
    src += f'\n#include "{HERE / "sg_trace.inc"}"\n'
    out.write_text(src)
    print(" ".join(c for c, _ in COV))


if __name__ == "__main__":
    main()
