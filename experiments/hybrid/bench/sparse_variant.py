"""Exploration only (never a frame): build an unproved sparse variant with CompCert4Lean
(track 1's explore.build, with the trio passes) from c/opt/nausparse.c with one of refine_sg's loops outlined into
a static function, as a target for a hand-written routine (measure with sparse_proxy.py).

usage: sparse_variant.py COMPCERT OUT_DIR NAME     NAME: cellstart, triv, nontriv"""
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import sparse_candidate_source, replace_once  # noqa: E402
from explore import build  # noqa: E402

PROTO_AT = "static int\nrefine_sg_trivhits(int *lab, int n, size_t *v, int *d, int *e, int isplit);\n"
FN_AT = "static int\nrefine_sg_hits(int *lab, int *ptn, int level, int n, size_t *v, int *d, int *e, int isplit)\n{"

CELLSTART_LOOP = """    for (i = 0; i < n; )
    {
     /* Just here, i is a cell starting position */
        if (ptn[i] <= level)
        {
            CELLSTART[lab[i]] = n;
            ++i;
        }
        else
        {
            j = i;
            do
            {
                CELLSTART[lab[i]] = j;
            } while (ptn[i++] > level);
        }
    }
"""


def cellstart(text):
    fn = ("static void\nrefine_sg_cellstart(int *lab, int *ptn, int level, int n, int *cst)\n{\n"
          "    int i,j;\n\n" + CELLSTART_LOOP.replace("CELLSTART", "cst") + "}\n\n")
    text = replace_once(text, CELLSTART_LOOP, "    refine_sg_cellstart(lab,ptn,level,n,CELLSTART);\n")
    text = replace_once(text, PROTO_AT, PROTO_AT + "static void\nrefine_sg_cellstart(int *lab, int *ptn, int level, int n, int *cst);\n")
    return replace_once(text, FN_AT, fn + FN_AT)


def block(text, start, end):
    a = text.index(start)
    b = text.index(end, a)
    return a, b


def outline_branch(text, name, start, end, locals_):
    """Outline the branch body text[start:end] (inside the iteration of refine_sg) into
    static long name(...), which returns longcode and updates nactive through a pointer."""
    a, b = block(text, start, end)
    body = text[a + len(start):b]
    # The body is indented by 12; the function body by 4.
    body = "\n".join(l[8:] if l.startswith("        ") else l for l in body.split("\n"))
    sig = (f"static long\n{name}(int *lab, int *ptn, int level, int *numcells, set *active, int n,\n"
           "    size_t *v, int *d, int *e, int isplit, int *nap, long longcode)")
    fn = (sig + "\n{\n    " + locals_ + "\n    int nactive;\n\n    nactive = *nap;\n" + body.rstrip()
          + "\n    *nap = nactive;\n    return longcode;\n}\n\n")
    call = (f"{start}            longcode = {name}(lab,ptn,level,numcells,active,n,v,d,e,isplit,"
            "&nactive,longcode);\n")
    text = text[:a] + call + text[b:]
    text = replace_once(text, PROTO_AT, PROTO_AT + sig + ";\n")
    return replace_once(text, FN_AT, fn + FN_AT)


def triv(text):
    return outline_branch(text, "refine_sg_triv", "        if (trivsplit)\n        {\n",
                          "        }\n        else  /* non-trivial splitting */",
                          "int i,j,k,v1,v2,v3,lj,hitcells;")


def nontriv(text):
    return outline_branch(text, "refine_sg_nontriv", "        else  /* non-trivial splitting */\n        {\n",
                          "        }\n    }\n\n    longcode = MASH(longcode,*numcells);",
                          "int i,j,k,l,v1,v2,v3,w1,w2,w3,lj,hitcells,size,bigsize,bigpos;")


VARIANTS = {"cellstart": cellstart, "triv": triv, "nontriv": nontriv,
            "both": lambda t: nontriv(triv(t)), "all": lambda t: cellstart(nontriv(triv(t)))}


def main():
    compcert, out, name = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3]
    rewrite = lambda p: VARIANTS[name](sparse_candidate_source(p))
    if len(sys.argv) > 4:
        Path(sys.argv[4]).write_text(rewrite(ROOT / "c/nauty-2.9.3/nausparse.c"))
        return
    with tempfile.TemporaryDirectory() as w:
        print(build("sparse", {"nausparse": rewrite}, compcert, [ROOT / ".lake/guard-headers"], Path(w), out,
                    "constprop,cse,redundancy"))


if __name__ == "__main__":
    main()
