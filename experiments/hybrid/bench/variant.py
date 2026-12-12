"""Exploration only (never a frame): build an unproved dense variant with
CompCert4Lean (track 1's explore.build), optionally swapping named functions for
gcc -O2 code (proxy.sh) as a stand-in for hand-written assembly.

usage: variant.py COMPCERT OUT_DIR NAME [--gcc FN ...]
NAME is a track-1 candidate (window2, trivout, ...) or one of the extras below."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import CANDIDATES, replace_once  # noqa: E402
from explore import build  # noqa: E402


def global_trivout(original):
    return replace_once(CANDIDATES["trivout"](original), "static long\nrefine_trivial(", "long\nrefine_trivial(")


def global_bestcell(original):
    return replace_once(CANDIDATES["window2"](original), "static int\nbestcell(", "int\nbestcell(")


POPAND = """int
nv_popand(set *s1, set *s2, int n)
{
    int cnt,c1;
    setword x;

    cnt = 0;
    for (c1 = n; --c1 >= 0;)
        if ((x = ((*s1++) & (*s2++))) != 0)
            cnt += POPCOUNT(x);
    return cnt;
}

"""


def popand(original):
    """window2, with refine's windowed intersection count outlined into nv_popand(set1, set2, wn)."""
    text = CANDIDATES["window2"](original)
    for indent in ["                ", "                    "]:
        loop = (f"{indent}set1 = workset + wlo;\n{indent}set2 = GRAPHROW(g,lab[i],m) + wlo;\n{indent}cnt = 0;\n"
                f"{indent}for (c1 = wn; --c1 >= 0;)\n{indent}    if ((x = ((*set1++) & (*set2++))) != 0)\n"
                f"{indent}        cnt += POPCOUNT(x);\n")
        text = replace_once(text, loop, f"{indent}cnt = nv_popand(workset + wlo,GRAPHROW(g,lab[i],m) + wlo,wn);\n")
    return replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                        POPAND + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")


NONTRIVIAL_START = "            for (cell1 = 0; cell1 < n; cell1 = cell2 + 1)\n            {\n                for (cell2 = cell1; ptn[cell2] > level; ++cell2) {}\n                if (cell1 == cell2) continue;\n                i = cell1;\n"
NONTRIVIAL_END = "        }\n    }\n\n    longcode = MASH(longcode,*numcells);\n"


def nontrivout(original):
    """window2, with refine's (the general-m version, first occurrence) nontrivial-splitter cell loop outlined into a global function.
    The static work arrays are passed explicitly so the gcc stand-in uses refine's."""
    text = CANDIDATES["window2"](original)
    a = text.index(NONTRIVIAL_START)
    b = text.index(NONTRIVIAL_END, a)
    body = text[a:b]
    body = body.replace("\n            ", "\n    ").replace("            for (cell1", "    for (cell1", 1)
    fn = ("long\nrefine_nontrivial(graph *g, int *lab, int *ptn, int level, int *numcells, int *count,\n"
          "    set *active, int *hintp, long longcode, int m, int n, set *workset, int wlo, int wn,\n"
          "    int *bucket, int *workperm)\n{\n"
          "    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,maxcell,maxpos,hint;\n    setword x;\n    set *set1,*set2;\n\n"
          "    hint = *hintp;\n    maxpos = 0;\n" + body + "    *hintp = hint;\n    return longcode;\n}\n\n")
    text = (text[:a] + "            longcode = refine_nontrivial(g,lab,ptn,level,numcells,count,active,&hint,"
            "longcode,m,n,workset,wlo,wn,bucket,workperm);\n" + text[b:])
    return replace_once(text, "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,",
                        fn + "void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")


EXTRA = {"popand": popand, "nontrivout": nontrivout, "trivout-global": global_trivout, "bestcell-global": global_bestcell}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("compcert", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("name")
    ap.add_argument("--gcc", nargs="*", default=[])
    args = ap.parse_args()
    rewrite = EXTRA.get(args.name) or CANDIDATES[args.name]
    out = args.out.resolve()
    with tempfile.TemporaryDirectory() as work:
        build("dense", {"naugraph": rewrite}, args.compcert.resolve(), [ROOT / ".lake/guard-headers"],
              Path(work), out / "compcert")
    if args.gcc:
        source = out / "naugraph.c"
        source.write_text(rewrite(ROOT / "c/nauty-2.9.3/naugraph.c"))
        subprocess.run([HERE / "proxy.sh", out / "compcert/dense.s", source, out / "proxy", *args.gcc], check=True)


if __name__ == "__main__":
    main()
