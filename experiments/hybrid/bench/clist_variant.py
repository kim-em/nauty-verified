"""Exploration only (never a frame): track 1's clist naugraph.c (opt/track1 a88f156) with
refine's list-walking nontrivial pass outlined into the global
`long refine_clist(struct nv_cl *a)`, the form a track-2 replacement would take. Built with
the trio passes; measure a gcc stand-in with proxy.sh (PROXY_CFLAGS="-mpopcnt -DNV_HWPOP").

With --cells, the pass is outlined instead as cellslist (c_source.cells_list_source), the
form asm/refine_cells_list.S replaces (cells_list.sh links it).

usage: clist_variant.py CLIST_NAUGRAPH_C [--cells] COMPCERT OUT_DIR | [--cells] --c FILE"""
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import cells_list_source, replace_once  # noqa: E402

START = "            prev = 0;\n            for (cell1 = 0; cell1 < n; cell1 = next)\n"
END = "        }\n    }\n\n    longcode = MASH(longcode,*numcells);\n"

HEAD = """struct nv_cl {
    graph *g;
    int *lab,*ptn,*numcells,*count,*bucket,*workperm;
    set *active,*workset;
    int level,m,n,wlo,wn,hint,maxpos;
    long longcode;
};
static struct nv_cl nv_cl_arg;
long refine_clist(struct nv_cl *a);
#ifdef NV_HWPOP
#define NV_POP(x) __builtin_popcountl(x)
#else
#define NV_POP(x) POPCOUNT(x)
#endif

"""


def outline(text):
    a = text.index(START)
    b = text.index(END, a)
    loop = text[a:b]
    call = ("            nv_cl_arg.g = g; nv_cl_arg.lab = lab; nv_cl_arg.ptn = ptn;\n"
            "            nv_cl_arg.numcells = numcells; nv_cl_arg.count = count; nv_cl_arg.bucket = bucket;\n"
            "            nv_cl_arg.workperm = workperm; nv_cl_arg.active = active; nv_cl_arg.workset = workset;\n"
            "            nv_cl_arg.level = level; nv_cl_arg.m = m; nv_cl_arg.n = n; nv_cl_arg.wlo = wlo;\n"
            "            nv_cl_arg.wn = wn; nv_cl_arg.hint = hint; nv_cl_arg.maxpos = maxpos;\n"
            "            nv_cl_arg.longcode = longcode;\n"
            "            longcode = refine_clist(&nv_cl_arg);\n"
            "            hint = nv_cl_arg.hint; maxpos = nv_cl_arg.maxpos;\n")
    body = "\n".join(l[8:] if l.startswith("        ") else l for l in loop.split("\n"))
    body = body.replace("POPCOUNT(x)", "NV_POP(x)")
    fn = ("long\nrefine_clist(struct nv_cl *a)\n{\n"
          "    graph *g; int *lab,*ptn,*numcells,*count,*bucket,*workperm; set *active,*workset;\n"
          "    int level,m,n,wlo,wn,hint,maxpos; long longcode;\n"
          "    int i,c1,c2,cell1,cell2,cnt,bmin,bmax,maxcell,prev,next;\n    setword x;\n    set *set1,*set2;\n\n"
          "    g = a->g; lab = a->lab; ptn = a->ptn; numcells = a->numcells; count = a->count;\n"
          "    bucket = a->bucket; workperm = a->workperm; active = a->active; workset = a->workset;\n"
          "    level = a->level; m = a->m; n = a->n; wlo = a->wlo; wn = a->wn; hint = a->hint;\n"
          "    maxpos = a->maxpos; longcode = a->longcode;\n"
          + body.rstrip() + "\n    a->hint = hint; a->maxpos = maxpos;\n    return longcode;\n}\n\n")
    text = text[:a] + call + text[b:]
    i = text.index("void\nrefine(graph *g, int *lab, int *ptn, int level, int *numcells,")
    return text[:i] + HEAD + fn + text[i:]


def main():
    args = sys.argv[1:]
    src = Path(args.pop(0)).read_text()
    cells = args[0] == "--cells"
    if cells:
        args.pop(0)
    out_c = cells_list_source(src) if cells else outline(src)
    if args[0] == "--c":
        Path(args[1]).write_text(out_c)
        return
    from explore import build  # noqa: E402
    compcert, out = Path(args[0]).resolve(), Path(args[1]).resolve()
    with tempfile.TemporaryDirectory() as w:
        print(build("dense", {"naugraph": lambda p: out_c}, compcert, [ROOT / ".lake/guard-headers"], Path(w), out,
                    "constprop,cse,redundancy"))


if __name__ == "__main__":
    main()
