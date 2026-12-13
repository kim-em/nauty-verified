"""Exploration only (never a frame): builds the "sg_pure" form (c_source.sg_pure; c/opt/nausparse.c on
opt/track2) of nausparse.c's refine_sg, the
routine asm/refine_sg.S replaces 1:1 (the sparse analogue of c_source.cells_pure).

refine_sg keeps its prologue (DYNALLOC1 of the work arrays, PREPAREMARKS1/2, the scan of
`active` into ACTIVE with nextelement, the early exit when nothing is active) and the rare
distance split (level <= 2, one trivial active cell, few cells: it calls distvals and
sortindirect), before which it builds CELLSTART itself. Everything else -- CELLSTART (unless
the distance split built it), the whole main loop with both hit passes inlined, the sorts
and the final MASH -- is the global

    long refine_sg_pure(struct nv_sg *a)

which takes every pointer and scalar from the static struct `nv_sg_arg`, reads no global
(the marks' values and sizes are fields, set bits are shifts), and makes no calls:

  * refine_sg_hits / refine_sg_trivhits are inlined;
  * sortints(HITCELL, hitcells) becomes Knuth's shellsort inline: HITCELL holds distinct
    cell starts, so every sort gives the same result;
  * sortindirect(lab+v3, HITS, j-v3) is sorttemplates.c's algorithm inline (its result
    order among equal keys fixes lab, so it is kept exactly), with its work stack of
    (offset, length) pairs in the struct's `stk` instead of the C stack;
  * RESETMARKS1/2 clear vm1/vm2 through the struct's sizes.

The routine writes back numcells, mv1 and mv2 (refine_sg copies them to *numcells,
vmark1_val and vmark2_val) and returns longcode before CLEANUP.

usage: sg_pure.py [--ident] COMPCERT OUT_DIR | --c FILE

--ident builds the unchanged sparse candidate the same way (the same-pipeline base)."""
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "experiments/optimization"))
from c_source import sparse_bc_out_source, sg_pure  # noqa: E402

def main():
    args = sys.argv[1:]
    ident = args[0] == "--ident"
    if ident:
        args = args[1:]
    out_c = sparse_bc_out_source(ROOT / "c/nauty-2.9.3/nausparse.c")
    if not ident:
        out_c = sg_pure(out_c)
    if args[0] == "--c":
        Path(args[1]).write_text(out_c)
        return
    from explore import build  # noqa: E402
    compcert, out = Path(args[0]).resolve(), Path(args[1]).resolve()
    with tempfile.TemporaryDirectory() as w:
        print(build("sparse", {"nausparse": lambda p: out_c}, compcert, [ROOT / ".lake/guard-headers"], Path(w), out,
                    "constprop,cse,redundancy"))


if __name__ == "__main__":
    main()
