"""Print the compiler's externalized assembly, assemble the replaced routines, and link the objects.

Both programs call the leaf `nextelement`. The dense program also calls `refine_core`,
`refine_cells`, `refine_trivial`, `bestcell_core` and `isautom_core`, linked from
`asm/refine_core.S`, `asm/refine_cells.S`, `asm/refine_trivial.S`, `asm/bestcell_core.S` and
`asm/isautom_core.S`; `refine_core` calls `refine_cells` and `refine_trivial`, and the three are
linked in this order, next to each other, so that check.sh decodes them as one contiguous
`rcProgram` (rc_programs.py checks the order and the gaps); the sparse program (which does not link `naugraph`)
calls `refine_sg_pure` and `bestcell_sg_core`, linked from `asm/refine_sg.S` and
`asm/bestcell_sg_core.S`.

As in scripts/build_binary.sh, every function start is aligned to 64 bytes: the printed
compiler output by scripts/align_functions.py, each routine by one `.align 64` inserted
after its `.text`. scripts/check_align_diff.py checks both rewrites: only `.align` lines
change or are inserted. The padding lies between functions and is never executed."""
import json
import os
from pathlib import Path
import subprocess
import sys


def link(c4l, compcert, original, out, kind="dense"):
    here = Path(__file__).resolve().parent
    cc = os.environ.get("CC", "cc")
    request = json.loads((original / "print.json").read_text())
    request.update(input=str(out / "asm.json"), output=str(out / f"{kind}.s"))
    bridge = c4l / ".lake/prototype/bridge/bridge"
    response = subprocess.run([bridge], input=json.dumps(request), text=True, capture_output=True,
                              env={**os.environ, "COMPCERT_CONFIG": str(compcert / "compcert.ini")}, check=True)
    if not json.loads(response.stdout)["ok"]:
        raise ValueError(response.stdout)
    root = here.parents[1]
    printed = out / f"{kind}.printed.s"
    printed.write_text((out / f"{kind}.s").read_text())
    subprocess.run(["python3", root / "scripts/align_functions.py", out / f"{kind}.s"], check=True)
    subprocess.run(["python3", root / "scripts/check_align_diff.py", printed, out / f"{kind}.s"], check=True)
    subprocess.run([cc, "-c", out / f"{kind}.s", "-o", out / f"{kind}.o"], check=True)

    def routine(src, obj):
        lines = src.read_text().split("\n")
        i = lines.index(".text")
        aligned = out / (obj + ".S")
        aligned.write_text("\n".join(lines[:i + 1] + ["\t.align\t64"] + lines[i + 1:]))
        subprocess.run(["python3", root / "scripts/check_align_diff.py", "--insert", src, aligned], check=True)
        subprocess.run([cc, "-c", aligned, "-o", out / (obj + ".o")], check=True)
        return out / (obj + ".o")

    routines = [("nextelement", routine(here.parent / "kraken/nextelement.S", "leaf"))]
    if kind == "dense":
        # refine_core, refine_cells, refine_trivial: in this order and adjacent (rc_programs.py).
        routines.append(("refine_core", routine(here / "asm/refine_core.S", "rc")))
        routines.append(("refine_cells", routine(here / "asm/refine_cells.S", "cells")))
        routines.append(("refine_trivial", routine(here / "asm/refine_trivial.S", "triv")))
        routines.append(("bestcell_core", routine(here / "asm/bestcell_core.S", "bc")))
        routines.append(("isautom_core", routine(here / "asm/isautom_core.S", "ia")))
    else:
        routines.append(("refine_sg_pure", routine(here / "asm/refine_sg.S", "sg")))
        routines.append(("bestcell_sg_core", routine(here / "asm/bestcell_sg_core.S", "bs")))
    # Require an actual reference resolved by the linker across these objects. With refine_core
    # external, the compiled callers need not call refine_cells and refine_trivial themselves:
    # refine_core's object references them.
    def undefined(obj):
        return subprocess.check_output(["nm", "-u", obj], text=True).split()
    callers = undefined(out / f"{kind}.o")
    inner = undefined(out / "rc.o") if kind == "dense" else []
    for name, _ in routines:
        if name not in callers and not (name in ("refine_cells", "refine_trivial") and name in inner):
            raise ValueError(f"compiled callers have no external {name} reference")
    subprocess.run([cc, "-no-pie", "-o", out / f"{kind}-hybrid", out / f"{kind}.o",
                    *[obj for _, obj in routines],
                    original / "io_stdio.o", compcert / "runtime/libcompcert.a"], check=True)


if __name__ == "__main__":
    paths = [Path(arg).resolve() for arg in sys.argv[1:5]]
    link(*paths, *sys.argv[5:])
