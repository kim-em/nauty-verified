"""Print the compiler's externalized assembly, assemble the replaced routines, and link the objects.

Both programs call the leaf `nextelement`. The dense program also calls `refine_cells`,
linked from `asm/refine_cells.S`; the sparse program (which does not link `naugraph`)
calls `refine_sg_pure`, linked from `asm/refine_sg.S`."""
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
    subprocess.run([cc, "-c", out / f"{kind}.s", "-o", out / f"{kind}.o"], check=True)
    subprocess.run([cc, "-c", here.parent / "kraken/nextelement.S", "-o", out / "leaf.o"], check=True)
    routines = [("nextelement", out / "leaf.o")]
    if kind == "dense":
        subprocess.run([cc, "-c", here / "asm/refine_cells.S", "-o", out / "cells.o"], check=True)
        routines.append(("refine_cells", out / "cells.o"))
    else:
        subprocess.run([cc, "-c", here / "asm/refine_sg.S", "-o", out / "sg.o"], check=True)
        routines.append(("refine_sg_pure", out / "sg.o"))
    # Require an actual reference resolved by the linker across these objects.
    undefined = subprocess.check_output(["nm", "-u", out / f"{kind}.o"], text=True).split()
    for name, _ in routines:
        if name not in undefined:
            raise ValueError(f"compiled callers have no external {name} reference")
    subprocess.run([cc, "-no-pie", "-o", out / f"{kind}-hybrid", out / f"{kind}.o",
                    *[obj for _, obj in routines],
                    original / "io_stdio.o", compcert / "runtime/libcompcert.a"], check=True)


if __name__ == "__main__":
    paths = [Path(arg).resolve() for arg in sys.argv[1:5]]
    link(*paths, *sys.argv[5:])
