"""Print the compiler's externalized assembly, assemble the leaf, and link both objects."""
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
    # Require an actual reference resolved by the linker across these objects.
    if "nextelement" not in subprocess.check_output(["nm", "-u", out / f"{kind}.o"], text=True).split():
        raise ValueError("compiled callers have no external nextelement reference")
    subprocess.run([cc, "-no-pie", "-o", out / f"{kind}-hybrid", out / f"{kind}.o", out / "leaf.o",
                    original / "io_stdio.o", compcert / "runtime/libcompcert.a"], check=True)


if __name__ == "__main__":
    paths = [Path(arg).resolve() for arg in sys.argv[1:5]]
    link(*paths, *sys.argv[5:])
