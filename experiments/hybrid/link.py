"""Print the compiler's externalized assembly, assemble the replaced routines, and link the objects.

Both programs call the leaf `nextelement`. The dense program also calls `refine_core`,
`refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core` and `permset_core`, linked from
`asm/refine_core.S`, `asm/refine_cells.S`, `asm/refine_trivial.S`, `asm/bestcell_core.S`,
`asm/isautom_core.S` and `asm/permset_core.S`; both programs call `nv_put_core` (nv_io's
nv_put_ints), linked from `asm/nv_put_core.S` after the other routines; the dense program links
`cheapautom` from `asm/cheapautom.S` after it, and the sparse program `isautom_sg_core` from
`asm/isautom_sg_core.S` and then the same `cheapautom` object with its one symbol renamed
`cheapautom_sg` (objcopy --redefine-sym). The callers reach `cheapautom` and `cheapautom_sg` only
through nauty's dispatch tables, whose `.quad` entries are the references the check below finds
(check.sh's dispatch_entries.py then checks the linked table words); `refine_core` calls `refine_cells` and `refine_trivial`, and the three are
linked in this order, next to each other, so that check.sh decodes them as one contiguous
`rcProgram` (rc_programs.py checks the order and the gaps); the sparse program (which does not link `naugraph`)
calls `refine_sg_pure` and `bestcell_sg_core`, linked from `asm/refine_sg.S` and
`asm/bestcell_sg_core.S`.

As in scripts/build_binary.sh, every function start is aligned to 64 bytes: the printed
compiler output by scripts/align_functions.py, each routine by one `.align 64` inserted
after its `.text`. scripts/check_align_diff.py checks both rewrites: only `.align` lines
change or are inserted. The padding lies between functions and is never executed.

Since check29a the ELF is static and freestanding, as track 1's G1 (opt/track1 38e4a8fd):
it links `c/harness/start.S` and `c/harness/nv_rt.c` (checked against their G1 shas, compiled
with G1's `GCC_RT_FLAGS`) in place of glibc and `c/harness/io_stdio.c`, with G1's
`GCC_STATIC_LINK` line. It fails unless `nm -u` of the ELF is empty, the ELF has no
`INTERP`, `TLS` or `DYNAMIC` segment, and every symbol the program objects and the linked
`libcompcert.a` members leave undefined is defined by the runtime, the program objects or
`libcompcert.a`; `{kind}-static.json` records the runtime, the flags and the symbols."""
import hashlib
import json
import os
from pathlib import Path
import re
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
        routines.append(("permset_core", routine(here / "asm/permset_core.S", "ps")))
        routines.append(("nv_put_core", routine(here / "asm/nv_put_core.S", "pu")))
        routines.append(("cheapautom", routine(here / "asm/cheapautom.S", "ca")))
    else:
        routines.append(("refine_sg_pure", routine(here / "asm/refine_sg.S", "sg")))
        routines.append(("bestcell_sg_core", routine(here / "asm/bestcell_sg_core.S", "bs")))
        routines.append(("nv_put_core", routine(here / "asm/nv_put_core.S", "pu")))
        routines.append(("isautom_sg_core", routine(here / "asm/isautom_sg_core.S", "ig")))
        # The same bytes as dense cheapautom, under nausparse.c's name: only the symbol is renamed.
        ca = routine(here / "asm/cheapautom.S", "ca")
        subprocess.run(["objcopy", "--redefine-sym", "cheapautom=cheapautom_sg", ca], check=True)
        routines.append(("cheapautom_sg", ca))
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
    static_link(cc, root, out, kind, [out / f"{kind}.o", *[obj for _, obj in routines]],
                compcert / "runtime/libcompcert.a")


# Track 1 G1 (opt/track1 38e4a8fd, c/gcc_flags.sh): the runtime sources, their flags, the link line.
RUNTIME = {"start.S": "4a9d775e2976299c549eac0c64a3edc467e6e33a63efaff3abbf546480e917b2",
           "nv_rt.c": "9ba84c3bb93f96415756b9b17ba4ac1ccd107f1dedb40724ae746a0fc6a475bf"}
GCC_RT_FLAGS = ["-O2", "-ffreestanding", "-fno-builtin", "-fno-tree-loop-distribute-patterns",
                "-fno-strict-aliasing", "-fno-stack-protector"]
GCC_STATIC_LINK = ["-static", "-nostdlib", "-no-pie", "-Wl,--build-id=none", "-Wl,-z,noexecstack"]


def nm(*args):
    return subprocess.check_output(["nm", *args], text=True)


def undefined_names(obj):
    """Symbols an object (or ELF) leaves undefined: the last column of `nm -u`."""
    return {line.split()[-1] for line in nm("-u", obj).splitlines() if line.strip()}


def defined(obj):
    """Global symbols defined by an object or archive (nm types other than U, w, v)."""
    rows = [line.split() for line in nm("-g", "--defined-only", obj).splitlines()]
    return {row[2] for row in rows if len(row) == 3}


def static_link(cc, root, out, kind, program, libcompcert):
    harness = root / "c/harness"
    runtime = []
    for name, digest in RUNTIME.items():
        src = harness / name
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{src} differs from track 1 G1's")
        obj = out / ("rt_" + name.replace(".", "_") + ".o")
        subprocess.run([cc, *GCC_RT_FLAGS, "-I", harness, "-c", src, "-o", obj], check=True)
        runtime.append(obj)
    elf = out / f"{kind}-hybrid"
    linkmap = out / f"{kind}-static.map"
    subprocess.run([cc, *GCC_STATIC_LINK, "-Wl,-Map=" + str(linkmap), "-o", elf, *program, *runtime,
                    libcompcert], check=True)
    # The libcompcert.a members the linker took, from the map's "Archive member included" lines.
    members = sorted(set(re.findall(r"(?m)^\S*libcompcert\.a\(([^)]+)\)", linkmap.read_text())))
    member_objs = []
    if members:
        extract = out / f"{kind}-libcompcert"
        extract.mkdir(exist_ok=True)
        subprocess.run(["ar", "x", libcompcert.resolve(), *members], cwd=extract, check=True)
        member_objs = [extract / m for m in members]
    undefined = sorted(undefined_names(elf))
    if undefined:
        raise ValueError(f"{elf}: undefined symbols {undefined}")
    segments = subprocess.check_output(["readelf", "-lW", elf], text=True)
    bad = [seg for seg in ("INTERP", "TLS", "DYNAMIC") if re.search(rf"(?m)^\s*{seg}\s", segments)]
    if bad:
        raise ValueError(f"{elf}: segments {bad}")
    runtime_defined = set().union(*map(defined, runtime))
    linked = [*program, *member_objs]
    linked_defined = set().union(*map(defined, linked))
    if runtime_defined & linked_defined:
        raise ValueError(f"runtime and program both define {sorted(runtime_defined & linked_defined)}")
    needs = set().union(*map(undefined_names, linked)) - linked_defined
    if not needs <= runtime_defined:
        raise ValueError(f"the runtime does not define {sorted(needs - runtime_defined)}")
    receipt = {"runtime": {name: RUNTIME[name] for name in RUNTIME},
               "runtime_objects": {o.name: hashlib.sha256(o.read_bytes()).hexdigest() for o in runtime},
               "flags": GCC_RT_FLAGS, "link": GCC_STATIC_LINK, "libcompcert_members": members,
               "runtime_defined": sorted(runtime_defined), "needs": sorted(needs), "undefined": undefined,
               "elf": hashlib.sha256(elf.read_bytes()).hexdigest()}
    (out / f"{kind}-static.json").write_text(json.dumps(receipt, indent=1) + "\n")
    print(f"{elf}: static, no undefined symbols; runtime provides {' '.join(sorted(needs))}")


if __name__ == "__main__":
    paths = [Path(arg).resolve() for arg in sys.argv[1:5]]
    link(*paths, *sys.argv[5:])
