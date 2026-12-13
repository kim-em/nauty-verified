"""bc_asm_proxy.py (copy of .lake/t2-cl/m19/bin/gproxy25.py with --obj/--new) dense|sparse CC_S C_FILE OUT_ELF [--cflags "..."] [--obj O.o]* [--new GCCFUNC]* FUNC...\n--obj adds an object to the link; --new keeps a gcc-only global function (not in CC_S).
Link CompCert's CC_S (hybrid form) with gcc -O2 code for FUNC from C_FILE (unit naugraph or
nausparse), as sparse_proxy.py. If FUNC is refine_cells / refine_sg_pure (external in CC_S),
the asm routine object is dropped and gcc's copy is used."""
import re, subprocess, sys, os, tempfile
from pathlib import Path
R = Path(__file__).resolve().parents[3]
C18 = R / os.environ.get("GP_CHECK", ".lake/t2-check25")
kind, src, cfile, out, *rest = sys.argv[1:]
extra = []
if rest and rest[0] == "--cflags":
    extra = rest[1].split(); rest = rest[2:]
objx = []; new = []
while rest and rest[0] in ("--obj", "--new"):
    (objx if rest[0] == "--obj" else new).append(rest[1]); rest = rest[2:]
funs = rest
unit = "naugraph" if kind == "dense" else "nausparse"
routine = "refine_cells" if kind == "dense" else "refine_sg_pure"
flags = subprocess.check_output(["bash", "-c", '. "$1"; echo $NAUTY_FLAGS $NAUTY_ALLOC_FLAG', "_", R / "c/flags.sh"], text=True).split()
cc_s = Path(src).read_text()
cc_globals = set(re.findall(r"^\t\.globl\s+(\S+)$", cc_s, re.M))
w = Path(tempfile.mkdtemp(dir=R / ".lake/tmp"))
subprocess.run(["gcc", "-O2", "-fkeep-static-functions", "-fno-inline-functions-called-once", *extra, *flags,
                "-I", R / "c/nauty-2.9.3", "-S", cfile, "-o", w / "g.s"], check=True)
g = (w / "g.s").read_text()
gglobals = set(re.findall(r"^\t\.globl\s+(\S+)$", g, re.M))
objects = set(re.findall(r"^\t\.type\s+([A-Za-z_][\w.]*), @object$", g, re.M))
comm = set(re.findall(r"^\t\.(?:local|comm)\s+([A-Za-z_]\w*)", g, re.M))
statics = {x for x in objects | comm if x not in gglobals and f"{x}.{unit}" in cc_globals}
for x in statics:
    g = re.sub(rf"(?<![\w.]){re.escape(x)}(?![\w])", f"{x}.{unit}", g)
    g = re.sub(rf"^{re.escape(x)}\.{unit}:", x + ".gccdead:", g, flags=re.M)
    g = re.sub(rf"^(\t\.(?:local|comm|type|size)\s+){re.escape(x)}\.{unit}\b", rf"\g<1>{x}.gccdead", g, flags=re.M)
keep = list(new); drop_routine = False
for f in funs:
    if f == routine:
        keep.append(f); drop_routine = True
    elif f"{f}.{unit}" in cc_globals:
        cc_s = re.sub(rf"^\t\.globl(\s+){re.escape(f)}\.{unit}$", rf"\t.weak\1{f}.{unit}", cc_s, flags=re.M)
        g = re.sub(rf"(?<![\w.]){re.escape(f)}(?![\w.])", f"{f}.{unit}", g)
        g = g.replace(f"\t.globl\t{f}.{unit}\n", "")
        g = re.sub(rf"^({re.escape(f)}\.{unit}:)", rf"\t.globl\t{f}.{unit}\n\1", g, flags=re.M)
        keep.append(f"{f}.{unit}")
    elif f in cc_globals:
        cc_s = re.sub(rf"^\t\.globl(\s+){re.escape(f)}$", rf"\t.weak\1{f}", cc_s, flags=re.M)
        keep.append(f)
    else:
        sys.exit(f"no function {f}")
(w / "g2.s").write_text(g); (w / "c.s").write_text(cc_s)
subprocess.run(["cc", "-c", w / "g2.s", "-o", w / "g.o"], check=True)
subprocess.run(["objcopy", *[f"--keep-global-symbol={k}" for k in keep], w / "g.o", w / "g2.o"], check=True)
subprocess.run(["cc", "-c", w / "c.s", "-o", w / "c.o"], check=True)
d = C18 / ("external" if kind == "dense" else "sparse-external")
o = C18 / ("original" if kind == "dense" else "sparse-original")
objs = [d / "leaf.o"]
if not drop_routine:
    objs.append(d / ("cells.o" if kind == "dense" else "sg.o"))
if kind == "dense" and "refine_trivial" not in funs:
    objs.append(d / "triv.o")
subprocess.run(["cc", "-no-pie", "-o", out, w / "c.o", w / "g2.o", *objs, *objx, o / "io_stdio.o",
                R / ".lake/CompCert/runtime/libcompcert.a"], check=True)
subprocess.run(["rm", "-rf", w])
