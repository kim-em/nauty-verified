"""Exploration only (never a frame): proxy.sh for the sparse build. Links CompCert's sparse.s
with gcc -O2 code for the named nausparse.c functions, as a stand-in for hand-written
routines. CompCert gives each static `x` of nausparse.c the global symbol `x.nausparse`; the
gcc code is rewritten to use CompCert's static data (its own copies are renamed away), and
CompCert's copy of each named function is made weak.

With --own, the gcc code calls CompCert's copies of the other static functions (and gcc
inlines no static function into the named ones), so only the named bodies are measured.

usage: sparse_proxy.py [--own] SPARSE_S NAUSPARSE_C OUT_ELF FUNCTION..."""
import re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def main():
    args = sys.argv[1:]
    own = args[0] == "--own"
    if own:
        args = args[1:]
    src, ns, out, *funs = args
    flags = subprocess.check_output(["bash", "-c", '. "$1"; echo $NAUTY_FLAGS $NAUTY_ALLOC_FLAG', "_",
                                     ROOT / "c/flags.sh"], text=True).split()
    cc_s = Path(src).read_text()
    cc_globals = set(re.findall(r"^\t\.globl\s+(\S+)$", cc_s, re.M))
    with tempfile.TemporaryDirectory() as w:
        w = Path(w)
        noinline = ["-fno-inline-functions", "-fno-inline-small-functions", "-fno-ipa-sra",
                    "-fno-ipa-cp", "-fno-ipa-icf"] if own else []
        subprocess.run(["gcc", "-O2", "-fkeep-static-functions", "-fno-inline-functions-called-once",
                        *noinline, *flags, "-I", ROOT / "c/nauty-2.9.3", "-S", ns, "-o", w / "g.s"], check=True)
        g = (w / "g.s").read_text()
        gglobals = set(re.findall(r"^\t\.globl\s+(\S+)$", g, re.M))
        objects = set(re.findall(r"^\t\.type\s+([A-Za-z_][\w.]*), @object$", g, re.M))
        comm = set(re.findall(r"^\t\.(?:local|comm)\s+([A-Za-z_]\w*)", g, re.M))
        statics = {x for x in objects | comm if x not in gglobals and x + ".nausparse" in cc_globals}
        for x in statics:
            g = re.sub(rf"(?<![\w.]){re.escape(x)}(?![\w])", x + ".nausparse", g)
            g = re.sub(rf"^{re.escape(x)}\.nausparse:", x + ".gccdead:", g, flags=re.M)
            g = re.sub(rf"^(\t\.(?:local|comm|type|size)\s+){re.escape(x)}\.nausparse\b", rf"\g<1>{x}.gccdead", g, flags=re.M)
        if own:
            fns = set(re.findall(r"^\t\.type\s+([A-Za-z_]\w*), @function$", g, re.M))
            for x in fns - gglobals - set(funs):
                if x + ".nausparse" in cc_globals:
                    g = re.sub(rf"^(\t(?:call|jmp)\s+){re.escape(x)}$", rf"\g<1>{x}.nausparse", g, flags=re.M)
        keep = []
        for f in funs:
            if f + ".nausparse" in cc_globals:
                cc_s = cc_s.replace(f"\t.globl {f}.nausparse\n", f"\t.weak {f}.nausparse\n")
                cc_s = cc_s.replace(f"\t.globl\t{f}.nausparse\n", f"\t.weak\t{f}.nausparse\n")
                g = re.sub(rf"(?<![\w.]){re.escape(f)}(?![\w.])", f + ".nausparse", g)
                g = g.replace(f"\t.globl\t{f}.nausparse\n", "")
                g = re.sub(rf"^({re.escape(f)}\.nausparse:)", rf"\t.globl\t{f}.nausparse\n\1", g, flags=re.M)
                keep.append(f + ".nausparse")
            elif f in cc_globals:
                cc_s = re.sub(rf"^\t\.globl(\s+){re.escape(f)}$", rf"\t.weak\1{f}", cc_s, flags=re.M)
                keep.append(f)
            else:
                sys.exit(f"no function {f}")
        (w / "g2.s").write_text(g)
        (w / "c.s").write_text(cc_s)
        subprocess.run(["cc", "-c", w / "g2.s", "-o", w / "g.o"], check=True)
        subprocess.run(["objcopy", *[f"--keep-global-symbol={k}" for k in keep], w / "g.o", w / "g2.o"], check=True)
        subprocess.run(["cc", "-c", w / "c.s", "-o", w / "c.o"], check=True)
        subprocess.run(["cc", "-O2", "-w", "-I", ROOT / "c/harness", "-c", ROOT / "c/harness/io_stdio.c", "-o", w / "io.o"], check=True)
        subprocess.run(["cc", "-no-pie", "-o", out, w / "c.o", w / "g2.o", w / "io.o", "/tmp/CompCert/runtime/libcompcert.a"], check=True)


if __name__ == "__main__":
    main()
