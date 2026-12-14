#!/usr/bin/env python3
"""Build track 1's gcc-runtime ELFs from the exact text CompCert4Lean's frontend parsed.

  scripts/build_gcc.py OUT [--compcert DIR] [--headers DIR] [--layout FILE] [--gcc GCC]
                           [--flags "..."] [--check]

The source-level theorems (NautyVerified/Statement/Source.lean) are about the Clight of
the linked Csyntax programs `Source.dense.program` and `Source.sparse.program`. These
are read from c/csyntax/<unit>.json. This script ties the gcc build to those files.

1. For each of the ten units, run the CompCert frontend (the CompCert4Lean bridge) on
   the unit's C source, with the preprocessor flags of the pinned build. Keep the
   preprocessed text it parsed (`pre/<unit>.i`). Fail unless the Csyntax it produces is
   byte-identical to the committed c/csyntax/<unit>.json.
2. Delete from each `.i` exactly the four lines `typedef float _Float32;`,
   `typedef double _Float64;`, `typedef double _Float32x;` and
   `typedef long double _Float64x;`. CompCert preprocesses with __GNUC__ undefined, so
   glibc declares these types, but gcc has them as keywords. Fail unless the deleted lines
   are exactly these four, once each (nv_io.c includes no system header and has none),
   and nothing else changed (`gcc/<unit>.i`).
3. Check every composite's size, alignment and field offsets, as CompCert's semantics
   computes them (scripts/layout_dump.lean, from the units' composite environments),
   against gcc with _Static_assert on the same text.
4. Run scripts/lint_order.py on both linked programs.
5. Compile each `gcc/<unit>.i` with the flags of c/gcc_flags.sh and the shim
   c/harness/io_stdio.c with GCC_SHIM_FLAGS. Link the units in `c_link`'s order
   (Source/Dense.lean, Source/Sparse.lean) with -no-pie, against glibc (OUT/dense,
   OUT/sparse).
5b. The static variant (milestone G1): link the same objects a second time with
   GCC_STATIC_LINK (-static -nostdlib -no-pie) and the freestanding runtime
   c/harness/start.S and c/harness/nv_rt.c (compiled with GCC_RT_FLAGS) in place of
   glibc and io_stdio.c (OUT/static/dense, OUT/static/sparse). Fail unless each static
   ELF has no undefined symbol, no PT_INTERP and no PT_TLS, and unless every symbol the
   program objects leave undefined is defined by the runtime or another program object.
6. Write OUT/receipt.json: the gcc version, flags, and the sha256 of every source,
   preprocessed text, Csyntax file, object and ELF.

With --check, compare each of the four ELFs with the opt-bench corpus's expected outputs (149
instances per variant: exit 0, empty stderr, identical stdout), and with the
tests/fixtures recordings.
"""
import argparse
import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".lake/packages/compcert4lean/scripts"))

HARNESS = ["dense_main", "sparse_main", "zalloc", "nv_io"]
DENSE = ["dense_main", "nauty", "nautil", "naugraph", "schreier", "naurng", "zalloc", "nv_io"]
SPARSE = ["sparse_main", "nauty", "nautil", "nausparse", "schreier", "naurng", "zalloc", "nv_io"]
UNITS = list(dict.fromkeys(DENSE + SPARSE))
FILE_H_SHA = "5e9432ad4ca91afc6849cc610093b81721f425e24f38bb60e756ffa37a09a075"
FLOATN = ["typedef float _Float32;", "typedef double _Float64;", "typedef double _Float32x;",
          "typedef long double _Float64x;"]
CONFIGURATION = dict(pic=False, pie=False, common=False, optimization="O0")
BENCH = ROOT.parent / "opt-bench/.lake/verified-opt"


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def die(msg):
    sys.exit(f"build_gcc: {msg}")


def shell_vars(script, names):
    out = subprocess.check_output(["bash", "-c", '. "$1"; shift; for v; do printf "%s\\n" "${!v}"; done',
                                   "_", script, *names], text=True).split("\n")
    return dict(zip(names, out))


OVERRIDE = {}


def source_of(u):
    if u in OVERRIDE:
        return OVERRIDE[u]
    if u in HARNESS:
        return Path("c/harness") / f"{u}.c"
    if (ROOT / "c/opt" / f"{u}.c").exists():
        return Path("c/opt") / f"{u}.c"
    return Path("c/nauty-2.9.3") / f"{u}.c"


def preprocess(out, compcert, headers):
    from prototype import Bridge
    nf = shell_vars(ROOT / "c/flags.sh", ["NAUTY_FLAGS", "NAUTY_ALLOC_FLAG"])
    tags = (nf["NAUTY_FLAGS"] + " " + nf["NAUTY_ALLOC_FLAG"]).split()
    pre = out / "pre"
    pre.mkdir(parents=True)
    rec = {}
    for u in UNITS:
        src = source_of(u)
        # As experiments/optimization/c_guard.py: nauty's units and the mains get the pinned
        # macros (and CompCert's portable popcount); zalloc and nv_io none.
        macros = [] if u in ("zalloc", "nv_io") else [*tags, "-U__POPCNT__"]
        bridge = Bridge(compcert, pre, time.monotonic() + 300)
        try:
            bridge.request(dict(root=str(compcert), source=str(src),
                                preprocessor=[*macros, "-Ic/nauty-2.9.3", "-Ic/harness", f"-I{headers}"],
                                language=[], standard="c99", configuration=CONFIGURATION,
                                preprocessed=str(pre / f"{u}.i"), csyntax=str(pre / f"{u}.raw.json")))
        finally:
            bridge.close()
        d = json.loads((pre / f"{u}.raw.json").read_text())
        text = json.dumps(d, separators=(",", ":"), sort_keys=True) + "\n"
        pinned = ROOT / "c/csyntax" / f"{u}.json"
        if u in OVERRIDE:
            print(f"frontend {u}: {src} (explore: not compared with the pinned Csyntax)")
        elif text != pinned.read_text():
            die(f"{u}: the frontend's Csyntax of {src} differs from {pinned.relative_to(ROOT)}")
        rec[u] = dict(source=str(src), source_sha256=sha(ROOT / src if not Path(src).is_absolute() else src), preprocessed_sha256=sha(pre / f"{u}.i"),
                      csyntax=f"c/csyntax/{u}.json", csyntax_sha256=sha(pinned))
        print(f"frontend {u}: {src} -> c/csyntax/{u}.json (identical)")
    return rec


def filter_floatn(out, rec):
    g = out / "gcc"
    g.mkdir()
    for u in UNITS:
        lines = (out / "pre" / f"{u}.i").read_text().split("\n")
        kept = [l for l in lines if l not in FLOATN]
        (g / f"{u}.i").write_text("\n".join(kept))
        # The check: the filtered text is the original with exactly the four lines deleted.
        new = (g / f"{u}.i").read_text().split("\n")
        removed = collections.Counter(lines) - collections.Counter(new)
        # nv_io.c includes no system header, so its text has none of them.
        if removed != collections.Counter(FLOATN) and not (u == "nv_io" and not removed):
            die(f"{u}: the filter removed {dict(removed)}, not exactly the four _Float typedefs")
        it = iter(lines)
        for l in new:  # new is a subsequence of lines, skipping only FLOATN lines
            for m in it:
                if m == l:
                    break
                if m not in FLOATN:
                    die(f"{u}: filtered text is not the original minus the _Float typedefs")
            else:
                die(f"{u}: filtered text is not a subsequence of the original")
        rec[u]["gcc_input_sha256"] = sha(g / f"{u}.i")
    print("filter: exactly the four _Float typedef lines removed from each unit (none in nv_io)")


# --- layout ---------------------------------------------------------------------------

def anonymous_composites(text):
    """Map tuple(member names) -> [(typedef name or None, body)] for every `struct|union { ... }`
    without a tag: `typedef struct { ... } NAME;`, or a declaration such as a local
    `struct { ... } stack[40];`."""
    out = collections.defaultdict(list)
    for m in re.finditer(r"(typedef\s+)?\b(struct|union)\s*\{", text):
        i = m.end()
        depth = 1
        j = i
        while depth:
            c = text[j]
            depth += (c == "{") - (c == "}")
            j += 1
        body = text[i:j - 1]
        td = None
        if m.group(1):
            rest = re.match(r"\s*(\w+)\s*;", text[j:])
            if not rest:
                continue
            td = rest.group(1)
        clean = re.sub(r"^#.*$", "", body, flags=re.M)
        names = []
        for decl in clean.split(";"):
            fp = re.search(r"\(\s*\*\s*([A-Za-z_]\w*)\s*\)", decl)
            if fp:  # a function pointer member: (*name)(params)
                names.append(fp.group(1))
                continue
            decl = re.sub(r"\[[^\]]*\]", "", decl)
            decl = re.sub(r":\s*\d+", "", decl)
            for d in decl.split(","):
                ids = re.findall(r"[A-Za-z_]\w*", d)
                if ids:
                    names.append(ids[-1])
        out[tuple(names)].append((td, clean, m.group(2)))
    return out


def check_layout(out, layout_file, gcc):
    names = {u: dict((a, b) for a, b in json.loads((ROOT / "c/csyntax" / f"{u}.json").read_text())["names"])
             for u in UNITS}
    comps = collections.defaultdict(dict)   # unit -> cid -> {size, align, fields}
    for line in Path(layout_file).read_text().splitlines():
        p = line.split()
        if not p or p[0] not in ("C", "F"):
            if p and p[0] in ("MISSING", "ERROR"):
                die(f"layout dump: {line}")
            continue
        u, cid = p[1], p[2]
        if p[0] == "C":
            comps[u][cid] = dict(size=int(p[3]), align=int(p[4]), fields=[])
        else:
            comps[u][cid]["fields"].append((p[3], int(p[4]), p[5:]))
    raw = {u: json.loads((ROOT / "c/csyntax" / f"{u}.json").read_text()) for u in UNITS}
    total = 0
    skipped_bits = 0
    for u in UNITS:
        kinds = {c[1]: c[2][0] for c in raw[u]["composites"]}
        text = (out / "gcc" / f"{u}.i").read_text()
        anon = anonymous_composites(text)
        asserts = []
        for cid, co in comps[u].items():
            tag = names[u][cid]
            kind = "struct" if kinds[cid] == "Struct" else "union"
            fnames = [names[u][f] for f, _, _ in co["fields"]]
            if re.fullmatch(r"_\d+", tag):  # anonymous: find it by its member names
                cands = anon.get(tuple(fnames), [])
                tds = sorted({td for td, _, _ in cands if td})
                bodies = {(body, k) for _, body, k in cands}
                if len(tds) == 1:
                    ty = tds[0]
                elif not tds and len(bodies) == 1:
                    # no typedef (a local declaration): the same body, declared at file scope
                    body, k = next(iter(bodies))
                    ty = f"{k} __nv_layout_{tag}"
                    asserts.append(f"{ty} {{{body}}};")
                else:
                    die(f"{u}: anonymous {kind} {tag} {fnames}: candidates {cands}")
            else:
                ty = f"{kind} {tag}"
            asserts.append(f'_Static_assert(sizeof({ty}) == {co["size"]}, "sizeof {ty}");')
            asserts.append(f'_Static_assert(_Alignof({ty}) == {co["align"]}, "alignof {ty}");')
            for (f, ofs, kindf), fn in zip(co["fields"], fnames):
                if kindf[0] == "full":
                    asserts.append(f'_Static_assert(__builtin_offsetof({ty}, {fn}) == {ofs}, "offsetof {ty}.{fn}");')
                else:
                    skipped_bits += 1
        for t, n in [("char", 1), ("short", 2), ("int", 4), ("long", 8), ("long long", 8), ("void *", 8),
                     ("float", 4), ("double", 8), ("_Bool", 1)]:
            asserts.append(f'_Static_assert(sizeof({t}) == {n} && _Alignof({t}) == {n}, "{t}");')
        chk = out / "layout" / f"{u}.i"
        chk.parent.mkdir(exist_ok=True)
        chk.write_text(text + "\n" + "\n".join(asserts) + "\n")
        r = subprocess.run([gcc, "-fsyntax-only", "-w", str(chk)], capture_output=True, text=True)
        if r.returncode:
            die(f"layout {u}:\n{r.stderr[-3000:]}")
        total += len(asserts)
    print(f"layout: {total} _Static_asserts hold under gcc ({skipped_bits} bitfield members not checked)")
    return dict(asserts=total, bitfields_unchecked=skipped_bits)


def lint():
    res = {}
    for v, units in (("dense", DENSE), ("sparse", SPARSE)):
        r = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/lint_order.py"),
                            *[str(ROOT / "c/csyntax" / f"{u}.json") for u in units]],
                           capture_output=True, text=True)
        print(r.stdout, end="")
        if r.returncode:
            die(f"lint_order {v} failed")
        res[v] = r.stdout.strip().splitlines()[-1]
    return res


def compile_link(out, gcc, flags, shim_flags, rec):
    o = out / "obj"
    o.mkdir()
    for u in UNITS:
        subprocess.run([gcc, *flags, "-c", str(out / "gcc" / f"{u}.i"), "-o", str(o / f"{u}.o")], check=True)
        rec[u]["object_sha256"] = sha(o / f"{u}.o")
    subprocess.run([gcc, *shim_flags, "-Ic/harness", "-c", "c/harness/io_stdio.c", "-o", str(o / "io_stdio.o")],
                   check=True)
    elfs = {}
    for v, units in (("dense", DENSE), ("sparse", SPARSE)):
        subprocess.run([gcc, "-no-pie", "-o", str(out / v), *[str(o / f"{u}.o") for u in units],
                        str(o / "io_stdio.o")], check=True)
        elfs[v] = sha(out / v)
        print(f"elf {v}: {out / v} {elfs[v]}")
    return elfs, sha(o / "io_stdio.o")


RUNTIME = ["c/harness/start.S", "c/harness/nv_rt.c"]


def nm(*args):
    out = subprocess.check_output(["nm", *args], text=True)
    return sorted({l.split()[-1] for l in out.splitlines() if l.strip() and not l.endswith(":")})


def link_static(out, gcc, rt_flags, link_flags):
    o = out / "obj"
    s = out / "static"
    s.mkdir()
    subprocess.run([gcc, "-c", RUNTIME[0], "-o", str(o / "start.o")], check=True)
    subprocess.run([gcc, *rt_flags, "-Ic/harness", "-c", RUNTIME[1], "-o", str(o / "nv_rt.o")], check=True)
    rt_objs = [o / "start.o", o / "nv_rt.o"]
    rt_defined = nm("--defined-only", "-g", *map(str, rt_objs))
    rt_undefined = nm("-u", *map(str, rt_objs))
    res = dict(runtime={f: dict(source_sha256=sha(ROOT / f), object_sha256=sha(o / (Path(f).stem + ".o")))
                        for f in RUNTIME},
               rt_flags=rt_flags, link=link_flags, runtime_defined=rt_defined,
               runtime_undefined=rt_undefined, elf_sha256={}, undefined={}, needs={})
    for v, units in (("dense", DENSE), ("sparse", SPARSE)):
        objs = [str(o / f"{u}.o") for u in units]
        subprocess.run([gcc, *link_flags, "-o", str(s / v), *map(str, rt_objs), *objs], check=True)
        undef = nm("-u", str(s / v))
        if undef:
            die(f"static {v}: undefined symbols {undef}")
        phdrs = subprocess.check_output(["readelf", "-lW", str(s / v)], text=True)
        if re.search(r"^\s*(INTERP|TLS|DYNAMIC)\b", phdrs, re.M):
            die(f"static {v}: has an INTERP, TLS or DYNAMIC segment")
        # What the program objects take from outside themselves, and so from the runtime.
        needs = sorted(set(nm("-u", *objs)) - set(nm("--defined-only", "-g", *objs)))
        missing = sorted(set(needs) - set(rt_defined))
        if missing:
            die(f"static {v}: {missing} not defined by the runtime")
        res["undefined"][v] = undef
        res["needs"][v] = needs
        res["elf_sha256"][v] = sha(s / v)
        print(f"elf static {v}: {s / v} {res['elf_sha256'][v]} (nm -u empty; no INTERP/TLS/DYNAMIC)")
        print(f"  from the runtime: {' '.join(needs)}")
    print(f"runtime defines: {' '.join(rt_defined)}")
    return res


def run_check(out, label=""):
    res = {}
    for v in ("dense", "sparse"):
        n = bad = 0
        for f in sorted((BENCH / "inputs").glob(f"*.{v}.in")):
            exp = BENCH / "expected" / (f.name[:-3] + ".out")
            with open(f, "rb") as i:
                r = subprocess.run([str(out / v)], stdin=i, capture_output=True)
            n += 1
            if r.returncode or r.stderr or r.stdout != exp.read_bytes():
                bad += 1
                print(f"BAD {label}{v} {f.name} rc={r.returncode}")
        print(f"corpus {label}{v}: {n} inputs, {bad} bad")
        m = mbad = 0
        for g in sorted((ROOT / "tests/fixtures").glob("*.json")):
            rec = g.with_suffix(".out") if v == "dense" else g.with_name(g.stem + ".sparse.out")
            inp = subprocess.check_output([sys.executable, str(ROOT / "scripts/graph_input.py"), f"--{v}", str(g)])
            r = subprocess.run([str(out / v)], input=inp, capture_output=True)
            m += 1
            if r.returncode or r.stderr or r.stdout != rec.read_bytes():
                mbad += 1
                print(f"FAIL {label}{v} fixture {g.stem} rc={r.returncode}")
        print(f"fixtures {label}{v}: {m} graphs, {mbad} differ")
        res[v] = dict(corpus=n, corpus_bad=bad, fixtures=m, fixtures_bad=mbad)
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--compcert", type=Path, default=ROOT / ".lake/CompCert")
    ap.add_argument("--headers", type=Path, default=Path(".lake/guard-headers"))
    ap.add_argument("--layout", type=Path, help="output of `lake env lean --run scripts/layout_dump.lean`")
    ap.add_argument("--gcc", default=None)
    ap.add_argument("--flags", default=None, help="override GCC_FLAGS (for measurements only)")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--source", action="append", default=[], metavar="UNIT=PATH",
                    help="exploration only: compile PATH for UNIT (its Csyntax is not checked; "
                         "the layout and lint use the pinned JSON)")
    a = ap.parse_args()
    for o in a.source:
        u, path = o.split("=", 1)
        if u not in UNITS:
            die(f"unknown unit {u}")
        OVERRIDE[u] = Path(path).resolve()
    os.chdir(ROOT)
    out = a.out.resolve()
    if out.exists():
        die(f"{out} exists")
    out.mkdir(parents=True)
    if sha(ROOT / a.headers / "bits/types/struct_FILE.h") != FILE_H_SHA:
        die("the pinned struct_FILE.h is missing or differs (see experiments/optimization/GUARDS.md)")
    gf = shell_vars(ROOT / "c/gcc_flags.sh", ["GCC", "GCC_FLAGS", "GCC_SHIM_FLAGS", "GCC_RT_FLAGS",
                                               "GCC_STATIC_LINK"])
    gcc = a.gcc or gf["GCC"]
    flags = (a.flags if a.flags is not None else gf["GCC_FLAGS"]).split()
    shim_flags = gf["GCC_SHIM_FLAGS"].split()
    rec = preprocess(out, a.compcert.resolve(), a.headers)
    filter_floatn(out, rec)
    layout_file = a.layout
    if layout_file is None:
        layout_file = out / "layout.txt"
        with open(layout_file, "w") as f:
            subprocess.run(["lake", "env", "lean", "--run", "scripts/layout_dump.lean"], stdout=f, check=True)
    layout = check_layout(out, layout_file, gcc)
    lints = lint()
    elfs, shim_sha = compile_link(out, gcc, flags, shim_flags, rec)
    static = link_static(out, gcc, gf["GCC_RT_FLAGS"].split(), gf["GCC_STATIC_LINK"].split())
    receipt = dict(
        gcc=subprocess.check_output([gcc, "--version"], text=True).splitlines()[0],
        gcc_flags=flags, shim_flags=shim_flags, link=["-no-pie"],
        dense_units=DENSE, sparse_units=SPARSE, units=rec,
        shim=dict(source="c/harness/io_stdio.c", source_sha256=sha(ROOT / "c/harness/io_stdio.c"),
                  object_sha256=shim_sha),
        struct_FILE_h_sha256=FILE_H_SHA, layout=layout, lint_order=lints, elf_sha256=elfs,
        static=static,
        commit=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        tree_clean=subprocess.run(["git", "diff", "--quiet", "HEAD"]).returncode == 0,
        explore={u: str(p) for u, p in OVERRIDE.items()})
    if a.check:
        receipt["check"] = run_check(out)
        receipt["static"]["check"] = run_check(out / "static", "static ")
        if any(r["corpus_bad"] or r["fixtures_bad"]
               for c in (receipt["check"], receipt["static"]["check"]) for r in c.values()):
            (out / "receipt.json").write_text(json.dumps(receipt, indent=1) + "\n")
            die("output check failed")
    (out / "receipt.json").write_text(json.dumps(receipt, indent=1) + "\n")
    print(f"receipt: {out / 'receipt.json'}")


if __name__ == "__main__":
    main()
