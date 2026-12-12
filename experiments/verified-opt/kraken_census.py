"""Instruction census of the track-4 ELFs against Kraken's x86-64 front end.

For every instruction in .text (llvm-objdump, AT&T syntax) the census asks
the pinned Kraken checkout's own parser and elaborator (`⸨prog| ... ⸩`,
Kraken.X64.Parser) to turn it into a Kraken `Instr`. Every `Instr` that
elaborates has an interpretation in Kraken.X64.Semantics (there is no
catch-all "unsupported" constructor), so an instruction is covered exactly
when it elaborates. The only normalisation applied before asking Kraken is
the one experiments/kraken/extract.py already uses: direct branch and call
targets become labels, multi-byte NOPs become `nop N`, comments are dropped;
the AT&T `*` of indirect branches is dropped because Kraken's branch
operands have no `*` form (it models `jmp %rax` / `jmp mem` directly), and
this is reported separately.

Usage: kraken_census.py KRAKEN_CHECKOUT ELF... --out DIR
Writes DIR/census.json and DIR/census.md.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess

BRANCH = re.compile(r"^(j[a-z]+|call[q]?)$")


def disassemble(elf):
    text = subprocess.check_output(["llvm-objdump", "-d", "--no-show-raw-insn", "-j", ".text", str(elf)],
                                   text=True)
    raw = subprocess.check_output(["llvm-objdump", "-d", "-j", ".text", str(elf)], text=True)
    sizes = {}
    for line in raw.splitlines():
        m = re.fullmatch(r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} )+)\s*(.*)", line)
        if m:
            sizes[int(m[1], 16)] = len(m[2].split())
    out, func = [], None
    for line in text.splitlines():
        h = re.fullmatch(r"([0-9a-f]+) <(.+)>:", line)
        if h:
            func = h[2]
            continue
        m = re.fullmatch(r"\s*([0-9a-f]+):\s+(.*)", line)
        if m and m[2].strip():
            addr = int(m[1], 16)
            out.append((addr, func, m[2].split("#")[0].strip(), sizes.get(addr)))
    return out


def normalise(ins, size):
    ins = re.sub(r"\s+", " ", ins)
    op, _, rest = ins.partition(" ")
    rest = rest.strip()
    notes = []
    if op.startswith("nop") or op in ("data16", "cs") and "nop" in rest:
        return f"nop {size}", op, notes
    if BRANCH.match(op) and rest and not rest.startswith("*"):
        if re.match(r"0x[0-9a-f]+ <", rest):
            return f"{op} Ltarget", op, notes
    if rest.startswith("*"):
        rest = rest[1:]
        notes.append("indirect-star-dropped")
    return (f"{op} {rest}" if rest else op), op, notes


def shape(ins):
    """Mnemonic plus operand kinds, for grouping."""
    op, _, rest = ins.partition(" ")
    kinds = []
    for a in re.split(r",\s*(?![^()]*\))", rest) if rest else []:
        a = a.strip()
        if a.startswith("$"):
            kinds.append("imm")
        elif a.startswith("%xmm") or a.startswith("%ymm"):
            kinds.append(a[1:4])
        elif a.startswith("%"):
            kinds.append("reg")
        elif a:
            kinds.append("mem" if "(" in a or a.startswith("0x") else a)
    return op + (" " + ",".join(kinds) if kinds else "")


def check_with_kraken(kraken, forms, work):
    work.mkdir(parents=True, exist_ok=True)
    src = ["import Kraken.X64.Parser", "open Kraken.X64.Parser", ""]
    lines = {}
    for i, f in enumerate(forms):
        lines[len(src) + 1] = i
        body = f"Ltarget:\n  {f}" if "Ltarget" in f else f"  {f}"
        src.append(f"def c{i} : Program := ⸨prog|")
        src.extend(body.splitlines())
        src.append("⸩")
        src.append("")
    path = (work / "Census.lean").resolve()
    path.write_text("\n".join(src) + "\n")
    r = subprocess.run(["lake", "env", "lean", "-DmaxErrors=1000000", str(path)], cwd=kraken, capture_output=True, text=True)
    if "error" not in r.stdout + r.stderr:
        raise RuntimeError("Lean reported no error at all, not even for the negative control")
    starts = sorted(lines)
    failed = {}
    for m in re.finditer(r"Census\.lean:(\d+):\d+: error: (.*)", r.stdout + r.stderr):
        ln = int(m[1])
        start = max((s for s in starts if s <= ln), default=None)
        if start is None:
            continue
        failed.setdefault(lines[start], m[2].strip())
    return failed


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("kraken", type=Path)
    ap.add_argument("elfs", type=Path, nargs="+")
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    rev = subprocess.check_output(["git", "-C", str(args.kraken), "rev-parse", "HEAD"], text=True).strip()
    per_elf = {}
    allforms = {}
    for elf in args.elfs:
        rows = []
        for addr, func, ins, size in disassemble(elf):
            form, op, notes = normalise(ins, size)
            allforms.setdefault(form, len(allforms))
            rows.append(dict(addr=addr, func=func, ins=ins, form=form, notes=notes))
        per_elf[elf] = rows
    forms = sorted(allforms, key=allforms.get)
    control = ["bogusinstr %rax", "movq %rax, %rbx"]  # must fail / must pass
    failed = check_with_kraken(args.kraken.resolve(), forms + control, args.out / "lean")
    if len(forms) not in failed or len(forms) + 1 in failed:
        raise RuntimeError("negative/positive control did not behave as expected")
    failed.pop(len(forms))
    bad = {forms[i]: msg for i, msg in failed.items()}
    report = dict(kraken_revision=rev, elfs={})
    md = [f"# Kraken census of the track-4 ELFs (Kraken {rev})", ""]
    for elf, rows in per_elf.items():
        name = elf.name
        groups = defaultdict(lambda: dict(count=0, funcs=Counter(), examples=set(), error=None))
        stars = Counter()
        for r in rows:
            if "indirect-star-dropped" in r["notes"]:
                stars[r["func"]] += 1
            if r["form"] in bad:
                g = groups[shape(r["form"])]
                g["count"] += 1
                g["funcs"][r["func"]] += 1
                if len(g["examples"]) < 3:
                    g["examples"].add(r["ins"])
                g["error"] = g["error"] or bad[r["form"]]
        total = len(rows)
        nbad = sum(g["count"] for g in groups.values())
        report["elfs"][name] = dict(
            sha256=hashlib.sha256(elf.read_bytes()).hexdigest(), instructions=total,
            distinct_forms=len({r["form"] for r in rows}), not_covered=nbad,
            indirect_branches_star_dropped=dict(stars),
            gaps={k: dict(count=g["count"], functions=dict(g["funcs"]), examples=sorted(g["examples"]),
                          kraken_error=g["error"]) for k, g in sorted(groups.items(), key=lambda kv: -kv[1]["count"])})
        md += [f"## {name}", "", f"sha256 `{report['elfs'][name]['sha256']}`; {total} instructions, "
               f"{nbad} not accepted by Kraken ({len(groups)} mnemonic/operand shapes).", "",
               "| mnemonic, operands | count | functions (count) | example |", "|---|---:|---|---|"]
        for k, g in sorted(groups.items(), key=lambda kv: -kv[1]["count"]):
            funcs = ", ".join(f"{f} ({c})" for f, c in g["funcs"].most_common())
            md.append(f"| `{k}` | {g['count']} | {funcs} | `{sorted(g['examples'])[0]}` |")
        if stars:
            md += ["", "Indirect branches (accepted once the AT&T `*` is dropped): " +
                   ", ".join(f"{f} ({c})" for f, c in stars.most_common()), ""]
        md.append("")
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "census.json").write_text(json.dumps(report, indent=1) + "\n")
    (args.out / "census.md").write_text("\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()
