"""Replay the 16-vertex empty graph's group-size code and emit its binary64 observations.

Usage: pc_scalar.py PC_MAP.json ELF OUT.lean
Requires GDB with x86-64 register support and PcScalar.lean for the Lean output.
The generated theorem checks results on this input, including the inexact division.
"""
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def freg(op):
    name, = op
    if not re.fullmatch(r"XMM([0-9]|1[0-5])", name):
        raise ValueError(op)
    return f"${name.lower()}.v2_int64[0]"


def mem(op):
    tag, base, index, disp = op
    if tag != "Addrmode" or index is not None or disp != ["inl", "0"]:
        raise ValueError(f"unexpected stats field address {op}")
    reg, = base
    if not re.fullmatch(r"R(8|10|11|12|15)", reg):
        raise ValueError(base)
    return f"*(unsigned long long *)${reg.lower()}"


def effects(op):
    kind, *args = op
    if kind == "Pmovsd_fi":
        return "move", str(int(args[1])), "0", freg(args[0])
    if kind == "Pmovsd_fm":
        return "move", mem(args[1]), "0", freg(args[0])
    if kind == "Pmovsd_mf":
        return "move", freg(args[1]), "0", mem(args[0])
    if kind == "Pcvtsi2sd_fr":
        if args[1] != ["R14"]:
            raise ValueError(args[1])
        return "signedInt", "$r14d", "0", freg(args[0])
    if kind == "Pcomisd_ff":
        return "compare", freg(args[0]), freg(args[1]), "($eflags & 69)"
    key = {"Pmuld_ff": "multiply", "Pdivd_ff": "divide"}[kind]
    return key, freg(args[0]), freg(args[1]), freg(args[0])


def observe(document, elf, work):
    data = (b"16\n" + b"0\n" * 17)
    inp, out = work / "graph.in", work / "graph.out"
    inp.write_bytes(data)
    expected = subprocess.check_output([elf], input=data)
    stops = defaultdict(list)
    kinds = {}
    for f in document["functions"]:
        for i, s in enumerate(f["slices"]):
            if not ((f["symbol"] == "nauty" and i in (797, 798)) or
                    (f["symbol"] == "firstpathnode0.nauty" and 387 <= i <= 400
                     and s["op"][0] != "Pmovq_rm" and s["op"][0] != "Pjcc")):
                continue
            ins, = s["instructions"]
            if ins["pc"] != s["start"] or ins["pc"] + len(bytes.fromhex(ins["bytes"])) != s["end"]:
                raise ValueError("unexpected instruction extent")
            kind, a, b, result = effects(s["op"])
            kinds[i] = kind
            stops[s["start"]].append(f'printf "START {i} %llx %llx %x\\n", {a}, {b}, $mxcsr')
            stops[s["end"]].append(f'printf "STOP {i} %llx %x\\n", {result}, $mxcsr')
    if len(kinds) != 12:
        raise ValueError("scalar operation coverage changed")
    commands = ["set pagination off", "set confirm off", "set disable-randomization off"]
    for pc, actions in sorted(stops.items()):
        # A single hardware PC can finish one abstract op and start the next.
        commands.extend([f"break *{pc:#x}", "commands", "silent", *actions, "continue", "end"])
    commands.append(f"run < {inp} > {out}")
    script = work / "trace.gdb"
    script.write_text("\n".join(commands) + "\n")
    gdb = shutil.which("gdb") or shutil.which("gdb.minimal")
    log = subprocess.check_output([gdb, "-nx", "-batch", "-q", "-x", script, elf], text=True)
    if "exited normally]" not in log or out.read_bytes() != expected:
        raise ValueError("observed execution did not reproduce standalone output")
    rows = []
    pending = None
    for line in log.splitlines():
        if line.startswith("START "):
            tag, offset, a, b, mxcsr = line.split()
            if pending or int(mxcsr, 16) & ~63 != 0x1f80:
                raise ValueError(f"unexpected start or SSE rounding/control mode: {line}")
            pending = (int(offset), int(a, 16), int(b, 16))
        elif line.startswith("STOP "):
            tag, offset, result, mxcsr = line.split()
            if not pending or pending[0] != int(offset) or int(mxcsr, 16) & ~63 != 0x1f80:
                raise ValueError(f"unmatched instruction/changed SSE control mode: {line}")
            offset, a, b = pending
            rows.append((offset, kinds[offset], a, b, int(result, 16)))
            pending = None
    if pending or {r[0] for r in rows} != set(kinds):
        raise ValueError("an expected scalar instruction was skipped")
    return rows, hashlib.sha256(expected).hexdigest()


def main():
    pc_map, elf, lean = (Path(x).resolve() for x in sys.argv[1:])
    document = json.loads(pc_map.read_text())
    if hashlib.sha256(elf.read_bytes()).hexdigest() != document["sha256"]["external/dense-hybrid"]:
        raise ValueError("ELF does not match the PC map")
    with TemporaryDirectory() as directory:
        rows, digest = observe(document, elf, Path(directory))
    records = [f"({i}, .{kind}, {a}, {b}, {r})" for i, kind, a, b, r in rows]
    lean.write_text("import PcScalar\nnamespace NautyVerified.Hybrid.PcScalar\n"
                    "def observed : List (Nat × Op × Nat × Nat × Nat) := [\n  " +
                    ",\n  ".join(records) + "]\nset_option maxRecDepth 100000 in\n"
                    "set_option maxHeartbeats 50000000 in\n"
                    "theorem observed_agree : observed.all (fun (_, op, a, b, r) =>\n"
                    "  result op a b == some r) = true := by decide +kernel\n"
                    "end NautyVerified.Hybrid.PcScalar\n")
    print(f"{len(rows)} observed scalar instructions; stdout sha256 {digest}")


if __name__ == "__main__":
    main()
