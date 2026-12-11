"""Recover the stock printer's instruction boundaries in the linked retained functions.

Usage: python3 experiments/hybrid/pc_alignment.py BUILD C4L COMPCERT MAP.json [LinkedPc.lean]
BUILD is the hybrid check's output directory. Requires the same GNU toolchain as link.py.
The evidence covers printer expansion and linked instruction boundaries. Each bisimulation
case must additionally relate CompCert's step at that PC to execution of its byte slice.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from build import section

MARKER = re.compile(r'^# annotation: "PC_MAP_(\d+)_(\d+)"\n$')


def command(*args):
    return subprocess.check_output(args, text=True)


def instrument(build, c4l, compcert, work):
    original = build / "original"
    external = build / "external"
    asm = json.loads((external / "asm.json").read_text())
    request = json.loads((original / "print.json").read_text())
    names = json.loads((original / "names.json").read_text())
    if request["names"] != names:
        raise ValueError("printer name table mismatch")
    functions = {}
    expected = []
    for ident, definition in asm["program"][1]:
        if definition[0] != "Gfun" or definition[1][0] != "Internal":
            continue
        body = definition[1][1]
        ops = body[2]
        if ident in functions:
            raise ValueError(f"duplicate internal definition {ident}")
        functions[ident] = ops
        marked = []
        for index in range(len(ops) + 1):
            expected.append((ident, index))
            tag = f"PC_MAP_{ident}_{index}"
            marked.append(["Pbuiltin", ["EF_annot", "1", list(tag.encode()), []], [], ["BR_none"]])
            if index < len(ops):
                marked.append(ops[index])
        body[2] = marked
    marked_json = work / "asm.json"
    marked_json.write_text(json.dumps(asm))
    source = work / "dense.s"
    request.update(root=str(compcert), input=str(marked_json), output=str(source))
    result = subprocess.run([c4l / ".lake/prototype/bridge/bridge"], text=True, capture_output=True,
                            input=json.dumps(request), check=True,
                            env={**os.environ, "COMPCERT_CONFIG": str(compcert / "compcert.ini")})
    if json.loads(result.stdout).get("ok") is not True:
        raise ValueError(result.stdout)
    stripped = []
    labelled = []
    seen = []
    for line in source.read_text().splitlines(keepends=True):
        match = MARKER.fullmatch(line)
        if match:
            seen.append((match[1], int(match[2])))
            labelled.append(f"PC_MAP_{match[1]}_{match[2]}:\n")
        else:
            stripped.append(line)
            labelled.append(line)
    if seen != expected or "".join(stripped).encode() != (external / "dense.s").read_bytes():
        raise ValueError("PC annotations changed the stock printer output or were reordered")
    source.write_text("".join(labelled))
    exe = work / "dense"
    cc = os.environ.get("CC", "cc")
    command(cc, "-c", source, "-o", work / "dense.o")
    command(cc, "-no-pie", "-o", exe, work / "dense.o", external / "leaf.o",
            original / "io_stdio.o", compcert / "runtime/libcompcert.a")
    if section(exe, ".text") != section(external / "dense-hybrid", ".text"):
        raise ValueError("marker labels changed linked text address or bytes")
    return functions, dict(names), exe


def bounds(exe):
    found = {}
    for addr, size, name in re.findall(r"(?m)^([0-9a-f]+) ([0-9a-f]+) [tT] (\S+)$",
                                       command("nm", "-S", exe)):
        if name in found:
            raise ValueError(f"ambiguous text symbol {name}")
        found[name] = int(addr, 16), int(size, 16)
    return found


def disassemble(exe, decoder):
    result = {}
    flags = ["-dwz"] if decoder == "objdump" else ["-d", "--disassemble-zeroes"]
    for line in command(decoder, *flags, "-j", ".text", exe).splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)", line)
        if match:
            addr = int(match[1], 16)
            raw = bytes.fromhex(match[2])
            if addr in result or not 0 < len(raw) <= 15:
                raise ValueError(f"invalid instruction record at {addr:#x}")
            result[addr] = raw, match[3]
    return result


# CompCert x86 condition codes present in this fixed target.
CONDITIONS = {"Cond_b": 2, "Cond_ae": 3, "Cond_e": 4, "Cond_ne": 5, "Cond_be": 6,
              "Cond_a": 7, "Cond_l": 12, "Cond_ge": 13, "Cond_le": 14, "Cond_g": 15}


def branch_destination(op, pc, raw):
    if op[0] == "Pjmp_l":
        prefixes = (b"\xeb", b"\xe9")
    else:
        cc = CONDITIONS[op[1][0]]
        prefixes = (bytes([0x70 + cc]), bytes([0x0f, 0x80 + cc]))
    for prefix, width in zip(prefixes, (1, 4)):
        if raw.startswith(prefix) and len(raw) == len(prefix) + width:
            return pc + len(raw) + int.from_bytes(raw[-width:], "little", signed=True)
    raise ValueError(f"unexpected encoding for {op} at {pc:#x}")


def recover(build, c4l, compcert, work):
    functions, names, labelled = instrument(build, c4l, compcert, work)
    exe = build / "external/dense-hybrid"
    addresses = {(ident, int(i)): int(addr, 16) for addr, ident, i in re.findall(
        r"(?m)^([0-9a-f]+) t PC_MAP_(\d+)_(\d+)$", command("nm", "-an", labelled))}
    symbols = bounds(exe)
    marked_symbols = bounds(labelled)
    base, data = section(exe, ".text")
    decoded = disassemble(exe, "objdump")
    llvm = disassemble(exe, "llvm-objdump")
    entries = []
    last_end = base
    for ident, ops in functions.items():
        name = names[ident]
        start, size = symbols[name]
        end = start + size
        if marked_symbols[name] != (start, size) or not last_end <= start < end <= base + len(data):
            raise ValueError(f"invalid or overlapping ELF extent for {name}")
        last_end = end
        cuts = [addresses[ident, i] for i in range(len(ops) + 1)]
        if cuts[0] != start or cuts[-1] != end:
            raise ValueError(f"unaccounted function entry or exit bytes in {name}")
        label_pcs = {op[1]: i for i, op in enumerate(ops) if op[0] == "Plabel"}
        if len(label_pcs) != sum(op[0] == "Plabel" for op in ops):
            raise ValueError(f"duplicate abstract label in {name}")
        slices = []
        for i, op in enumerate(ops):
            cursor, limit = cuts[i:i + 2]
            if cursor > limit:
                raise ValueError(f"nonmonotone PC map in {name} at {i}")
            records = []
            while cursor < limit:
                raw, text = decoded[cursor]
                llvm_raw, llvm_text = llvm[cursor]
                if (llvm_raw != raw or "<unknown>" in llvm_text
                        or cursor + len(raw) > limit or raw != data[cursor-base:cursor-base+len(raw)]
                        or "(bad)" in text or text.startswith(".byte")):
                    raise ValueError(f"decode crosses a PC boundary or is invalid at {cursor:#x}")
                records.append({"pc": cursor, "bytes": raw.hex(), "disasm": text, "llvm": llvm_text})
                cursor += len(raw)
            if not records and not (op[0] == "Plabel" or (op[0] == "Pmovls_rr" and len(op) == 2)):
                raise ValueError(f"unexpected erased instruction {name}[{i}] {op}")
            if op[0] == "Plabel" and records:
                raise ValueError(f"abstract label emits native code at {name}[{i}]")
            row = {"op": op, "start": cuts[i], "end": limit, "instructions": records}
            if op[0] in ("Pjmp_l", "Pjcc"):
                dest = label_pcs[op[-1]]
                record, = records
                if branch_destination(op, record["pc"], bytes.fromhex(record["bytes"])) != cuts[dest]:
                    raise ValueError(f"branch does not reach CompCert label at {name}[{i}]")
                # Asm.find_label returns the abstract offset *after* Plabel.
                row["branch_offset"] = dest + 1
            if op[0] == "Pcall_s":
                callee = names[op[1]]
                record = records[-1]  # Variadic calls first set the XMM count in AL.
                raw = bytes.fromhex(record["bytes"])
                if len(raw) != 5 or raw[0] != 0xe8:
                    raise ValueError(f"invalid direct CALL at {name}[{i}]")
                target = record["pc"] + 5 + int.from_bytes(raw[1:], "little", signed=True)
                dest_name = callee if callee in symbols else callee + "@plt"
                if ((callee in symbols and symbols[callee][0] != target) or
                        not re.fullmatch(rf"callq?\s+{target:x} <{re.escape(dest_name)}>", record["disasm"])):
                    raise ValueError(f"CALL target differs from {callee} at {name}[{i}]")
                row["call_destination"] = target
            slices.append(row)
        entries.append({"id": int(ident), "symbol": name, "start": start, "end": end, "slices": slices})
    if not entries:
        raise ValueError("empty internal function set")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("build", "c4l", "compcert", "map"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("lean", type=Path, nargs="?")
    args = parser.parse_args()
    build = args.build.resolve()
    with TemporaryDirectory() as temp:
        entries = recover(build, args.c4l.resolve(), args.compcert.resolve(), Path(temp))
    hashes = {name: hashlib.sha256((build / name).read_bytes()).hexdigest() for name in
              ("external/asm.json", "original/names.json", "external/dense.s", "external/dense-hybrid")}
    args.map.write_text(json.dumps({"sha256": hashes, "functions": entries}, separators=(",", ":")) + "\n")
    if args.lean:
        from pc_lean import write_module
        write_module(args.lean, entries)
    rows = [row for fun in entries for row in fun["slices"]]
    erased = Counter(row["op"][0] for row in rows if not row["instructions"])
    print(f"{len(entries)} functions, {len(rows)} abstract PCs, {sum(len(r['instructions']) for r in rows)} "
          f"decoded instructions, {sum(r['end']-r['start'] for r in rows)} function bytes, "
          f"{sum('branch_offset' in r for r in rows)} direct local branches; erased {dict(erased)}")


if __name__ == "__main__":
    main()
