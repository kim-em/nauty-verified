"""Substitute one function in the assembly emitted by scripts/build_binary.sh."""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def symbol(binary, name="nextelement"):
    symbols = subprocess.check_output(["nm", "-S", binary], text=True)
    match = re.search(rf"(?m)^([0-9a-f]+) ([0-9a-f]+) T {re.escape(name)}$", symbols)
    if match is None:
        raise ValueError(f"missing {name} in {binary}")
    return tuple(int(x, 16) for x in match.groups())


def section(binary, name):
    headers = subprocess.check_output(["objdump", "-h", binary], text=True)
    pattern = r"(?m)^\s*\d+\s+" + re.escape(name) + r"\s+(\w+)\s+(\w+)\s+\w+\s+(\w+)"
    size, address, offset = (int(x, 16) for x in re.search(pattern, headers).groups())
    return address, binary.read_bytes()[offset:offset+size]


def build(baseline, compcert, out):
    out.mkdir(parents=True, exist_ok=True)
    entry, old_size = symbol(baseline / "dense")
    asm = (baseline / "dense.s").read_text()
    leaf = (HERE.parent / "kraken/nextelement.S").read_text()
    prefix, body_and_tail = asm.split("\nnextelement:\n")
    _, suffix = body_and_tail.split("\t.type\tnextelement, @function\n")
    _, body = leaf.split("\nnextelement:\n")
    body, _ = body.split(".size nextelement,")
    # Keep each downstream function at its original PC. The symbol size
    # describes just the reachable instructions, before the padding.
    replacement = ("\nnextelement:\n\t.cfi_startproc\n" + body + "\t.cfi_endproc\n"
                   "\t.type\tnextelement, @function\n\t.size\tnextelement, . - nextelement\n"
                   f"\t.org nextelement + {old_size}, 0x90\n")
    size_line = "\t.size\tnextelement, . - nextelement\n"
    if not suffix.startswith(size_line):
        raise ValueError("unexpected CompCert assembly after function")
    source = out / "dense-hybrid.s"
    source.write_text(prefix + replacement + suffix[len(size_line):])
    obj = out / "dense-hybrid.o"
    binary = out / "dense-hybrid"
    subprocess.run(["cc", "-c", source, "-o", obj], check=True)
    subprocess.run(["cc", "-no-pie", "-o", binary, obj, baseline / "io_stdio.o",
                    compcert / "runtime/libcompcert.a"], check=True)
    if symbol(binary)[0] != entry:
        raise ValueError("replacement moved")
    before, old = section(baseline / "dense", ".text")
    base, new = section(binary, ".text")
    offset = entry - base
    if before != base or offset < 0 or offset + old_size > len(old) or len(old) != len(new):
        raise ValueError("incompatible text extent")
    if old[:offset] != new[:offset] or old[offset+old_size:] != new[offset+old_size:]:
        raise ValueError("machine code changed outside nextelement")
    print(f"{binary}: identical surrounding .text; leaf at {entry:#x}, "
          f"{old_size} → {symbol(binary)[1]} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["baseline", "compcert", "out"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    build(args.baseline, args.compcert, args.out)
