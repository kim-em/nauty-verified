"""Check that every function-pointer data entry for a replaced routine in the linked ELF holds that routine's address.

Usage: dispatch_entries.py ELF OBJECT ROUTINE...

`cheapautom` (dense) and `cheapautom_sg` (sparse) are never called directly. The compiled callers
reach them only through nauty's dispatch tables (`dispatch_graph`, `dispatch_sparse`), whose
CompCert initializers are `Init_addrof` entries, printed as `.quad cheapautom` and resolved by the
linker. For each ROUTINE, this script finds every `R_X86_64_64` relocation against it (addend 0)
in the data sections of OBJECT, the assembled compiled callers. It locates the object symbol
that contains the relocated word (for example `dispatch_graph`, whose name must be unique in the
ELF), reads the 8 bytes at the same offset from that symbol in the linked ELF, and requires them
to equal the ELF address of ROUTINE, the start of the decoded, proved routine (layout.py checks
the decoded program against the same symbol). It fails unless each ROUTINE has at least one
such entry, and unless every entry matches.
"""
import re
import subprocess
import sys


def readelf(*args):
    return subprocess.check_output(["readelf", "-W", *args], text=True)


def sections(path):
    """Section index -> (name, address, file offset, size)."""
    out = {}
    for line in readelf("-S", path).splitlines():
        m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)", line)
        if m:
            out[int(m.group(1))] = (m.group(2), int(m.group(3), 16), int(m.group(4), 16), int(m.group(5), 16))
    return out


def symbols(path):
    """(name, value, size, type, bind, section index or None) for every symbol of `.symtab`."""
    rows = []
    for line in readelf("-s", path).splitlines():
        parts = line.split()
        if len(parts) == 8 and parts[0].endswith(":") and parts[0][:-1].isdigit():
            _, value, size, kind, bind, _, ndx, name = parts
            rows.append((name, int(value, 16), int(size, 0), kind, bind, int(ndx) if ndx.isdigit() else None))
    return rows


def unique_address(rows, name, path):
    found = [r for r in rows if r[0] == name and r[5] is not None]
    if len(found) != 1:
        raise ValueError(f"{path}: {len(found)} definitions of {name}")
    return found[0][1]


def relocations(path, target):
    """(section name, offset) of each R_X86_64_64 relocation against `target` with addend 0."""
    out, current = [], None
    for line in readelf("-r", path).splitlines():
        m = re.match(r"Relocation section '\.rela(\S+)'", line)
        if m:
            current = m.group(1)
            continue
        parts = line.split()
        if len(parts) >= 5 and parts[2] == "R_X86_64_64" and parts[4] == target:
            if parts[5:] != ["+", "0"]:
                raise ValueError(f"{path}: relocation against {target} with addend {' '.join(parts[5:])}")
            out.append((current, int(parts[0], 16)))
    return out


def check(elf, obj, routines):
    obj_sections = sections(obj)
    obj_symbols = symbols(obj)
    elf_sections = sections(elf)
    elf_symbols = symbols(elf)
    data = open(elf, "rb").read()
    for routine in routines:
        start = unique_address(elf_symbols, routine, elf)
        entries = relocations(obj, routine)
        if not entries:
            raise ValueError(f"{obj}: no data entry refers to {routine}")
        for section, offset in entries:
            if not section.startswith(".data") and not section.startswith(".rodata"):
                raise ValueError(f"{obj}: {routine} referenced from {section}, not a data section")
            index = [i for i, s in obj_sections.items() if s[0] == section]
            if len(index) != 1:
                raise ValueError(f"{obj}: section {section} not found once")
            holders = [r for r in obj_symbols if r[5] == index[0] and r[3] == "OBJECT"
                       and r[1] <= offset and offset + 8 <= r[1] + r[2]]
            if len(holders) != 1:
                raise ValueError(f"{obj}: {len(holders)} objects hold the {routine} entry at {section}+{offset:#x}")
            holder, base = holders[0][0], holders[0][1]
            address = unique_address(elf_symbols, holder, elf) + (offset - base)
            places = [s for s in elf_sections.values() if s[1] <= address and address + 8 <= s[1] + s[3] and s[1]]
            if len(places) != 1:
                raise ValueError(f"{elf}: address {address:#x} not in exactly one section")
            _, addr, off, _ = places[0]
            word = int.from_bytes(data[off + address - addr:off + address - addr + 8], "little")
            if word != start:
                raise ValueError(f"{elf}: {holder}+{offset - base:#x} holds {word:#x}, not {routine} at {start:#x}")
            print(f"{elf}: {holder}+{offset - base:#x} (at {address:#x}) = {routine} ({start:#x})")


if __name__ == "__main__":
    check(sys.argv[1], sys.argv[2], sys.argv[3:])
