#!/usr/bin/env python3
"""Guard the reviewed instruction-to-model mapping against changed code bytes."""
import argparse
import re
import subprocess

# Symbol-relative offsets and complete instruction encodings. The branch
# displacements are part of the encodings.
BODY = {
    0x86: "31 c0",                  # xor eax, eax (initial accumulator)
    0x88: "8b 0c 96",               # mov ecx, [rsi + rdx*4]
    0x8B: "41 89 c8",               # mov r8d, ecx
    0x8E: "41 c1 e8 06",            # shr r8d, 6
    0x92: "83 f1 3f",               # xor ecx, 63
    0x95: "4e 8b 04 c3",            # mov r8, [rbx + r8*8]
    0x99: "49 0f a3 c8",            # bt r8, rcx
    0x9D: "48 11 c0",               # adc rax, rax
    0xA0: "ff c2",                  # inc edx
    0xA2: "f7 c2 3f 00 00 00",      # test edx, 63
    0xA8: "74 0c",                  # je 0xb6
    0xAA: "44 39 d2",               # cmp edx, r10d
    0xAD: "72 d9",                  # jb 0x88
    0xAF: "89 d1",                  # mov ecx, edx
    0xB1: "f7 d9",                  # neg ecx
    0xB3: "48 d3 e0",               # shl rax, cl
    0xB6: "48 ab",                  # stosq (the theorem covers its operand)
}


def check(path):
    result = subprocess.check_output(
        ["objdump", "-w", "-d", "--disassemble=densenauty", path], text=True
    )
    if "file format elf64-x86-64" not in result:
        raise SystemExit(f"{path}: expected x86-64 ELF")
    symbol = re.search(r"^([0-9a-f]+) <densenauty>:$", result, flags=re.M)
    if symbol is None:
        raise SystemExit(f"{path}: could not find densenauty")
    base = int(symbol[1], 16)
    instructions = re.findall(r"^\s*([0-9a-f]+):\s+((?:[a-f0-9]{2} )+)", result, flags=re.M)
    actual = {int(address, 16) - base: bytes.fromhex(code) for address, code in instructions}
    expected = {offset: bytes.fromhex(code) for offset, code in BODY.items()}
    compared = {offset: code for offset, code in actual.items() if 0x86 <= offset < 0xB8}
    if compared != expected:
        for offset in sorted(expected.keys() | compared.keys()):
            if expected.get(offset) != compared.get(offset):
                raise SystemExit(f"{path}: instruction encoding mismatch at densenauty+{offset:#x}")
    print(f"{path}: reviewed instruction bytes match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="+", help="ELF object or linked executable")
    for binary in parser.parse_args().binary:
        check(binary)
