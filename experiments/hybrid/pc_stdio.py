"""Bind successful nv_read's ABI boundary and RET to the ordinary linked provider."""
import json
from pathlib import Path
import re
import subprocess
import sys

from build import section


def main():
    binary, prefix, output = map(Path, sys.argv[1:])
    symbols = subprocess.check_output(["nm", "-nS", binary], text=True)
    read, = re.findall(r"(?m)^([0-9a-f]+) [0-9a-f]+ T nv_read$", symbols)
    read = int(read, 16)
    base, text = section(binary, ".text")
    lines = subprocess.check_output(["objdump", "-d", f"--start-address={read}",
                                     f"--stop-address={read+0x49}", binary], text=True)
    if "<__isoc99_scanf@plt>" not in lines or "<exit@plt>" not in lines:
        raise ValueError("unexpected stdio provider")
    off = read-base
    code = text[off:off+36]
    constants, rodata = section(binary, ".rodata")
    fmt = int.from_bytes(code[7:11], "little")
    if rodata[fmt-constants:fmt-constants+4] != b"%ld\x00":
        raise ValueError("unexpected scanf format")
    rows = [code[i:j] for i,j in zip([0,4,6,11,16,21,24,26,31,35],[4,6,11,16,21,24,26,31,35,36])]
    if (rows[0] != bytes.fromhex("4883ec18") or rows[1] != bytes.fromhex("31c0")
            or rows[2][0] != 0xbf or rows[3] != bytes.fromhex("488d742408")
            or rows[4][0] != 0xe8 or rows[5:] != list(map(bytes.fromhex,
            ["83f801","750a","488b442408","4883c418","c3"]))):
        raise ValueError("unexpected nv_read normal path")
    scanf = read + 21 + int.from_bytes(rows[4][1:], "little", signed=True)
    if not re.search(rf"\bcall\s+{scanf:x} <__isoc99_scanf@plt>", lines):
        raise ValueError("unexpected external call destination")
    if not prefix.is_file():
        raise ValueError("missing caller PC map")
    caller, = [f for f in json.loads(prefix.read_text())["functions"] if f["symbol"] == "main"]
    if caller["slices"][7]["call_destination"] != read:
        raise ValueError("main's call and provider symbol disagree")
    output.write_text("namespace NautyVerified.Hybrid.Stdio\n"
                      f"def readAddress : Int64 := {read}\n"
                      f"def readRetAddress : Int64 := {read+35}\n"
                      f"def scanfAddress : Int64 := {scanf}\n"
                      f"def formatAddress : Int64 := {fmt}\n"
                      "def readBytes : List (List UInt8) := [\n  " +
                      ",\n  ".join("["+", ".join(hex(b) for b in raw)+"]" for raw in rows) +
                      "]\nend NautyVerified.Hybrid.Stdio\n")


if __name__ == "__main__":
    main()
