"""Bind main's six spills and first input call to the linked ELF and PC map."""
import hashlib
import json
from pathlib import Path
import sys

from build import section


def main():
    pcmap, binary, output = map(Path, sys.argv[1:])
    data = json.loads(pcmap.read_text())
    if hashlib.sha256(binary.read_bytes()).hexdigest() != data["sha256"]["external/dense-hybrid"]:
        raise ValueError("ELF hash mismatch")
    fn, = [f for f in data["functions"] if f["symbol"] == "main"]
    address, text = section(binary, ".text")
    rows = []
    for sl in fn["slices"][:8]:
        for ins in sl["instructions"]:
            pos, raw = ins["pc"], bytes.fromhex(ins["bytes"])
            if text[pos-address:pos-address+len(raw)] != raw:
                raise ValueError("instruction does not match ELF")
            rows.append((pos, raw))
    if len(rows) != 10 or any(p+len(raw) != q for (p, raw), (q, _) in zip(rows,rows[1:])):
        raise ValueError("unexpected instruction extent")
    output.write_text("namespace NautyVerified.Hybrid.MainInput\n"
                      f"def imageBase : Nat := {rows[0][0]}\n"
                      "def bytes : List (List UInt8) := [\n  " +
                      ",\n  ".join("[" + ", ".join(hex(b) for b in raw) + "]" for _,raw in rows) +
                      "]\nend NautyVerified.Hybrid.MainInput\n")


if __name__ == "__main__":
    main()
