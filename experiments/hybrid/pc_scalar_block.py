"""Extract the linked block for PcScalarDispatch and bind its PCs to compiler offsets."""
import hashlib
import json
from pathlib import Path
import sys

from build import section


def main():
    pcmap, elf, lean = map(Path, sys.argv[1:])
    doc = json.loads(pcmap.read_text())
    if hashlib.sha256(elf.read_bytes()).hexdigest() != doc["sha256"]["external/dense-hybrid"]:
        raise ValueError("ELF hash differs from the PC map")
    f, = [f for f in doc["functions"] if f["symbol"] == "firstpathnode0.nauty"]
    block = f["slices"][387:401]
    if len(block) != 14 or f["id"] != 352:
        raise ValueError("unexpected CompCert block extent")
    base, text = section(elf, ".text")
    ro_base, rodata = section(elf, ".rodata")
    literal = 0x40c018 - ro_base
    if not 0 <= literal <= len(rodata) - 8 or int.from_bytes(rodata[literal:literal+8], "little") != 0x4202a05f20000000:
        raise ValueError("linked group-size threshold differs from binary64 1e10")
    cursor = block[0]["start"]
    rows = []
    for s in block:
        ins, = s["instructions"]
        start, end = s["start"], s["end"]
        data = text[start-base:end-base]
        if cursor != start or not data or data.hex() != ins["bytes"] or ins["pc"] != start:
            raise ValueError("ELF instruction extent differs from map")
        rows.append("⟨%d, [%s]⟩" % (start, ", ".join(f"0x{b:02x}" for b in data)))
        cursor = end
    branch = block[394-387]
    after_taken = f["slices"][branch["branch_offset"]]["start"]
    if branch["branch_offset"] != 407:
        raise ValueError("JB target no longer matches abstract label")
    lean.write_text("import PcScalarRules\nnamespace NautyVerified.Hybrid.PcScalar.Dispatch\n"
                    "def linkedRows : List Row := [\n  " + ",\n  ".join(rows) + "]\n" +
                    f"def entry : Int64 := {block[0]['start']}\n"
                    f"def exitScaled : Int64 := {cursor}\ndef exitSmall : Int64 := {after_taken}\n"
                    "theorem linked_decodable : linkedRows.all (fun r => (decode r.bytes).isSome) = true "
                    ":= by decide +kernel\nend NautyVerified.Hybrid.PcScalar.Dispatch\n")


if __name__ == "__main__":
    main()
