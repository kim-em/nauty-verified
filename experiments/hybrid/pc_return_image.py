"""Extract the ordinary near CALL from the linked densenauty-to-nauty slice."""
import hashlib
import json
from pathlib import Path
import sys

from build import section


def main():
    pcmap, elf, output = map(Path, sys.argv[1:])
    doc = json.loads(pcmap.read_text())
    if hashlib.sha256(elf.read_bytes()).hexdigest() != doc["sha256"]["external/dense-hybrid"]:
        raise ValueError("linked executable differs from the PC map")
    caller, = [f for f in doc["functions"] if f["symbol"] == "densenauty"]
    callee, = [f for f in doc["functions"] if f["symbol"] == "nauty"]
    row = caller["slices"][100]
    ins, = row["instructions"]
    base, text = section(elf, ".text")
    start, end = row["start"], row["end"]
    bs = text[start-base:end-base]
    if (caller["id"], callee["id"], row["op"][:2]) != (126, 354, ["Pcall_s", "354"]):
        raise ValueError("unexpected caller, callee or CompCert call instruction")
    if not (ins["pc"] == start and bs.hex() == ins["bytes"] and len(bs) == 5 and bs[0] == 0xE8
            and end + int.from_bytes(bs[1:], "little", signed=True) == row["call_destination"] == callee["slices"][0]["start"]):
        raise ValueError("linked rel32 call does not reach nauty")
    output.write_text("namespace NautyVerified.Hybrid.PcReturnAddress\n"
                      f"def callAddress : Nat := {start}\n"
                      f"def callBytes : List UInt8 := [{', '.join(hex(b) for b in bs)}]\n"
                      "end NautyVerified.Hybrid.PcReturnAddress\n")


if __name__ == "__main__":
    main()
