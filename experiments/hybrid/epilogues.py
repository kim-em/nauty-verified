"""Match every retained CompCert frame teardown to its linked ADD/RET."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from build import section
from prologues import scan as scan_entries


def scan(binary, asm, names):
    entries = list(scan_entries(binary, asm, names))
    definitions = dict(json.loads(asm.read_text())["program"][1])
    symbols = dict(json.loads(names.read_text()))
    text_start, text = section(binary, ".text")
    sizes = {}
    for line in subprocess.check_output(["nm", "-S", "--defined-only", binary], text=True).splitlines():
        match = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) [tT] (\S+)", line)
        if match:
            sizes[match[3]] = int(match[1], 16), int(match[2], 16)
    disassembly = subprocess.check_output(["llvm-objdump", "-d", "-j", ".text", binary], text=True)
    instructions = [(int(pc, 16), bytes.fromhex(raw), mnemonic) for pc, raw, mnemonic in re.findall(
        r"^\s*([0-9a-f]+):((?: [0-9a-f]{2})+)\s+(\S+)", disassembly, re.M)]
    for caller, size, ra, link, take, entry_pc, *_ in entries:
        name = symbols[str(caller)]
        code = definitions[str(caller)][1][1][2]
        frees = [i for i, op in enumerate(code) if op[0] == "Pfreeframe"]
        returns = [i for i, op in enumerate(code) if op[0] == "Pret"]
        if len(frees) != 1 or returns != [frees[0] + 1]:
            raise ValueError(f"{name}: expected one Pfreeframe/Pret pair")
        index = frees[0]
        if list(map(int, code[index][1:])) != [size, ra, link]:
            raise ValueError(f"{name}: frame teardown differs from allocation")
        start, extent = sizes[name]
        if start != entry_pc:
            raise ValueError(f"{name}: inconsistent entry point")
        body = [ins for ins in instructions if start <= ins[0] < start + extent]
        rets = [i for i, ins in enumerate(body) if ins[2].startswith("ret")]
        if len(rets) != 1 or rets[0] == 0:
            raise ValueError(f"{name}: expected one linked RET with preceding ADD")
        add_pc, raw_add, _ = body[rets[0] - 1]
        ret_pc, raw_ret, _ = body[rets[0]]
        add = (bytes.fromhex("48 83 c4") + take.to_bytes(1, "little", signed=True) if take < 128
               else bytes.fromhex("48 81 c4") + take.to_bytes(4, "little", signed=True))
        offset = add_pc - text_start
        if (raw_add != add or raw_ret != b"\xc3" or add_pc + len(add) != ret_pc or
                text[offset:offset + len(add) + 1] != add + raw_ret):
            raise ValueError(f"{name}: unexpected linked return bytes at {add_pc:#x}")
        yield caller, index, add_pc, ret_pc, len(add)


def generate(binary, asm, names):
    rows = list(scan(binary, asm, names))
    if not rows or len({row[2] for row in rows}) != len(rows):
        raise ValueError("empty or overlapping linked returns")
    print("""import Epilogue
import LinkedPrologues

namespace NautyVerified.Hybrid.NativeFrame

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def linkedReturns : Array ReturnSite := #[""")
    for i, (_, index, add, ret, length) in enumerate(rows):
        print(f"  ⟨linkedEntries[{i}], {index}, {add}, {ret}, {length}⟩,")
    print("""]

abbrev linkedReturn (i : Fin linkedReturns.size) := linkedReturns[i]

theorem linked_returns_complete :
    internalIds = linkedReturns.toList.map (fun r => r.entry.caller) := by decide +kernel

theorem linked_return_offsets_complete :
    targetReturnOffsets = linkedReturns.toList.flatMap (fun r =>
      [(r.entry.caller, r.index, false), (r.entry.caller, r.index + 1, true)]) := by decide +kernel

theorem linked_returns_checked : ∀ i : Fin linkedReturns.size,
    (linkedReturn i).checked = true := by decide +kernel

private theorem returnSizes : ∀ i : Fin linkedReturns.size,
    let r := linkedReturn i
    @Kraken.Program.size _ _ r.code r.layout < 2^64 := by decide +kernel

@[instance_reducible]
def returnLayout (i : Fin linkedReturns.size) : Kraken.WellFormedLayout (linkedReturn i).code where
  toLayout := (linkedReturn i).layout
  no_overflow := returnSizes i
  unique_labels := by simp [ReturnSite.code, epilogue, Kraken.Program.labels]

theorem linked_return_addresses : ∀ i : Fin linkedReturns.size,
    let r := linkedReturn i
    let exe := @List.toExecutable _ _ r.code (returnLayout i).toLayout
    exe.addrOf 0 = r.start ∧ exe.addrOf 1 = r.retPC ∧ exe.addrOf 2 = r.retPC + 1 := by decide +kernel

theorem linked_target_return (i : Fin linkedReturns.size) : (linkedReturn i).TargetReturn :=
  ReturnSite.target_return (linked_returns_checked i)

theorem linked_return_preserves_row (i : Fin linkedReturns.size) :
    (linkedReturn i).PreservesRow (returnLayout i) :=
  (linkedReturn i).return_preserves_row (returnLayout i) (linked_returns_checked i) (linked_return_addresses i).1

theorem linked_native_return (i : Fin linkedReturns.size) (s : MachineData) (ra : Int64)
    (slot : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + BitVec.ofNat 64 (linkedReturn i).entry.take) 8 =
      some (ra.toBitVec.toNat : Int)) :
    let r := linkedReturn i
    let take := BitVec.ofNat 64 r.entry.take
    Eventually (step1 (@List.toExecutable _ _ r.code (returnLayout i).toLayout))
      (fun t => t.pc = ra ∧ t.data.regs = {s.regs with rsp := UInt64.ofBitVec (s.regs.rsp.toBitVec + take) + 8} ∧
        t.data.dmem = s.dmem ∧ t.data.df = s.df) ⟨s, r.start⟩ := by
  dsimp only
  rw [← (linked_return_addresses i).1]
  exact @run_epilogue _ (returnLayout i) s ra slot

end NautyVerified.Hybrid.NativeFrame""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["binary", "asm", "names"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    generate(args.binary, args.asm, args.names)
