"""Check CompCert's frame expansion against the linked function entries."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from build import section


def rsp_encoding(opcode, displacement):
    if displacement == 0:
        return bytes.fromhex(f"48 {opcode} 04 24")
    if -128 <= displacement < 128:
        return bytes.fromhex(f"48 {opcode} 44 24") + displacement.to_bytes(1, "little", signed=True)
    return bytes.fromhex(f"48 {opcode} 84 24") + displacement.to_bytes(4, "little", signed=True)


def expansion(take, link):
    if take < 128:
        sub = bytes.fromhex("48 83 ec") + take.to_bytes(1, "little", signed=True)
    else:
        sub = bytes.fromhex("48 81 ec") + take.to_bytes(4, "little", signed=True)
    return sub, rsp_encoding("8d", take + 8), rsp_encoding("89", link)


def scan(binary, asm, names):
    names = dict(json.loads(names.read_text()))
    definitions = json.loads(asm.read_text())["program"][1]
    symbols = {}
    for line in subprocess.check_output(["nm", "-S", "--defined-only", binary], text=True).splitlines():
        match = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) [tT] (\S+)", line)
        if match:
            addr, size, name = match.groups()
            if name in symbols:
                raise ValueError(f"ambiguous symbol {name}")
            symbols[name] = int(addr, 16), int(size, 16)
    text_start, text = section(binary, ".text")
    segments = subprocess.check_output(["readelf", "-lW", binary], text=True)
    loads = [tuple(int(value, 16) for value in match) for match in re.findall(
        r"^\s*LOAD\s+(0x\w+)\s+(0x\w+)\s+0x\w+\s+(0x\w+)\s+0x\w+\s+R\s+E\s+0x\w+$",
        segments, re.M)]
    elf_bytes = binary.read_bytes()
    if not any(va <= text_start and text_start + len(text) <= va + size and
               text == elf_bytes[off + text_start - va:off + text_start - va + len(text)]
               for off, va, size in loads):
        raise ValueError(".text differs from executable ELF load image")
    instructions = {}
    disassembly = subprocess.check_output(["llvm-objdump", "-d", "-j", ".text", binary], text=True)
    for match in re.finditer(r"^\s*([0-9a-f]+):((?: [0-9a-f]{2})+)\s+\S", disassembly, re.M):
        pc, raw = match.groups()
        instructions[int(pc, 16)] = bytes.fromhex(raw)
    for key, gd in definitions:
        if gd[0] != "Gfun" or gd[1][0] != "Internal":
            continue
        name = names[key]
        start, symbol_size = symbols[name]
        code = gd[1][1][2]
        op, *args = code[0]
        if op != "Pallocframe":
            raise ValueError(f"{name} does not begin with Pallocframe")
        size, ra, link = map(int, args)
        take = ((size + 15) // 16) * 16 - 8
        if not (0 < size < 2**31 and ra == size - 8 and 0 <= link and link + 8 <= ra):
            raise ValueError(f"invalid abstract frame for {name}")
        pc = start
        pcs, lengths = [], []
        for raw in expansion(take, link):
            offset = pc - text_start
            if offset < 0 or instructions.get(pc) != raw or text[offset:offset + len(raw)] != raw:
                raise ValueError(f"{name}: unexpected instruction bytes at {pc:#x}")
            pcs.append(pc)
            lengths.append(len(raw))
            pc += len(raw)
        if pc not in instructions or pc >= start + symbol_size:
            raise ValueError(f"{name}: missing first instruction after frame allocation")
        yield int(key), size, ra, link, take, *pcs, pc, lengths


def generate(binary, asm, names):
    entries = list(scan(binary, asm, names))
    if len({row[5] for row in entries}) != len(entries):
        raise ValueError("retained functions have overlapping entry addresses")
    if not entries:
        raise ValueError("no retained function entries")
    print("""import PrologueSites
namespace NautyVerified.Hybrid.NativeFrame
open CompCert4Lean Common.AST Common.Globalenvs Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Integers
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def linkedEntries : Array Entry := #[ """)
    for caller, size, ra, link, take, start, pc1, pc2, end, lengths in entries:
        print(f"  ⟨{caller}, {size}, {ra}, {link}, {take}, {start}, {pc1}, {pc2}, {end}, #[{', '.join(map(str, lengths))}]⟩,")
    print("""]

abbrev linkedEntry (i : Fin linkedEntries.size) : Entry := linkedEntries[i]

private theorem sizes : ∀ i : Fin linkedEntries.size,
    let e := linkedEntry i
    @Kraken.Program.size _ _ e.code e.layout < 2^64 := by decide +kernel

@[instance_reducible]
def linkedLayout (i : Fin linkedEntries.size) : Kraken.WellFormedLayout (linkedEntry i).code where
  toLayout := (linkedEntry i).layout
  no_overflow := sizes i
  unique_labels := by simp [Entry.code, prologue, Kraken.Program.labels]

theorem linked_addresses : ∀ i : Fin linkedEntries.size,
    let e := linkedEntry i
    let exe := @List.toExecutable _ _ e.code (linkedLayout i).toLayout
    exe.addrOf 0 = e.start ∧ exe.addrOf 1 = e.pc1 ∧
      exe.addrOf 2 = e.pc2 ∧ exe.addrOf 3 = e.finish := by decide +kernel

theorem linked_frame_slots : ∀ i : Fin linkedEntries.size,
    let e := linkedEntry i
    e.ra = e.size - 8 ∧ e.take = (e.size + 15) / 16 * 16 - 8 ∧
      e.link + 8 ≤ e.ra ∧ (e.take = e.ra ∨ e.take = e.ra + 8) ∧ e.take + 8 ≤ 2^64 := by decide +kernel

theorem linked_frames_complete :
    internalIds = linkedEntries.toList.map Entry.caller := by decide +kernel

theorem linked_frames_match : ∀ i : Fin linkedEntries.size,
    (linkedEntry i).checked = true := by decide +kernel

private theorem abstractSlots : ∀ i : Fin linkedEntries.size,
    let e := linkedEntry i
    e.size < 2^64 ∧ e.link + 8 ≤ e.size ∧ e.ra + 8 ≤ e.size ∧
      e.link % 8 = 0 ∧ e.ra % 8 = 0 := by decide +kernel

theorem linked_target_step (i : Fin linkedEntries.size) : (linkedEntry i).TargetProgress := by
  obtain ⟨bounded, linkWithin, returnWithin, linkAligned, returnAligned⟩ := abstractSlots i
  exact Entry.target_progress (linked_frames_match i) bounded linkWithin returnWithin
    linkAligned returnAligned

/-- The native fragment executes from the linked symbol to its first instruction
    after the CompCert frame expansion. At entry CALL has placed the return
    address at RSP, so its physical slot is now at offset take. -/
theorem linked_prologue (i : Fin linkedEntries.size) (s : MachineData)
    (slot : ∃ v, let e := linkedEntry i
      _root_.Mem.loadInt s.dmem (s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec +
        (Int64.ofNat e.link).toBitVec) 8 = some v) :
    let e := linkedEntry i
    let base := s.regs.rsp.toBitVec - (Int64.ofNat e.take).toBitVec
    Eventually (step1 (@List.toExecutable _ _ e.code (linkedLayout i).toLayout))
      (fun t => t.pc = e.finish ∧
        t.data.regs = {s.regs with rsp := .ofBitVec base, rax := s.regs.rsp + 8} ∧
        t.data.dmem = _root_.Mem.storeInt s.dmem (base + (Int64.ofNat e.link).toBitVec) 8
          (s.regs.rsp.toBitVec + 8#64).toInt ∧ t.data.df = s.df) ⟨s, e.start⟩ := by
  dsimp only
  rw [← (linked_addresses i).1, ← (linked_addresses i).2.2.2]
  exact @allocframe _ _ (linkedLayout i) s slot

/-- The return slot lies at the physical offset from the new RSP and
    has the same contents as the entry slot pushed by the hardware CALL. -/
theorem linked_return_slot (i : Fin linkedEntries.size) (s : MachineData) :
    let e := linkedEntry i
    let base := s.regs.rsp.toBitVec - BitVec.ofNat 64 e.take
    _root_.Mem.loadInt (_root_.Mem.storeInt s.dmem (base + BitVec.ofNat 64 e.link) 8
      (s.regs.rsp.toBitVec + 8#64).toInt) (base + BitVec.ofNat 64 e.take) 8 =
    _root_.Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 := by
  dsimp only
  obtain ⟨_, _, linkLe, takeEq, bound⟩ := linked_frame_slots i
  have disjoint : (linkedEntry i).link + 8 ≤ (linkedEntry i).take := by omega
  rw [return_slot_unchanged _ _ _ _ disjoint bound, BitVec.sub_add_cancel]

end NautyVerified.Hybrid.NativeFrame""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["binary", "asm", "names"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    generate(args.binary, args.asm, args.names)
