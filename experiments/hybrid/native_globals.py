"""Extract the linked static data image and symbol locations for Lean."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from build import section


def generate(binary, asm, names, module_dir):
    names = dict(json.loads(names.read_text()))
    definitions = json.loads(asm.read_text())["program"][1]
    symbols = {}
    for line in subprocess.check_output(["nm", "-S", "--defined-only", binary], text=True).splitlines():
        match = re.fullmatch(r"([0-9a-f]+) ([0-9a-f]+) (\w) (\S+)", line)
        if match:
            addr, size, kind, name = match.groups()
            if name in symbols:
                raise ValueError(f"ambiguous symbol {name}")
            symbols[name] = int(addr, 16), int(size, 16), kind
    data_addr, data = section(binary, ".data")
    # This fixed non-PIE target has loader relocations for libc, all outside
    # the statically initialized program-owned data range.
    relocs = subprocess.check_output(["readelf", "-rW", binary], text=True)
    if any(data_addr - 7 <= int(pos, 16) < data_addr + len(data)
           for pos in re.findall(r"^([0-9a-f]+)\s+[0-9a-f]+\s+R_X86_64_", relocs, re.M)):
        raise ValueError("runtime relocation overlaps the static data image")
    segments = subprocess.check_output(["readelf", "-lW", binary], text=True)
    loads = [tuple(int(x, 16) for x in m) for m in re.findall(
        r"^\s*LOAD\s+(0x\w+)\s+(0x\w+)\s+0x\w+\s+(0x\w+)\s+0x\w+\s+RW\s+0x\w+$", segments, re.M)]
    file = binary.read_bytes()
    if not any(va <= data_addr and data_addr + len(data) <= va + filesz and
               data == file[off + data_addr - va:off + data_addr - va + len(data)]
               for off, va, filesz in loads):
        raise ValueError(".data differs from writable ELF load image")
    variables = [(int(i), symbols[names[i]]) for i, g in definitions if g[0] == "Gvar" and g[1][2]]
    locations = [(int(i), symbols[name][0]) for i, name in names.items() if name in symbols]
    for i, (addr, size, kind) in variables:
        if kind not in "Dd" or size == 0 or not data_addr <= addr < addr + size <= data_addr + len(data):
            raise ValueError(f"unexpected data location for {names[str(i)]}")
    def emit(text):
        output.write(text + "\n")

    module_dir.mkdir(parents=True, exist_ok=True)
    output = (module_dir / "LinkedDataImage.lean").open("w")
    emit("import NativeGlobals\nnamespace NautyVerified.Hybrid.NativeGlobals")
    emit("open CompCert4Lean Common.AST Common.Globalenvs Foundation.Numbers.Rocq.Coq")
    emit("set_option maxRecDepth 100000\nset_option maxHeartbeats 0")
    emit(f"def dataStart : Nat := {data_addr}")
    emit("def linkedData : Array UInt8 := #[" + ",".join(map(str, data)) + "]")
    emit("def address (id : ident) : Option Nat := match posToNat id with")
    for i, addr in locations:
        emit(f"  | {i} => some {addr}")
    emit("  | _ => none")
    emit("def ids : List ident := [" +
          ",".join(f"posOfNatDirect {i}" for i, _ in variables) + "]")
    emit("theorem complete : initializedIds = ids := by decide +kernel")
    emit("def Matches (id : ident) : Prop := ∃ addr size, address id = some addr ∧"
          " dataStart ≤ addr ∧ addr + size ≤ dataStart + linkedData.size ∧"
          " bytes address id = some ((linkedData.extract (addr-dataStart) (addr-dataStart+size)).toList)")
    namespace = "NautyVerified.Hybrid.NativeGlobals"
    emit(f"end {namespace}")
    output.close()
    batch_names = []
    for offset in range(0, len(variables), 16):
        name = f"LinkedDataVars{offset // 16:02d}"
        batch_names.append(name)
        with (module_dir / (name + ".lean")).open("w") as output:
            emit("import LinkedDataImage")
            emit(f"namespace {namespace}")
            emit("open CompCert4Lean Foundation.Numbers.Rocq.Coq")
            emit("set_option maxRecDepth 100000\nset_option maxHeartbeats 0")
            for i, (addr, size, _) in variables[offset:offset + 16]:
                emit(f"kernel_rfl data{i} : bytes address (posOfNatDirect {i}) = "
                     f"some ((linkedData.extract ({addr}-dataStart) ({addr}-dataStart+{size})).toList)")
                emit(f"theorem var{i} : Matches (posOfNatDirect {i}) := by\n"
                     f"  exact ⟨{addr}, {size}, by decide +kernel, by decide, by decide +kernel, data{i}⟩")
            emit(f"end {namespace}")
    output = (module_dir / "LinkedGlobals.lean").open("w")
    for name in batch_names:
        emit(f"import {name}")
    emit(f"namespace {namespace}")
    emit("open CompCert4Lean Common.AST Common.Globalenvs Foundation.Numbers.Rocq.Coq")
    emit("set_option maxRecDepth 100000\nset_option maxHeartbeats 0")
    emit("theorem linked_initializers : ∀ id ∈ initializedIds, Matches id := by")
    emit("  rw [complete]\n  unfold ids")
    for i, _ in variables:
        emit(f"  refine (List.forall_mem_cons (p := Matches)).mpr ⟨var{i}, ?_⟩")
    emit("""  simp

/-- Initial memory on the CompCert side and the linked data installed in
    Kraken agree on every initializer, including resolved function pointers. -/
theorem linked_initial_memory {m : Common.Memory.mem}
    (init : Genv.init_mem externalTarget = some m) (before : DataMem)
    (id : ident) (owned : id ∈ initializedIds) {b gv}
    (sym : Genv.find_symbol (Genv.globalenv externalTarget) id = some b)
    (var : globalVar id = some gv) :
    ∃ addr size, address id = some addr ∧
      (gv.gvar_volatile = false →
        Genv.load_store_init_data (Genv.globalenv externalTarget) m b .Z0 gv.gvar_init) ∧
      _root_.Mem.loadBytes (_root_.Mem.storeBytes before (BitVec.ofNat 64 dataStart)
        linkedData.toList) (BitVec.ofNat 64 addr) size = bytes address id := by
  obtain ⟨addr, sz, a, lo, hi, expected⟩ := linked_initializers id owned
  exact ⟨addr, sz, a, initial_loads init sym var,
    (load_data before linkedData dataStart addr sz (by decide +kernel) lo hi).trans expected.symm⟩

end NautyVerified.Hybrid.NativeGlobals""")
    output.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["binary", "asm", "names", "module_dir"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    generate(args.binary, args.asm, args.names, args.module_dir)
