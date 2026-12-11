import ExternalProgram
import NautyVerified.Statement.DenseOf
import Kraken.X64.OmniSemantics

namespace NautyVerified.Hybrid.NativeGlobals

open CompCert4Lean Common.AST Common.Globalenvs Common.Values
open Foundation.Numbers.Rocq.Coq

/-- Instantiate symbolic address initializers at their linked addresses.
    Unsupported initializer forms make the comparison fail. -/
def encode (address : ident → Option Nat) : init_data → Option (List UInt8)
  | .Init_int8 x => some (Nat.toBytes 1 (intOfZ (Lib.Integers.Int.unsigned x)).toNat)
  | .Init_int16 x => some (Nat.toBytes 2 (intOfZ (Lib.Integers.Int.unsigned x)).toNat)
  | .Init_int32 x => some (Nat.toBytes 4 (intOfZ (Lib.Integers.Int.unsigned x)).toNat)
  | .Init_int64 x => some (Nat.toBytes 8 (intOfZ (Lib.Integers.Int64.unsigned x)).toNat)
  | .Init_space n => some (List.replicate (intOfZ n).toNat 0)
  | .Init_addrof id offset => do
    let base ← address id
    return Nat.toBytes 8 (base + (intOfZ (Lib.Integers.Ptrofs.unsigned offset)).toNat)
  | _ => none

def globalVar (id : ident) := do
  let ge := Genv.globalenv externalTarget
  let b ← Genv.find_symbol ge id
  Genv.find_var_info ge b

def bytes (address : ident → Option Nat) (id : ident) : Option (List UInt8) := do
  let gv ← globalVar id
  return (← gv.gvar_init.mapM (encode address)).flatten

/-- Every statically initialized variable in the actual compiler output.
    External declarations with no initializer have no program-owned bytes. -/
def initializedIds : List ident := externalTarget.prog_defs.filterMap fun (id, defn) =>
  match defn with
  | .Gvar gv => if gv.gvar_init.isEmpty then none else some id
  | _ => none

/-- The generic CompCert initialization theorem supplies the actual abstract
    loads described by the same initializer list used to check ELF bytes. -/
theorem initial_loads {m : Common.Memory.mem} (init : Genv.init_mem externalTarget = some m)
    {id b gv} (sym : Genv.find_symbol (Genv.globalenv externalTarget) id = some b)
    (var : globalVar id = some gv) (nonvolatile : gv.gvar_volatile = false) :
    Genv.load_store_init_data (Genv.globalenv externalTarget) m b .Z0 gv.gvar_init := by
  simp [globalVar, sym] at var
  exact (Genv.init_mem_characterization _ _ _ _ _ _ var init).2.2.1 nonvolatile

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_initializes : ∃ m, Genv.init_mem externalTarget = some m :=
  Statement.init_mem_of (by decide +kernel)

/-- A load anywhere in the file-backed data segment of a Kraken initial image.
    Other loader-mapped memory can be present outside this segment. -/
theorem load_data (mem : DataMem) (image : Array UInt8) (start addr size : Nat)
    (fits : image.size ≤ 2^64) (lo : start ≤ addr)
    (hi : addr + size ≤ start + image.size) :
    _root_.Mem.loadBytes (_root_.Mem.storeBytes mem (BitVec.ofNat 64 start) image.toList)
      (BitVec.ofNat 64 addr) size =
        some ((image.extract (addr-start) (addr-start+size)).toList) := by
  let slice := (image.extract (addr-start) (addr-start+size)).toList
  have slen : slice.length = size := by simp [slice]; omega
  unfold _root_.Mem.loadBytes
  have eqn : (List.range size).map (fun i =>
      (_root_.Mem.storeBytes mem (BitVec.ofNat 64 start) image.toList).get?
        (BitVec.ofNat 64 addr + BitVec.ofNat 64 i)) = slice.map some := by
    apply List.ext_getElem
    · simp [slen]
    · intro i hl hr
      have h : i < size := by simpa using hl
      have ix : addr-start+i < image.toList.length := by simp; omega
      have idx := get?_At_idx (w := 64) image.toList (.ofNat 64 start) (addr-start+i)
        (by simp at ix; omega) (by simpa using fits)
      have eqAddr : BitVec.ofNat 64 addr + BitVec.ofNat 64 i =
          BitVec.ofNat 64 start + BitVec.ofNat 64 (addr-start+i) := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, show start + (addr - start + i) = addr+i by omega]
      simp only [List.getElem_map, List.getElem_range, eqAddr, _root_.Mem.storeBytes,
        Std.ExtHashMap.get?_eq_getElem?]
      change (mem ∪ image.toList.At (BitVec.ofNat 64 start))[_]? = _
      rw [Std.ExtHashMap.getElem?_union]
      rw [Std.ExtHashMap.get?_eq_getElem?] at idx
      rw [idx, List.getElem?_eq_getElem ix]
      simp [slice]
  rw [eqn]
  change (slice.map some).mapM id = some slice
  simpa using (List.mapM_pure (m := Option) (f := id) (l := slice))

end NautyVerified.Hybrid.NativeGlobals
