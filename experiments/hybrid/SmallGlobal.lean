import Dispatch

namespace NautyVerified.Hybrid.NativeGlobals

open CompCert4Lean Common.AST Common.Globalenvs Common.Values Common.Memdata
open Foundation.Numbers.Rocq.Coq Lib.Integers

set_option maxRecDepth 100000

private abbrev flag := posOfNatDirect 240
private abbrev base : Nat := 0x40e0c8

/-- Each naturally aligned unsigned load supported by the four-byte object. -/
def flagAccess (i : Fin 7) : memory_chunk × Nat × Nat :=
  if i.val < 4 then (.Mint8unsigned, i.val, 1)
  else if i.val < 6 then (.Mint16unsigned, 2*(i.val-4), 2)
  else (.Mint32, 0, 4)

kernel_rfl flag_descriptor : (globalVar flag).map (fun v => (v.gvar_volatile, v.gvar_init)) =
    some (false, [.Init_space (zOfInt 4)])

private theorem inFile : address flag = some base ∧ ∀ i : Fin 7,
    let (_,o,len) := flagAccess i
    dataStart ≤ base + o ∧ base + o + len ≤ dataStart + linkedData.size ∧
    Int.ofBytes ((linkedData.extract (base+o-dataStart) (base+o-dataStart+len)).toList) = 0 := by
  decide +kernel

/-- The loader and CompCert's actual initial memory agree on every aligned
    8-, 16-, and 32-bit read of domarkers.nauty. In particular the 32-bit
    load in extra_level has a concrete initial value. -/
theorem initial_domarkers (m : Common.Memory.mem) (init : Genv.init_mem externalTarget = some m)
    (prior : DataMem) (b : block) (sym : Genv.find_symbol (Genv.globalenv externalTarget) flag = some b)
    (i : Fin 7) :
    let (chunk, o, len) := flagAccess i
    address flag = some base ∧
    Common.Memory.Mem.load chunk m b (zOfInt o) = some (.Vint Int.zero) ∧
    _root_.Mem.loadInt (_root_.Mem.storeBytes prior (BitVec.ofNat 64 dataStart) linkedData.toList)
      (BitVec.ofNat 64 (base+o)) len = some 0 := by
  have desc := flag_descriptor
  cases gv : globalVar flag with
  | none => rw [gv] at desc; contradiction
  | some v =>
    simp only [gv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at desc
    have stored := initial_loads init sym gv desc.1
    rw [desc.2] at stored
    have zeros : Genv.read_as_zero m b .Z0 (zOfInt 4) := stored.1
    obtain ⟨where_,layout⟩ := inFile
    obtain ⟨lo,hi,bytes⟩ := layout i
    refine ⟨where_, ?_, ?_⟩
    · have one (j : Nat) (small : j ≤ 3) :
          Common.Memory.Mem.load .Mint8unsigned m b (zOfInt j) = some (.Vint Int.zero) := by
        have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases casesJ with rfl | rfl | rfl | rfl
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 0, rfl⟩
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 1, rfl⟩
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 2, rfl⟩
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 3, rfl⟩
      have two (j : Nat) (small : j = 0 ∨ j = 1) :
          Common.Memory.Mem.load .Mint16unsigned m b (zOfInt (2*j)) = some (.Vint Int.zero) := by
        rcases small with rfl | rfl
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 0, rfl⟩
        · exact zeros _ _ (by decide) (by decide) ⟨zOfInt 1, rfl⟩
      change Common.Memory.Mem.load (flagAccess i).1 m b (zOfInt (flagAccess i).2.1) = _
      by_cases h : i.val < 4
      · simpa [flagAccess, h] using one i.val (by omega)
      by_cases h' : i.val < 6
      · simpa [flagAccess, h, h'] using two (i.val-4) (by omega)
      · simpa [flagAccess, h, h'] using zeros .Mint32 (zOfInt 0) (by decide) (by decide) ⟨zOfInt 0,rfl⟩
    · unfold _root_.Mem.loadInt
      rw [load_data _ _ _ _ _ (by decide +kernel) lo hi]
      exact congrArg some bytes

end NautyVerified.Hybrid.NativeGlobals
