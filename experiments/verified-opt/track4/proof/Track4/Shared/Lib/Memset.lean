import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Setwords
import Track4.Lib.Heap
import Track4.Shared.Lib.Nauty

/-! Declarations of `Track4.Lib.Memset` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.Memset` imports this module. -/

namespace Track4

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

open NautyVerified.Spec (bitAt SetRep)


theorem upd_words (ws : Nat → BitVec 64) (i : Nat) (x : BitVec 64) :
    upd (words ws) i x.toInt = words (fun w => if w = i then x else ws w) := by
  funext w; by_cases h : w = i <;> simp [upd, words, h]

/-- An `int` argument passed on the stack: the 8-byte slot at `a`, whose low 32 bits are `x`
(the same as `Track4.NautyState.ArgInt`, which lives in a module these contracts do not import). -/
def StackInt (a : BitVec 64) (x : Int) : Mem 64 → Prop := fun m =>
  ∃ v : BitVec 64, v.setWidth 32 = BitVec.ofInt 32 x ∧ cell 8 a v.toInt m

theorem ofInt32_toInt (v : BitVec 64) : BitVec.ofInt 32 v.toInt = v.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- The 4-byte load of a stack `int` argument (`movl`/`movslq disp(%rsp)`): its low bytes, with a
frame, reading `x`. -/
theorem StackInt.load {m : Mem 64} {a : BitVec 64} {x : Int} {F : Mem 64 → Prop}
    (h : m =⋆ StackInt a x ⋆ F) :
    ∃ (bs : List UInt8) (F' : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 x ∧ (m =⋆ Eq (bs.At a) ⋆ F') := by
  obtain ⟨m1, m2, hu, hd, ⟨v, hv, hc⟩, h2⟩ := h
  unfold cell at hc
  rw [eqAt_window _ a 0 4 (by simp [Int.toBytes_length]) (by simp [Int.toBytes_length])] at hc
  rw [show a + BitVec.ofNat 64 0 = a by simp] at hc
  refine ⟨((Int.toBytes 8 v.toInt).drop 0).take 4, (Eq (((Int.toBytes 8 v.toInt).take 0).At a) ⋆
    Eq (((Int.toBytes 8 v.toInt).drop (0 + 4)).At (a + BitVec.ofNat 64 (0 + 4)))) ⋆ F,
    by simp [Int.toBytes_length], ?_, ?_⟩
  · rw [List.drop_zero, ← BitVec.ofInt_ofBytes_take 32 4 rfl, ofBytes_toBytes, ← hv,
      ← ofInt32_toInt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, Int.take]
    rw [Int.emod_emod_of_dvd _ (by decide)]
  · rw [← sep_assoc]; exact ⟨m1, m2, hu, hd, hc, h2⟩

end Track4
