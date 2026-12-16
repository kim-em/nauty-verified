import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.Setwords
import Track4.Lib.Cells

/-! Declarations of `Track4.Lib.Target` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.Target` imports this module. -/

namespace Track4.NautyState

open Std Std.ExtHashMap

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Kraken.Stack (Owned)

open NautyVerified.Spec (SetRep bitAt)

open Hex.GraphIso.Nauty (VSet)


/-- The size facts of `targetcell`'s precondition. -/
structure TBounds (n M level tcLevel : Nat) (hint : Int) : Prop where
  n0 : 0 < n
  nlt : n < 1073741824
  nM : n ≤ 64 * M
  M0 : 0 < M
  Mlt : M < 33554432
  levlt : level < 2147483648
  hintlt : hint < n
  hintge : -2147483648 ≤ hint
  tclt : tcLevel < 2147483648

/-- The saved registers: `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` from `r - 48`. -/
def Saved (r : BitVec 64) (vs : Nat → Int) : Mem 64 → Prop := CellsAt 8 (r - 48) vs 6

/-- The saved registers hold `t`'s. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

/-- The `k` bytes of `bs` from offset `o`. -/
def window (bs : List UInt8) (o k : Nat) : List UInt8 := (bs.drop o).take k

end Track4.NautyState

namespace Track4.Targetcell

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

open Track4.NautyState

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

/-- `bs` with the bytes `xs` at offset `o`. -/
def setW (bs : List UInt8) (o : Nat) (xs : List UInt8) : List UInt8 :=
  bs.take o ++ (xs ++ bs.drop (o + xs.length))

theorem setW_length {bs : List UInt8} {o : Nat} {xs : List UInt8} (h : o + xs.length ≤ bs.length) :
    (setW bs o xs).length = bs.length := by
  simp [setW]; omega

theorem window_setW_self {bs : List UInt8} {o : Nat} {xs : List UInt8}
    (h : o + xs.length ≤ bs.length) : window (setW bs o xs) o xs.length = xs := by
  simp [window, setW, show (bs.take o).length = o by simp; omega]

theorem window_setW_ne {bs : List UInt8} {o : Nat} {xs : List UInt8} {o' k : Nat}
    (h : o + xs.length ≤ bs.length) (hd : o' + k ≤ o ∨ o + xs.length ≤ o') :
    window (setW bs o xs) o' k = window bs o' k := by
  unfold window setW
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    rw [List.getElem?_append]
    have ht : (bs.take o).length = o := by simp; omega
    rw [ht]
    by_cases h1 : o' + i < o
    · simp [h1, List.getElem?_take]
    · rw [ite_eq_right h1, List.getElem?_append]
      rcases hd with hd | hd
      · omega
      · rw [ite_eq_right (by omega), List.getElem?_drop]
        congr 1; omega
  · simp [hi]

section

theorem ofInt_toInt_bytes' (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _, ofInt_toInt_bytes' _⟩

end

end Track4.Targetcell
