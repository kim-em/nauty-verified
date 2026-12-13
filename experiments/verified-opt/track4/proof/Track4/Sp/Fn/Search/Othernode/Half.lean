import Track4.Sp.Fn.Search.Othernode.Frame
import Track4.Sp.Fn.Search.Firstpath.Code

/-!
# `othernode0`: 4-byte accesses to 8-byte frame slots

The slots `v08` and `s10` are 8 bytes wide, but `othernode0` also stores and loads 4 bytes at
offset 0 of each (e.g. `mov %eax,0x8(%rsp)` at `0x402adb`). `half_store` stores 4 bytes into
an 8-byte slot, which then holds `lo4 x v`. `half_load` gives the slot's low 4 bytes.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState
open Track4.Sp.Search.Firstpath (Env Outer)

theorem toBytes_add (k j : Nat) (v : Int) :
    Int.toBytes (k + j) v = Int.toBytes k v ++ Int.toBytes j (v / 256 ^ k) := by
  induction k generalizing v with
  | zero => simp [Int.toBytes]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [Int.toBytes, List.cons_append]
    rw [ih, Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

/-- An 8-byte value whose low 4 bytes were overwritten by `x`. -/
def lo4 (x v : Int) : Int := x % 2 ^ 32 + v / 2 ^ 32 * 2 ^ 32

theorem lo4_bytes (x v : Int) :
    Int.toBytes 8 (lo4 x v) = Int.toBytes 4 x ++ Int.toBytes 4 (v / 256 ^ 4) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, toBytes_add]
  congr 1
  · exact Track4.Sp.Search.Firstpath.toBytes_congr (by unfold lo4; omega)
  · congr 1; unfold lo4; omega

theorem lo4_low (x v : Int) : Int.toBytes 4 (lo4 x v) = Int.toBytes 4 x :=
  Track4.Sp.Search.Firstpath.toBytes_congr (by unfold lo4; omega)

section
variable {α : Type} [DecidableEq α] (R : Region α) {b : α → Int} {F : Mem 64 → Prop}
  {m : Mem 64}

/-- The low 4 bytes of an 8-byte field. -/
theorem half_load (h : m =⋆ R.At b ⋆ F) (f : α) (hw : R.width f = 8) :
    m =⋆ Eq ((Int.toBytes 4 (b f)).At (R.addr f)) ⋆
      (Eq ((Int.toBytes 4 (b f / 256 ^ 4)).At (R.addr f + BitVec.ofNat 64 4)) ⋆ (R.rest b f ⋆ F)) := by
  have h1 := R.load h f
  rw [hw, show (8 : Nat) = 4 + 4 from rfl, toBytes_add,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length, sep_assoc] at h1
  exact h1

/-- A 4-byte store at offset 0 of an 8-byte field. -/
theorem half_store (h : m =⋆ R.At b ⋆ F) (f : α) (hw : R.width f = 8) (x : Int) :
    m.storeInt (R.addr f) 4 x =⋆ R.At (setF b f (lo4 x (b f))) ⋆ F := by
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨half_load R h f hw, Int.toBytes_length _ _⟩ x
  rw [R.focus (setF b f (lo4 x (b f))) f, setF_self, R.rest_update, hw]
  unfold cell
  rw [lo4_bytes,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length, sep_assoc, sep_assoc]
  exact hs

end

/-- A 4-byte store at offset 0 of an 8-byte slot of the body. -/
theorem obody_store4 {E : Env} {b : OP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : OBody E b X s) (f : OP) (hw : f.width = 8) (x : Int) :
    s.dmem.storeInt (E.a + BitVec.ofNat 64 f.off) 4 x =⋆
      (oframeR E.a).At (setF b f (lo4 x (b f))) ⋆ (Outer E ⋆ X) :=
  half_store (oframeR E.a) h f hw x

/-- A 4-byte load at offset 0 of an 8-byte slot of the body. -/
theorem obody_load4 {E : Env} {b : OP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : OBody E b X s) (f : OP) (hw : f.width = 8) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (b f)).At (E.a + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, half_load (oframeR E.a) h f hw⟩

end Track4.Sp.Search.Othernode
