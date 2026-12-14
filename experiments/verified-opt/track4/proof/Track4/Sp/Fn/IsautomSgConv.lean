import Track4.Sp.Fn.IsautomSgRows

/-!
# `isautom_sg`: the contract's memory in the body's layout and back

`SgAt ⋆ perm ⋆ NausparseAt ⋆ HeapS ⋆ R` as `IsoX` with `vmark1`'s marks and stamp opened, and
`Z = Oth b ⋆ (HeapS ⋆ R)`; `XF` back to the contract's memory.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

section Conv
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pp : BitVec 64)
  (perm : Array Nat) (R : Mem 64 → Prop)

theorem sgAt_fun : SgAt sg L G = fun m => SgBounds sg L n G.neighbors.size ∧
    (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m :=
  funext fun m => propext (sgAt_eq sg L G m)

theorem nsAt_fun (snSz sn : Int) : NausparseAt snSz sn = fun m => ∃ b : NausparseF → Int,
    b .snworkSz = snSz ∧ b .snwork = sn ∧
    (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ (nausparseR.At b ⋆ Oth b)) m := by
  funext m
  unfold NausparseAt Oth
  apply propext
  constructor <;> rintro ⟨b, h1, h2, h3⟩ <;> exact ⟨b, h1, h2, sep_conv (by ac_rfl) h3⟩

theorem marks_fun (valA : BitVec 64) (cap p : Int) : MarksAt valA cap p = fun m =>
    ∃ (val : Int) (mk : Nat → Int), 1 ≤ val ∧ val ≤ 32000 ∧
    (∀ i < cap.toNat, 0 ≤ mk i ∧ mk i ≤ val) ∧ 0 ≤ cap ∧
    (cap.toNat = 0 ∨ (0 ≤ p ∧ p + 2 * cap.toNat ≤ 2 ^ 47)) ∧
    (cell 2 valA val ⋆ CellsAt 2 (BitVec.ofInt 64 p) mk cap.toNat) m := rfl

/-- The contract's memory, opened. -/
theorem open_pre {m : Mem 64} {X : Mem 64 → Prop} {snSz sn : Int}
    (h : m =⋆ X ⋆ (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
      (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))) :
    ∃ (b : NausparseF → Int) (val : Int) (mk : Nat → Int), b .snworkSz = snSz ∧ b .snwork = sn ∧
      1 ≤ val ∧ val ≤ 32000 ∧ (∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val) ∧
      0 ≤ b .vmark1Sz ∧
      ((b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47)) ∧
      SgBounds sg L n G.neighbors.size ∧
      m =⋆ X ⋆ IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val) (Oth b ⋆ (HeapS ⋆ R)) := by
  have h1 : m =⋆ NausparseAt snSz sn ⋆ (X ⋆ (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆
      (HeapS ⋆ R)))) := sep_conv (by ac_rfl) h
  rw [nsAt_fun] at h1
  obtain ⟨b, h1⟩ := sep_ex.1 h1
  obtain ⟨hb1, h1⟩ := sep_pure.1 h1
  obtain ⟨hb2, h1⟩ := sep_pure.1 h1
  rw [sep_assoc, marks_fun] at h1
  obtain ⟨val, h2⟩ := sep_ex.1 h1
  obtain ⟨mk, h2⟩ := sep_ex.1 h2
  obtain ⟨hv1, h2⟩ := sep_pure.1 h2
  obtain ⟨hv2, h2⟩ := sep_pure.1 h2
  obtain ⟨hmk, h2⟩ := sep_pure.1 h2
  obtain ⟨hc0, h2⟩ := sep_pure.1 h2
  obtain ⟨hcb, h2⟩ := sep_pure.1 h2
  have h3 : m =⋆ SgAt sg L G ⋆ ((cell 2 vmark1ValA val ⋆
      CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆
      ((nausparseR.At b ⋆ Oth b) ⋆ (X ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (HeapS ⋆ R))))) :=
    sep_conv (by ac_rfl) h2
  rw [sgAt_fun] at h3
  obtain ⟨hB, h3⟩ := sep_pure.1 h3
  exact ⟨b, val, mk, hb1, hb2, hv1, hv2, hmk, hc0, hcb, hB,
    sep_conv (by unfold IsoX; ac_rfl) h3⟩

/-- Back to the contract's memory. -/
theorem close_post {m : Mem 64} {b : NausparseF → Int} {snSz sn : Int}
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn) (hc0 : 0 ≤ b .vmark1Sz)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hB : SgBounds sg L n G.neighbors.size)
    (h : XF G sg L pp perm (Oth b ⋆ (HeapS ⋆ R)) b m) :
    (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))) m := by
  obtain ⟨val, mk, hM, h⟩ := h
  have h0 : m =⋆ emp ⋆ IsoX G sg L pp perm b
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
      (cell 2 vmark1ValA val) (Oth b ⋆ (HeapS ⋆ R)) := by rw [emp_sep]; exact h
  have h3 : m =⋆ (fun m => SgBounds sg L n G.neighbors.size ∧
      (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m) ⋆
      ((cell 2 vmark1ValA val ⋆ CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆
        (CellsAt 4 pp (arrInt perm) n ⋆ (nausparseR.At b ⋆ Oth b) ⋆ (HeapS ⋆ R))) :=
    sep_pure.2 ⟨hB, sep_conv (by unfold IsoX; ac_rfl) h0⟩
  rw [← sgAt_fun] at h3
  have h4 : m =⋆ (fun m => ∃ (val : Int) (mk : Nat → Int), 1 ≤ val ∧ val ≤ 32000 ∧
      (∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val) ∧ 0 ≤ b .vmark1Sz ∧
      ((b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47)) ∧
      (cell 2 vmark1ValA val ⋆ CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) m) ⋆
      (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (nausparseR.At b ⋆ Oth b) ⋆ (HeapS ⋆ R))) :=
    sep_ex.2 ⟨val, sep_ex.2 ⟨mk, sep_pure.2 ⟨by have := hM.st1; omega, sep_pure.2
      ⟨by have := hM.st2; omega, sep_pure.2 ⟨fun i hi => hM.bd i hi, sep_pure.2 ⟨hc0,
        sep_pure.2 ⟨hcb, sep_conv (by ac_rfl) h3⟩⟩⟩⟩⟩⟩⟩
  rw [← marks_fun] at h4
  have h5 : m =⋆ (fun m => b .snworkSz = snSz ∧ b .snwork = sn ∧
      (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ (nausparseR.At b ⋆ Oth b)) m) ⋆
      (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (HeapS ⋆ R))) :=
    sep_pure.2 ⟨hb1, sep_pure.2 ⟨hb2, sep_conv (by ac_rfl) h4⟩⟩
  have h6 : m =⋆ NausparseAt snSz sn ⋆
      (SgAt sg L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (HeapS ⋆ R))) := by
    rw [nsAt_fun]; exact sep_ex.2 ⟨b, h5⟩
  exact sep_conv (by ac_rfl) h6

end Conv
end Track4.Sp.Fn.IsautomSg
