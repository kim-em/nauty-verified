import Track4.Sp.Fn.UpdatecanSgRow

/-!
# `updatecan_sg`: the contract's memory in the body's layout and back

`SgAt ⋆ CanonSgAt ⋆ lab ⋆ NausparseAt ⋆ HeapS ⋆ R` as `UX` with the store opened, `work1`'s
block as `W` and `Z = OthU b ⋆ (HeapS ⋆ R)`; and back, with the store at `updatecan …`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sgAt_fun)

/-- nausparse.c's statics other than `work1`'s block (and the pairs themselves). -/
def OthU (b : NausparseF → Int) : Mem 64 → Prop :=
  MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ (MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆
    (DynBlock 4 (b .work2Sz) (b .work2) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
    DynBlock16 4 (b .work4Sz) (b .work4))))

theorem othU_set (b : NausparseF → Int) (v w : Int) :
    OthU (setF (setF b .work1Sz v) .work1 w) = OthU b := by
  simp [OthU, setF]

theorem nsAt_funU (snSz sn : Int) : NausparseAt snSz sn = fun m => ∃ b : NausparseF → Int,
    b .snworkSz = snSz ∧ b .snwork = sn ∧
    (DynBlock 4 (b .work1Sz) (b .work1) ⋆ (nausparseR.At b ⋆ OthU b)) m := by
  funext m
  unfold NausparseAt OthU
  apply propext
  constructor <;> rintro ⟨b, h1, h2, h3⟩ <;> exact ⟨b, h1, h2, sep_conv (by ac_rfl) h3⟩

theorem dyn_fun (k : Nat) (cap p : Int) : DynBlock k cap p = fun m => 0 ≤ cap ∧
    (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47)) ∧
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m := rfl

section Conv
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (c : BitVec 64)
  (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (R : Mem 64 → Prop)

theorem canon_fun (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (sr : Nat) :
    CanonSgAt c cl Rw sr = fun m => ∃ nde : Int, ∃ nv : Int, ∃ lens : Nat → Int,
      ∃ vv : Nat → Int, ∃ dv : Nat → Int, ∃ ev : Nat → Int,
      CanonRowsI Rw sr vv dv ev ∧ Rw.offsets.size = n + 1 ∧ SgBounds c cl n Rw.neighbors.size ∧
      (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
        CellsAt 4 cl.e ev Rw.neighbors.size))) m := by
  funext m
  unfold CanonSgAt CS
  apply propext
  constructor
  · rintro ⟨nde, nv, lens, vv, dv, ev, h1, h2, h3, h4⟩
    exact ⟨nde, nv, lens, vv, dv, ev, h1, h2, h3, sep_conv (by ac_rfl) h4⟩
  · rintro ⟨nde, nv, lens, vv, dv, ev, h1, h2, h3, h4⟩
    exact ⟨nde, nv, lens, vv, dv, ev, h1, h2, h3, sep_conv (by ac_rfl) h4⟩

/-- The contract's memory, opened. -/
theorem open_pre {m : Mem 64} {X : Mem 64 → Prop} {snSz sn : Int}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {sr : Nat}
    (hsz : Rw.neighbors.size = G.neighbors.size)
    (h : m =⋆ X ⋆ (SgAt sg L G ⋆ (CanonSgAt c cl Rw sr ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))))) :
    ∃ (b : NausparseF → Int) (nde nv : Int) (lens vv dv ev : Nat → Int),
      b .snworkSz = snSz ∧ b .snwork = sn ∧ 0 ≤ b .work1Sz ∧
      ((b .work1Sz).toNat = 0 ∨ (0 ≤ b .work1 ∧ b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47)) ∧
      CanonRowsI Rw sr vv dv ev ∧ Rw.offsets.size = n + 1 ∧
      SgBounds c cl n G.neighbors.size ∧ SgBounds sg L n G.neighbors.size ∧
      m =⋆ X ⋆ UX G sg L c cl pl lab nde nv lens vv dv ev
        (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1))) b (OthU b ⋆ (HeapS ⋆ R)) := by
  have h1 : m =⋆ NausparseAt snSz sn ⋆ (CanonSgAt c cl Rw sr ⋆ (X ⋆ (SgAt sg L G ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R))))) := sep_conv (by ac_rfl) h
  rw [nsAt_funU] at h1
  obtain ⟨b, h1⟩ := sep_ex.1 h1
  obtain ⟨hb1, h1⟩ := sep_pure.1 h1
  obtain ⟨hb2, h1⟩ := sep_pure.1 h1
  rw [sep_assoc, dyn_fun] at h1
  obtain ⟨hc0, h1⟩ := sep_pure.1 h1
  obtain ⟨hcb, h1⟩ := sep_pure.1 h1
  have h2 : m =⋆ CanonSgAt c cl Rw sr ⋆ (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)) ⋆
      ((nausparseR.At b ⋆ OthU b) ⋆ (X ⋆ (SgAt sg L G ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R)))))) := sep_conv (by ac_rfl) h1
  rw [canon_fun] at h2
  obtain ⟨nde, h2⟩ := sep_ex.1 h2
  obtain ⟨nv, h2⟩ := sep_ex.1 h2
  obtain ⟨lens, h2⟩ := sep_ex.1 h2
  obtain ⟨vv, h2⟩ := sep_ex.1 h2
  obtain ⟨dv, h2⟩ := sep_ex.1 h2
  obtain ⟨ev, h2⟩ := sep_ex.1 h2
  obtain ⟨hR, h2⟩ := sep_pure.1 h2
  obtain ⟨hRo, h2⟩ := sep_pure.1 h2
  obtain ⟨hBc, h2⟩ := sep_pure.1 h2
  rw [hsz] at h2 hBc
  have h3 : m =⋆ SgAt sg L G ⋆ ((CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      CellsAt 4 cl.e ev G.neighbors.size))) ⋆ (Owned (4 * (b .work1Sz).toNat)
      (BitVec.ofInt 64 (b .work1)) ⋆ ((nausparseR.At b ⋆ OthU b) ⋆ (X ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R)))))) := sep_conv (by ac_rfl) h2
  rw [sgAt_fun] at h3
  obtain ⟨hB, h3⟩ := sep_pure.1 h3
  exact ⟨b, nde, nv, lens, vv, dv, ev, hb1, hb2, hc0, hcb, hR, hRo, hBc, hB,
    sep_conv (by unfold UX; ac_rfl) h3⟩

/-- Back to the contract's memory, the store at `U`. -/
theorem close_post {m : Mem 64} {b : NausparseF → Int} {snSz sn : Int}
    {U : Hex.GraphIso.Nauty.Sparse.Rows n} {nde nv : Int} {lens vv dv ev w : Nat → Int} {cap : Nat}
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn) (hc0 : 0 ≤ b .work1Sz)
    (hcb : (b .work1Sz).toNat = 0 ∨ (0 ≤ b .work1 ∧ b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47))
    (hcap : cap = (b .work1Sz).toNat) (hcap' : 4 * cap ≤ 2 ^ 64)
    (hB : SgBounds sg L n G.neighbors.size) (hBc : SgBounds c cl n G.neighbors.size)
    (hU : CanonRowsI U n vv dv ev) (hUo : U.offsets.size = n + 1)
    (hUn : U.neighbors.size = G.neighbors.size)
    (h : m =⋆ UX G sg L c cl pl lab nde nv lens vv dv ev
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b (OthU b ⋆ (HeapS ⋆ R))) :
    (SgAt sg L G ⋆ (CanonSgAt c cl U n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))) m := by
  have h0 : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (nausparseR.At b ⋆ (OthU b ⋆ (HeapS ⋆ R)))))))))))) := sep_conv (by unfold UX; ac_rfl) h
  have h1 := CellsAt.owned_sep hcap' h0
  rw [hcap] at h1
  have h2 : m =⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (nausparseR.At b ⋆ (OthU b ⋆ (HeapS ⋆ R)))))))))))) :=
    sep_pure.2 ⟨hc0, sep_pure.2 ⟨hcb, h1⟩⟩
  have h3 : m =⋆ NausparseAt snSz sn ⋆ (VC L G ⋆ (DC L G ⋆
      (EC L G ⋆ (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R)))))))))) := by
    rw [nsAt_funU]
    exact sep_ex.2 ⟨b, sep_pure.2 ⟨hb1, sep_pure.2 ⟨hb2, sep_conv (by ac_rfl) h2⟩⟩⟩
  have h4 : m =⋆ (fun m => SgBounds sg L n G.neighbors.size ∧
      (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m) ⋆ ((CS c cl nde nv lens ⋆
      (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ CellsAt 4 cl.e ev G.neighbors.size))) ⋆
      (NausparseAt snSz sn ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R)))) :=
    sep_pure.2 ⟨hB, sep_conv (by ac_rfl) h3⟩
  rw [← sgAt_fun] at h4
  rw [← hUn] at h4 hBc
  have h5 : m =⋆ (fun m => ∃ nde : Int, ∃ nv : Int, ∃ lens : Nat → Int,
      ∃ vv : Nat → Int, ∃ dv : Nat → Int, ∃ ev : Nat → Int,
      CanonRowsI U n vv dv ev ∧ U.offsets.size = n + 1 ∧ SgBounds c cl n U.neighbors.size ∧
      (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
        CellsAt 4 cl.e ev U.neighbors.size))) m) ⋆
      (SgAt sg L G ⋆ (NausparseAt snSz sn ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (HeapS ⋆ R)))) :=
    sep_ex.2 ⟨nde, sep_ex.2 ⟨nv, sep_ex.2 ⟨lens, sep_ex.2 ⟨vv, sep_ex.2 ⟨dv, sep_ex.2 ⟨ev,
      sep_pure.2 ⟨hU, sep_pure.2 ⟨hUo, sep_pure.2 ⟨hBc, sep_conv (by ac_rfl) h4⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [← canon_fun] at h5
  exact sep_conv (by ac_rfl) h5

end Conv
end Track4.Sp.Fn.UpdatecanSg
