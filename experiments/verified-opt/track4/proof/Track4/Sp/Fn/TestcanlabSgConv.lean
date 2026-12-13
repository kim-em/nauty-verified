import Track4.Sp.Fn.TestcanlabSgInv

/-!
# `testcanlab_sg`: the contract's memory in the body's layout and back

`SgAt ⋆ CanonSgAt ⋆ lab ⋆ *samerows ⋆ NausparseAt ⋆ HeapS ⋆ R` as `TX` with the store opened,
`work1`'s block as `W` (owned bytes), `vmark1`'s marks and stamp as `MK`/`ST`, and
`Z = OthT b ⋆ (HeapS ⋆ R)`; and back (`close_post`), with the marks at the final stamp.

`work1`'s `DynBlock` is reclosed through `dyn_mk` (fresh block) or the closure `hW` that
`open_pre` returns (block kept), so a change of `DynBlock`'s pure part touches `dyn_mk` only.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sgAt_fun marks_fun)
open Track4.Sp.Fn.UpdatecanSg (CS canon_fun)

/-- nausparse.c's statics other than `work1`'s and `vmark1`'s blocks (and the pairs). -/
def OthT (b : NausparseF → Int) : Mem 64 → Prop :=
  MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ (DynBlock 4 (b .work2Sz) (b .work2) ⋆
    (HitsAt (b .work3Sz) (b .work3) ⋆ DynBlock16 4 (b .work4Sz) (b .work4)))

theorem othT_set1 (b : NausparseF → Int) (v w : Int) :
    OthT (setF (setF b .work1Sz v) .work1 w) = OthT b := by
  simp [OthT, setF]

theorem othT_set2 (b : NausparseF → Int) (v w : Int) :
    OthT (setF (setF b .vmark1Sz v) .vmark1 w) = OthT b := by
  simp [OthT, setF]

theorem nsAt_funT (snSz sn : Int) : NausparseAt snSz sn = fun m => ∃ b : NausparseF → Int,
    b .snworkSz = snSz ∧ b .snwork = sn ∧
    (MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ (DynBlock 4 (b .work1Sz) (b .work1) ⋆
      (nausparseR.At b ⋆ OthT b))) m := by
  funext m
  unfold NausparseAt OthT
  apply propext
  constructor <;> rintro ⟨b, h1, h2, h3⟩ <;> exact ⟨b, h1, h2, sep_conv (by ac_rfl) h3⟩

/-- A fresh `nauty_zalloc` block as a `DynBlock` (pointer `≥ 16`). -/
theorem dyn_mk {k : Nat} {cap p : Int} {m : Mem 64} (hc : 0 ≤ cap)
    (hb : cap.toNat = 0 ∨ (16 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))
    (h : Owned (k * cap.toNat) (BitVec.ofInt 64 p) m) : DynBlock k cap p m :=
  DynBlock.intro hc (hb.imp id fun h => ⟨by omega, h.2⟩) h

/-- A `DynBlock` opened: its facts, its bytes, and how to close it again. -/
theorem dyn_split {k : Nat} {cap p : Int} {Y : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k cap p ⋆ Y) :
    0 ≤ cap ∧ (cap.toNat ≠ 0 → 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47) ∧
      (∀ m, Owned (k * cap.toNat) (BitVec.ofInt 64 p) m → DynBlock k cap p m) ∧
      m =⋆ Owned (k * cap.toNat) (BitVec.ofInt 64 p) ⋆ Y := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  refine ⟨h1.cap_nonneg, fun hc => h1.bound hc, fun _ hm => ?_, ⟨m1, m2, hu, hd, h1.owned, h2⟩⟩
  unfold DynBlock at h1 ⊢
  exact ⟨h1.1, h1.2.1, hm⟩

section Conv
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (c : BitVec 64)
  (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat) (R : Mem 64 → Prop)

/-- The contract's memory, opened. -/
theorem open_pre {m : Mem 64} {X : Mem 64 → Prop} {snSz sn x0 : Int}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n}
    (hsz : Rw.neighbors.size = G.neighbors.size)
    (h : m =⋆ X ⋆ (SgAt sg L G ⋆ (CanonSgAt c cl Rw n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (cell 4 psr x0 ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R))))))) :
    ∃ (b : NausparseF → Int) (nde nv : Int) (lens vv dv ev : Nat → Int) (val : Int)
      (mk : Nat → Int),
      b .snworkSz = snSz ∧ b .snwork = sn ∧ 0 ≤ b .work1Sz ∧
      ((b .work1Sz).toNat ≠ 0 → 0 ≤ b .work1 ∧ b .work1 + 4 * (b .work1Sz).toNat ≤ 2 ^ 47) ∧
      (∀ m, Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)) m →
        DynBlock 4 (b .work1Sz) (b .work1) m) ∧
      1 ≤ val ∧ val ≤ 32000 ∧ (∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val) ∧
      0 ≤ b .vmark1Sz ∧
      ((b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47)) ∧
      CanonRowsI Rw n vv dv ev ∧ Rw.offsets.size = n + 1 ∧
      SgBounds c cl n G.neighbors.size ∧ SgBounds sg L n G.neighbors.size ∧
      m =⋆ X ⋆ TX G sg L c cl pl lab nde nv lens vv dv ev
        (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)))
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) (cell 2 vmark1ValA val)
        (cell 4 psr x0) b (OthT b ⋆ (HeapS ⋆ R)) := by
  have h1 : m =⋆ NausparseAt snSz sn ⋆ (CanonSgAt c cl Rw n ⋆ (X ⋆ (SgAt sg L G ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x0 ⋆ (HeapS ⋆ R)))))) := sep_conv (by ac_rfl) h
  rw [nsAt_funT] at h1
  obtain ⟨b, h1⟩ := sep_ex.1 h1
  obtain ⟨hb1, h1⟩ := sep_pure.1 h1
  obtain ⟨hb2, h1⟩ := sep_pure.1 h1
  rw [sep_assoc, marks_fun] at h1
  obtain ⟨val, h2⟩ := sep_ex.1 h1
  obtain ⟨mk, h2⟩ := sep_ex.1 h2
  obtain ⟨hv1, h2⟩ := sep_pure.1 h2
  obtain ⟨hv2, h2⟩ := sep_pure.1 h2
  obtain ⟨hmk, h2⟩ := sep_pure.1 h2
  obtain ⟨hc0', h2⟩ := sep_pure.1 h2
  obtain ⟨hcb', h2⟩ := sep_pure.1 h2
  have h2' : m =⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      ((cell 2 vmark1ValA val ⋆ CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆
      ((nausparseR.At b ⋆ OthT b) ⋆ (CanonSgAt c cl Rw n ⋆ (X ⋆ (SgAt sg L G ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x0 ⋆ (HeapS ⋆ R)))))))) :=
    sep_conv (by ac_rfl) h2
  obtain ⟨hc0, hcb, hW, h2''⟩ := dyn_split h2'
  have h3 : m =⋆ CanonSgAt c cl Rw n ⋆ (Owned (4 * (b .work1Sz).toNat) (BitVec.ofInt 64 (b .work1)) ⋆
      ((cell 2 vmark1ValA val ⋆ CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆
      ((nausparseR.At b ⋆ OthT b) ⋆ (X ⋆ (SgAt sg L G ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x0 ⋆ (HeapS ⋆ R)))))))) := sep_conv (by ac_rfl) h2''
  rw [canon_fun] at h3
  obtain ⟨nde, h3⟩ := sep_ex.1 h3
  obtain ⟨nv, h3⟩ := sep_ex.1 h3
  obtain ⟨lens, h3⟩ := sep_ex.1 h3
  obtain ⟨vv, h3⟩ := sep_ex.1 h3
  obtain ⟨dv, h3⟩ := sep_ex.1 h3
  obtain ⟨ev, h3⟩ := sep_ex.1 h3
  obtain ⟨hR, h3⟩ := sep_pure.1 h3
  obtain ⟨hRo, h3⟩ := sep_pure.1 h3
  obtain ⟨hBc, h3⟩ := sep_pure.1 h3
  rw [hsz] at h3 hBc
  have h4 : m =⋆ SgAt sg L G ⋆ ((CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      CellsAt 4 cl.e ev G.neighbors.size))) ⋆ (Owned (4 * (b .work1Sz).toNat)
      (BitVec.ofInt 64 (b .work1)) ⋆
      ((cell 2 vmark1ValA val ⋆ CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆
      ((nausparseR.At b ⋆ OthT b) ⋆ (X ⋆
      (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x0 ⋆ (HeapS ⋆ R)))))))) := sep_conv (by ac_rfl) h3
  rw [sgAt_fun] at h4
  obtain ⟨hB, h4⟩ := sep_pure.1 h4
  exact ⟨b, nde, nv, lens, vv, dv, ev, val, mk, hb1, hb2, hc0, hcb, hW, hv1, hv2, hmk, hc0', hcb',
    hR, hRo, hBc, hB, sep_conv (by unfold TX; ac_rfl) h4⟩

/-- Back to the contract's memory, the marks at the final stamp `sv`. -/
theorem close_post {m : Mem 64} {b : NausparseF → Int} {snSz sn x : Int}
    {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {nde nv : Int} {lens vv dv ev w mk : Nat → Int}
    {cap cap1 sv : Nat}
    (hb1 : b .snworkSz = snSz) (hb2 : b .snwork = sn)
    (hW : ∀ m, Owned (4 * cap1) (BitVec.ofInt 64 (b .work1)) m →
      DynBlock 4 (b .work1Sz) (b .work1) m) (hcap1 : 4 * cap1 ≤ 2 ^ 64)
    (hcap : cap = (b .vmark1Sz).toNat) (hv0 : 0 ≤ b .vmark1Sz)
    (hvb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hM : MkOk cap sv mk)
    (hB : SgBounds sg L n G.neighbors.size) (hBc : SgBounds c cl n G.neighbors.size)
    (hR : CanonRowsI Rw n vv dv ev) (hRo : Rw.offsets.size = n + 1)
    (hsz : Rw.neighbors.size = G.neighbors.size)
    (h : m =⋆ TX G sg L c cl pl lab nde nv lens vv dv ev
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1) (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap)
      (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x) b (OthT b ⋆ (HeapS ⋆ R))) :
    (SgAt sg L G ⋆ (CanonSgAt c cl Rw n ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      (cell 4 psr x ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))))) m := by
  subst hcap
  have h0 : m =⋆ CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1 ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      ((cell 2 vmark1ValA (sv : Int) ⋆
        CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆ (cell 4 psr x ⋆
      (nausparseR.At b ⋆ (OthT b ⋆ (HeapS ⋆ R)))))))))))))) := sep_conv (by unfold TX; ac_rfl) h
  have h1 := CellsAt.owned_sep hcap1 h0
  have h2 : m =⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
      ((cell 2 vmark1ValA (sv : Int) ⋆
        CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat) ⋆ (cell 4 psr x ⋆
      (nausparseR.At b ⋆ (OthT b ⋆ (HeapS ⋆ R)))))))))))))) :=
    sep_mono hW (fun _ h => h) h1
  have h2m : m =⋆ MarksAt vmark1ValA (b .vmark1Sz) (b .vmark1) ⋆ (DynBlock 4 (b .work1Sz) (b .work1) ⋆
      (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x ⋆
      (nausparseR.At b ⋆ (OthT b ⋆ (HeapS ⋆ R)))))))))))))) := by
    rw [marks_fun]
    refine sep_ex.2 ⟨sv, sep_ex.2 ⟨mk, sep_pure.2 ⟨by have := hM.sv1; omega, sep_pure.2
      ⟨by have := hM.sv2; omega, sep_pure.2 ⟨fun i hi => ?_, sep_pure.2 ⟨hv0,
        sep_pure.2 ⟨hvb, sep_conv (by ac_rfl) h2⟩⟩⟩⟩⟩⟩⟩
    have := hM.bnd i hi; constructor <;> omega
  have h3 : m =⋆ NausparseAt snSz sn ⋆ (VC L G ⋆ (DC L G ⋆
      (EC L G ⋆ (SgS sg L G ⋆ (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
      (CellsAt 4 cl.e ev G.neighbors.size ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x ⋆
      (HeapS ⋆ R))))))))))) := by
    rw [nsAt_funT]
    exact sep_ex.2 ⟨b, sep_pure.2 ⟨hb1, sep_pure.2 ⟨hb2, sep_conv (by ac_rfl) h2m⟩⟩⟩
  have h4 : m =⋆ (fun m => SgBounds sg L n G.neighbors.size ∧
      (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m) ⋆ ((CS c cl nde nv lens ⋆
      (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ CellsAt 4 cl.e ev G.neighbors.size))) ⋆
      (NausparseAt snSz sn ⋆ (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr x ⋆ (HeapS ⋆ R))))) :=
    sep_pure.2 ⟨hB, sep_conv (by ac_rfl) h3⟩
  rw [← sgAt_fun] at h4
  rw [← hsz] at h4 hBc
  have h5 : m =⋆ (fun m => ∃ nde : Int, ∃ nv : Int, ∃ lens : Nat → Int,
      ∃ vv : Nat → Int, ∃ dv : Nat → Int, ∃ ev : Nat → Int,
      CanonRowsI Rw n vv dv ev ∧ Rw.offsets.size = n + 1 ∧ SgBounds c cl n Rw.neighbors.size ∧
      (CS c cl nde nv lens ⋆ (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆
        CellsAt 4 cl.e ev Rw.neighbors.size))) m) ⋆
      (SgAt sg L G ⋆ (NausparseAt snSz sn ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
        (cell 4 psr x ⋆ (HeapS ⋆ R))))) :=
    sep_ex.2 ⟨nde, sep_ex.2 ⟨nv, sep_ex.2 ⟨lens, sep_ex.2 ⟨vv, sep_ex.2 ⟨dv, sep_ex.2 ⟨ev,
      sep_pure.2 ⟨hR, sep_pure.2 ⟨hRo, sep_pure.2 ⟨hBc, sep_conv (by ac_rfl) h4⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [← canon_fun] at h5
  exact sep_conv (by ac_rfl) h5

end Conv
end Track4.Sp.Fn.TestcanlabSg
