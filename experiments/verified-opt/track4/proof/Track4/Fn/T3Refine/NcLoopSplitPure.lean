import Track4.Fn.T3Refine.NcLoopCell

/-!
# The split branch of one nonsingleton cell: model terms and pure facts (K8)

`sc0`/`scR`/`plR`/`sS`: `ntCell`'s scan start, scan result, placement result and state in the
`bmin ≠ bmax` branch. `split_pure`: what the machine composition and the loop invariant need.
-/

namespace Track3.Refine.Nc

/-- The scan's start state. -/
def sc0 (s : St) (B : Nat → Int) (cell1 : Nat) : Scan :=
  { c1 := cell1, maxcell := -1, bucket := B, ptn := s.ptn, active := s.active,
    numcells := s.numcells, hint := s.hint, maxpos := s.maxpos, longcode := s.longcode }

/-- The scan's result. -/
def scR (P : TP) (s : St) (B : Nat → Int) (bmin bmax cell1 cell2 : Nat) : Scan :=
  scan P.level cell1 cell2 (bmax + 1 - bmin) bmin (sc0 s B cell1)

/-- The placement's result `(bucket, workperm)`. -/
def plR (P : TP) (s : St) (C B : Nat → Int) (bmin bmax cell1 cell2 : Nat) :
    (Nat → Int) × (Nat → Int) :=
  place C s.lab (cell2 + 1 - cell1) cell1 (scR P s B bmin bmax cell1 cell2).bucket s.workperm

/-- `ntCell`'s state in the split branch. -/
def sS (P : TP) (s : St) (C B : Nat → Int) (bmin bmax cell1 cell2 : Nat) : St :=
  { s with lab := copy (plR P s C B bmin bmax cell1 cell2).2 (cell2 + 1 - cell1) cell1 s.lab,
           ptn := (scR P s B bmin bmax cell1 cell2).ptn, count := C,
           bucket := (plR P s C B bmin bmax cell1 cell2).1,
           workperm := (plR P s C B bmin bmax cell1 cell2).2,
           active := actFix (scR P s B bmin bmax cell1 cell2).active cell1
             (scR P s B bmin bmax cell1 cell2).maxpos.toNat,
           numcells := (scR P s B bmin bmax cell1 cell2).numcells,
           hint := (scR P s B bmin bmax cell1 cell2).hint,
           maxpos := (scR P s B bmin bmax cell1 cell2).maxpos,
           longcode := (scR P s B bmin bmax cell1 cell2).longcode }

theorem split_pure (P : TP) (s : St) (C B : Nat → Int) (bmin bmax cell1 cell2 : Nat) (nx : Int)
    (hI : NcInv P s) (hn : P.n < 1073741824) (hlev : P.level < 2147483648)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hM : MemOK P.n s.count cell1 cell2 C B bmin bmax)
    (hC : ∀ i < P.n, I32 (C i)) (hB : ∀ i < P.n + 2, I32 (B i)) (hbb : bmin ≤ bmax)
    (hbn : bmax ≤ P.n + 1) :
    ScanInv P.n P.level C cell1 cell2 bmin bmax bmin (sc0 s B cell1) ∧
    ScanInv P.n P.level C cell1 cell2 bmin bmax (bmax + 1) (scR P s B bmin bmax cell1 cell2) ∧
    (scR P s B bmin bmax cell1 cell2).c1 = cell2 + 1 ∧
    (cell1 : Int) ≤ (scR P s B bmin bmax cell1 cell2).maxpos ∧
    (scR P s B bmin bmax cell1 cell2).maxpos ≤ cell2 ∧
    (∀ j < P.n, I32 ((scR P s B bmin bmax cell1 cell2).ptn j)) ∧
    (∀ p, cell1 ≤ p → p ≤ cell2 →
      0 ≤ (plR P s C B bmin bmax cell1 cell2).2 p ∧ (plR P s C B bmin bmax cell1 cell2).2 p < P.n) ∧
    NcInv P (cellSE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx) ∧
    (rlRE P (sS P s C B bmin bmax cell1 cell2) cell1 cell2 nx).2 < P.n := by
  have hSI0 : ScanInv P.n P.level C cell1 cell2 bmin bmax bmin (sc0 s B cell1) :=
    ScanInv.init (sc0 s B cell1) rfl rfl (fun v h1 h2 => hM.mult v h1 h2)
      (fun j h1 h2 => (hM.win j h1 h2).2.1) hI.last hI.lc (Nat.le_of_lt hc12)
  have hSI := scan_inv (bmax + 1 - bmin) bmin _ hSI0 (Nat.le_refl _) (by omega)
  have fin := hSI.final (Nat.le_of_lt hc12) (fun j h1 h2 => (hM.win j h1 h2).2.2)
  have hlv : I32 (P.level : Int) := ⟨by omega, by omega⟩
  have hsb := scan_bnd (P.n + 2) (by omega) hlv (bmax + 1 - bmin) bmin _ hSI0 (Nat.le_refl _) (by omega) hB hI.ptn
  have hpo := place_ok P.n C s.lab cell1 cell2 bmin bmax (scR P s B bmin bmax cell1 cell2).bucket
    (P.n + 2) (by omega) hc2 (fun j h1 h2 => (hM.win j h1 h2).2)
    (fun v h1 h2 h3 => hSI.start v h1 (by omega) h3) hI.lab (cell2 + 1 - cell1) cell1 _ _ rfl
    (Nat.le_refl _) (by omega) (PlaceInv.init _ _) hsb.1 hI.scr.workperm
  have hwp := hpo.1.final (fun p h1 h2 => hSI.cover p h1 (by rw [fin.1]; exact h2))
  have hrb := relinkE_bnd P.par (scR P s B bmin bmax cell1 cell2).ptn cell1 cell2 nx P.n P.n hnx hc2
    (by omega) (by simp only [TP.par_n]; omega) (cell2 + 1 - cell1) cell1 cell1 (upd C cell1 nx)
    (fun j hj => by simp only [upd]; split; exact hnx; exact hC j hj) (by omega)
  refine ⟨hSI0, hSI, fin.1, fin.2.1, fin.2.2, hsb.2, hwp, ⟨?_, hsb.2, hSI.last, ?_,
    ⟨hrb.1, hpo.2.1, hpo.2.2, ?_⟩, hSI.code⟩, hrb.2⟩
  · intro i hi
    simp only [cellSE, sS]
    rw [copy_eq]
    split
    · exact hwp i (by omega) (by omega)
    · exact hI.lab i hi
  · have := scan_nc P.level cell1 cell2 (bmax + 1 - bmin) bmin (sc0 s B cell1)
    have h0 := hI.nc
    simp only [cellSE, sS, scR, sc0] at this ⊢
    omega
  · have := hSI.code
    simp only [cellSE, sS, scR] at this ⊢
    omega

end Track3.Refine.Nc
