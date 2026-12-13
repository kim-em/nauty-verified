import NautyVerified.Proofs.Sparse.RefineSg.HexNtPass
import NautyVerified.Proofs.Sparse.RefineSg.HexTrivStep

/-!
# One nontrivial splitter

`afterPick_nt`: after the splitter is taken off the queue, the model's nontrivial branch of
`step` computes HexGraphIso's `splitNontrivial` (`splitNontrivial_eq`: the count phase,
then the fold of `splitCounts` over the sorted touched cells). `step_nt`: a nontrivial
splitter's `step` is HexGraphIso's `selected`.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CellQueue perm_bound sortCells splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial (Fold countPhase countState countRaw splitNontrivial_eq
  countState_valid)

variable {n : Nat}

/-- The nontrivial branch of `step`, after the removal, is `splitNontrivial`. -/
theorem afterPick_nt {P : Par} {G : Hex.SparseGraph n} {level split : Nat} {s : St} {R : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (h : NRep P s R) (hscr : ScrOk P s) (hV : R.Valid level)
    (hbud : R.numcells + n ≤ 2 * n + bcount R.ptn level n)
    (hcell : IsCell R.ptn level split (R.cellend[split]! + 1 - split)) (hb : R.cellend[split]! < n) :
    ∃ s', afterPick P split false s = some s' ∧
      NRep P s' (Hex.GraphIso.Nauty.Sparse.splitNontrivial (.ofGraph G) level split R) ∧ ScrOk P s' := by
  have hn := hG.size
  have f1 := resetMarks_fresh P.vm1sz s.vm1 s.mv1 hscr.mv1 hscr.vm1
  generalize hr1 : resetMarks P.vm1sz s.vm1 s.mv1 = r1 at f1
  obtain ⟨vm1, mv1⟩ := r1
  simp only at f1
  unfold afterPick
  simp only [hr1, Bool.false_eq_true, ↓reduceIte]
  have hhb : ∀ v < n, R.hits[v]! < 2 ^ 31 := fun v hv => by
    have := hscr.hits v (by omega); rw [h.hits v hv] at this; omega
  obtain ⟨vm1', hcl', hits', e1, e2, e3, e4⟩ := countPhase_rep hG hn30 hlev hV hcell hb
    ({ s with vm1 := vm1, mv1 := mv1 } : St) ⟨h.corr.lab, h.corr.ptn, h.cst⟩ h.hits hhb
    (fun k hk => (f1.2.2 k (by omega)).2)
  rw [e1]
  simp only
  rw [splitNontrivial_eq]
  generalize hT : (countPhase (.ofGraph G) R split).2.2 = T at e2 e3 ⊢
  have hlen : (sortCells T).toList.length = T.size := by
    rw [(Hex.GraphIso.Nauty.Sparse.sortCells_perm T).length_eq]; simp
  have hsz : (sortCells T).size = T.size := by simpa using hlen
  obtain ⟨-, hhcl⟩ := of_vals (SortRep.shellsort_cells hcl' T.size T
    (vals_of (fun i hi => by have := e2.hcl i hi; rwa [hT] at this)))
  have hlen0 := hcell.1
  have hsp : split + (R.cellend[split]! + 1 - split) ≤ n := by omega
  have hF := Fold.initial G hV split _ hcell hsp
  rw [hT] at hF
  have hs0 := countState_valid G hV split _ hcell hsp
  have hI : NRep P { s with vm1 := vm1', mv1 := mv1, hcl := shellsort hcl' T.size, hits := hits', longcode := mash s.longcode (T.size : Int) }
      (countState (.ofGraph G) R split) := by
    refine ⟨⟨h.corr.lab, h.corr.ptn, h.corr.active, h.corr.nactive, h.corr.queue, h.corr.numcells, ?_⟩, h.cst, ?_⟩
    · simp only [countState, countRaw, RefineSt.hash]; rw [h.corr.longcode, mash_nat, hT, hsz]
    · intro v hv; rw [e2.hits v hv]; rfl
  have hbud0 : (countState (.ofGraph G) R split).numcells + n ≤
      2 * n + bcount (countState (.ofGraph G) R split).ptn level n := hbud
  obtain ⟨s', d1, d2, d3⟩ := divide_nt (len := R.cellend[split]! + 1 - split) hn hn30 hM hlev (by omega) hs0
    hbud0 (sortCells T).toList T.size 0 T.size _ _ hI hF (fun j hj => by rw [Nat.zero_add]; exact hhcl j (by omega))
    (by omega) (by omega)
  refine ⟨s', ?_, d2, ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · exact d1
  · rw [d3.mv1]; exact ⟨f1.1, f1.2.1⟩
  · rw [d3.mv2]; exact hscr.mv2
  · rw [d3.vm1, d3.mv1]; dsimp only; have := f1.2.2 i hi
    rcases e4 i with h | h <;> simp only at h <;> rw [h] <;> omega
  · rw [d3.vm2, d3.mv2]; exact hscr.vm2 i hi
  · rw [d3.hits]; dsimp only
    rw [hn] at hi
    have h2 := e2.hits i hi; dsimp only at h2; rw [h2]
    exact ⟨Int.natCast_nonneg _, by have := e2.hb i hi; omega⟩

/-- A nontrivial splitter: `step` is HexGraphIso's `selected` at `position`. -/
theorem step_nt {P : Par} {G : Hex.SparseGraph n} {level : Nat} {s : St} {b : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (h : NRep P s b) (hscr : ScrOk P s) (hV : b.Valid level)
    (hbud : b.numcells + n ≤ 2 * n + bcount b.ptn level n) (hne : 0 < b.queue.size)
    (htr : ¬ b.ptn[b.queue[RefineSt.position level b]!]! ≤ level) :
    ∃ s', step P s = some s' ∧
      NRep P s' (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b) ∧ ScrOk P s' := by
  have hp : RefineSt.position level b < b.queue.size := RefineSt.position_lt level b hne
  obtain ⟨p1, p2, ⟨A, p3⟩, p4⟩ := pick_rep h.corr (queue_lt hV) hlev hne (pos := RefineSt.position level b) rfl
  have hsel : RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b =
      Hex.GraphIso.Nauty.Sparse.splitNontrivial (.ofGraph G) level b.queue[RefineSt.position level b]!
        (removed (RefineSt.position level b) b) := by
    unfold RefineSt.selected removed
    simp only [RefineSt.hash, htr, ↓reduceIte]
  rw [step_eq, p1, p2, decide_eq_false htr, hsel]
  rw [p3] at p4 ⊢
  have hR := removed_valid hV hp
  have hqc := hV.queue_cell hp
  exact afterPick_nt hG hlev hn30 hM hv1 ⟨p4, h.cst, h.hits⟩ ⟨hscr.mv1, hscr.mv2, hscr.vm1, hscr.vm2, hscr.hits⟩ hR
    (by simpa [removed, RefineSt.hash] using hbud) (by simpa [removed, RefineSt.hash] using hqc.2.1)
    (by simpa [removed, RefineSt.hash] using hqc.2.2.2)

end NautyVerified.Sparse.RefineSg
