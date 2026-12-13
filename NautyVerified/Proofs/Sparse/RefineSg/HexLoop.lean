import NautyVerified.Proofs.Sparse.RefineSg.HexNtStep
import NautyVerified.Proofs.Sparse.RefineSg.HexStarts

/-!
# The main loop and `run`

`step_rep`: one splitter (`step_triv` or `step_nt`) from a state whose `hits` are the
model's (`withHits`). `loop_rep`: by induction on HexGraphIso's iteration count, the
model's `mainLoop` computes `iterF (loopStep ..)`; at each step HexGraphIso's state takes
the model's `HITS` (`withHits`, the same state up to scratch: `loop_same`).
`runHexPos`: `RunHex` with `0 < n` (`Dom` needs it; at `n = 0`, `run` fails).
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell bcount)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph perm_bound perm_injective)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Proofs.Sparse.Refine (loopStep Same loop_same)

variable {n : Nat}

theorem Corr.same {P : Par} {s : St} {a b : RefineSt n} (hc : Corr P s a) (h : Same a b) : Corr P s b :=
  ⟨by rw [← h.lab]; exact hc.lab, by rw [← h.ptn]; exact hc.ptn, by rw [← h.active]; exact hc.active,
   by rw [← h.queue]; exact hc.nactive, by rw [← h.queue]; exact hc.queue,
   by rw [← h.numcells]; exact hc.numcells, by rw [← h.longcode]; exact hc.longcode⟩

/-- HexGraphIso's state with the model's `HITS`. -/
def withHits (s : St) (t : RefineSt n) : RefineSt n :=
  { t with hits := Array.ofFn (n := n) fun i => (s.hits i.1).toNat }

theorem withHits_same (s : St) (t : RefineSt n) : Same (withHits s t) t := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem withHits_valid {level : Nat} (s : St) {t : RefineSt n} (hV : t.Valid level) :
    (withHits s t).Valid level :=
  ⟨hV.lab, hV.size, hV.closed, hV.index,
    ⟨hV.scratch.starts_size, hV.scratch.ends_size, by simp [withHits, RefineSt.toScratch],
      hV.scratch.marks_size, hV.scratch.vmarks_size, hV.scratch.marks_le, hV.scratch.vmarks_le⟩,
    hV.queue⟩

theorem withHits_rep {P : Par} {s : St} (hn : P.n = n) (hscr : ScrOk P s) (t : RefineSt n) :
    HitsRep s (withHits s t) := by
  intro v hv
  have h0 := (hscr.hits v (by omega)).1
  simp only [withHits]
  rw [getElem!_pos _ v (by simpa using hv), Array.getElem_ofFn]
  show s.hits v = ((s.hits v).toNat : Int)
  rw [Int.toNat_of_nonneg h0]

/-- The selected state of a nontrivial splitter is within the cell budget. -/
theorem nt_budget {G : Hex.SparseGraph n} {level : Nat} {b : RefineSt n} (hV : b.Valid level)
    (hbud : b.numcells + n ≤ 2 * n + bcount b.ptn level n) (hne : 0 < b.queue.size)
    (htr : ¬ b.ptn[b.queue[RefineSt.position level b]!]! ≤ level) :
    (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b).numcells + n ≤
      2 * n + bcount (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b).ptn level n := by
  have hp : RefineSt.position level b < b.queue.size := RefineSt.position_lt level b hne
  have hsel : RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b =
      Hex.GraphIso.Nauty.Sparse.splitNontrivial (.ofGraph G) level b.queue[RefineSt.position level b]!
        (removed (RefineSt.position level b) b) := by
    unfold RefineSt.selected removed
    simp only [RefineSt.hash, htr, ↓reduceIte]
  have hR := removed_valid hV hp
  have hqc := hV.queue_cell hp
  have hS := (hR.nontrivial G _ _ (by simpa [removed, RefineSt.hash] using hqc.2.1)
    (by
      have := hqc.2.2
      simpa [removed, RefineSt.hash] using (by omega : b.queue[RefineSt.position level b]! +
        (b.cellend[b.queue[RefineSt.position level b]!]! + 1 - b.queue[RefineSt.position level b]!) ≤ n))).2
  rw [hsel]
  exact (step_budget hS (by simpa [removed, RefineSt.hash] using hbud)).1

/-- One splitter, from a state holding the model's `HITS`. -/
theorem step_rep {P : Par} {G : Hex.SparseGraph n} {level : Nat} {s : St} {b : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (hv2 : n ≤ P.vm2sz)
    (hc : Corr P s b) (hcs : CstRep s b) (hh : HitsRep s b) (hscr : ScrOk P s) (hV : b.Valid level)
    (hbud : b.numcells + n ≤ 2 * n + bcount b.ptn level n) (hne : 0 < b.queue.size) :
    ∃ s', step P s = some s' ∧
      Corr P s' (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b) ∧
      CstRep s' (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b) ∧ ScrOk P s' ∧
      (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b).numcells + n ≤
        2 * n + bcount (RefineSt.selected (.ofGraph G) level (RefineSt.position level b) b).ptn level n := by
  by_cases htr : b.ptn[b.queue[RefineSt.position level b]!]! ≤ level
  · obtain ⟨s', h1, h2, h3⟩ := step_triv hG hlev hn30 hM hv1 hv2 hc hcs hscr hV hbud hne htr
    exact ⟨s', h1, h2.corr, h2.cst, h3, h2.bud⟩
  · obtain ⟨s', h1, h2, h3⟩ := step_nt hG hlev hn30 hM hv1 ⟨hc, hcs, hh⟩ hscr hV hbud hne htr
    exact ⟨s', h1, h2.corr, h2.cst, h3, nt_budget hV hbud hne htr⟩

theorem stop_iff {P : Par} {s : St} {t : RefineSt n} (hn : P.n = n) (hc : Corr P s t) :
    (t.queue.isEmpty || decide (t.numcells ≥ n)) = true ↔ ¬ (s.nactive > 0 ∧ s.numcells < P.n) := by
  simp only [Bool.or_eq_true, Array.isEmpty, decide_eq_true_eq, hc.nactive, hc.numcells, hn]
  omega

/-- The model's main loop computes HexGraphIso's, `F` splitters with fuel above `F`. -/
theorem loop_rep {P : Par} {G : Hex.SparseGraph n} {level : Nat}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (hv2 : n ≤ P.vm2sz) :
    ∀ (F f : Nat) (s : St) (t : RefineSt n), F < f → Corr P s t → CstRep s t → ScrOk P s →
      t.Valid level → t.numcells + n ≤ 2 * n + bcount t.ptn level n →
      ((iterF (loopStep (.ofGraph G) level) F t).queue.isEmpty = true ∨
        n ≤ (iterF (loopStep (.ofGraph G) level) F t).numcells) →
      ∃ s', mainLoop P f s = some s' ∧ Corr P s' (iterF (loopStep (.ofGraph G) level) F t) ∧
        ScrOk P s' ∧ (iterF (loopStep (.ofGraph G) level) F t).Valid level ∧
        (iterF (loopStep (.ofGraph G) level) F t).numcells + n ≤
          2 * n + bcount (iterF (loopStep (.ofGraph G) level) F t).ptn level n := by
  have hn := hG.size
  intro F
  induction F with
  | zero =>
    intro f s t hf hc hcs hscr hV hbud hsat
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [iterF] at hsat ⊢
    have hstop := (stop_iff hn hc).mp (by
      rcases hsat with h | h
      · simp [h]
      · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inr h)
    exact ⟨s, by simp only [mainLoop, hstop, ite_false], hc, hscr, hV, hbud⟩
  | succ F ih =>
    intro f s t hf hc hcs hscr hV hbud hsat
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hstop : (t.queue.isEmpty || decide (t.numcells ≥ n)) = true
    · have he : iterF (loopStep (.ofGraph G) level) (F + 1) t = t := by
        simp only [iterF, loopStep, hstop, ite_true]
      rw [he] at hsat ⊢
      exact ⟨s, by simp only [mainLoop, (stop_iff hn hc).mp hstop, ite_false], hc, hscr, hV, hbud⟩
    · have hcond : s.nactive > 0 ∧ s.numcells < P.n :=
        Classical.byContradiction fun h => hstop ((stop_iff hn hc).mpr h)
      have hne : 0 < t.queue.size := by rw [← hc.nactive]; exact hcond.1
      let t' := withHits s t
      have hV' : t'.Valid level := withHits_valid s hV
      have he : iterF (loopStep (.ofGraph G) level) (F + 1) t' =
          iterF (loopStep (.ofGraph G) level) F
            (RefineSt.selected (.ofGraph G) level (RefineSt.position level t') t') := by
        have hstop' : ¬ (t'.queue.isEmpty || decide (t'.numcells ≥ n)) = true := hstop
        simp only [iterF, loopStep, hstop', Bool.false_eq_true, ite_false]
      have hL := (loop_same G level (F + 1) t' t hV' hV (withHits_same s t)).2.2
      rw [he] at hL
      obtain ⟨s1, hs1, hc1, hcs1, hscr1, hb1⟩ :=
        step_rep hG hlev hn30 hM hv1 hv2 (b := t') (hc.same (withHits_same s t).symm) hcs (withHits_rep hn hscr t) hscr hV' hbud hne
      have hV1 := RefineSt.Valid.selected G level _ t' hV' (RefineSt.position_lt level t' hne)
      obtain ⟨s', hm, hc2, hscr2, hV2, hb2⟩ := ih f s1 _ (by omega) hc1 hcs1 hscr1 hV1 hb1
        (by rw [hL.queue, hL.numcells]; exact hsat)
      refine ⟨s', ?_, hc2.same hL, hscr2, ?_, ?_⟩
      · simp only [mainLoop, hcond, and_self, ite_true, hs1, hm]
      · exact (loop_same G level (F + 1) t' t hV' hV (withHits_same s t)).2.1
      · rw [← hL.numcells, ← hL.ptn]; exact hb2

/-- `RunHex` with `0 < n`. -/
def RunHexPos : Prop :=
  ∀ {n : Nat} {G : Hex.SparseGraph n} {level : Nat} {t : RefineSt n} {P : Par} {s : St}, 0 < n →
    GraphRep P G → P.level = (level : Int) → level < 2 ^ 31 → n < 2 ^ 30 →
    n ≤ 64 * P.m → 64 * P.m < 2 ^ 31 → n ≤ P.vm1sz → n ≤ P.vm2sz →
    t.Valid level → t.numcells + n ≤ 2 * n + bcount t.ptn level n → t.longcode < 2 ^ 31 →
    (let fin := iterF (loopStep (.ofGraph G) level) n t
     fin.queue.isEmpty = true ∨ n ≤ fin.numcells) →
    Corr P s t → ScrOk P s → (P.init = false → CstRep s t) →
    let fin := iterF (loopStep (.ofGraph G) level) n t
    ∃ s', run P s = some s' ∧
      Corr P s' { fin with longcode := Hex.GraphIso.Nauty.mash fin.longcode fin.numcells } ∧
      ScrOk P s' ∧ fin.Valid level ∧ fin.numcells + n ≤ 2 * n + bcount fin.ptn level n

/-- From the state after the `CELLSTART` scan: the main loop and the final `MASH`. -/
theorem fin_rep {P : Par} {G : Hex.SparseGraph n} {level : Nat} {s0 : St} {t : RefineSt n}
    (hG : GraphRep P G) (hlev : P.level = (level : Int)) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m)
    (hv1 : n ≤ P.vm1sz) (hv2 : n ≤ P.vm2sz) (hV : t.Valid level)
    (hbud : t.numcells + n ≤ 2 * n + bcount t.ptn level n)
    (hsat : (iterF (loopStep (.ofGraph G) level) n t).queue.isEmpty = true ∨
      n ≤ (iterF (loopStep (.ofGraph G) level) n t).numcells)
    (hc : Corr P s0 t) (hcs : CstRep s0 t) (hscr : ScrOk P s0) :
    let fin := iterF (loopStep (.ofGraph G) level) n t
    ∃ s', (mainLoop P (s0.nactive + P.n + 1) s0).map
        (fun s => { s with longcode := mash s.longcode s.numcells }) = some s' ∧
      Corr P s' { fin with longcode := Hex.GraphIso.Nauty.mash fin.longcode fin.numcells } ∧
      ScrOk P s' ∧ fin.Valid level ∧ fin.numcells + n ≤ 2 * n + bcount fin.ptn level n := by
  have hn := hG.size
  obtain ⟨s', hm, hc', hscr', hV', hb'⟩ :=
    loop_rep hG hlev hn30 hM hv1 hv2 n (s0.nactive + P.n + 1) s0 t (by omega) hc hcs hscr hV hbud hsat
  refine ⟨{ s' with longcode := mash s'.longcode s'.numcells }, by rw [hm]; rfl, ⟨hc'.lab, hc'.ptn, hc'.active, hc'.nactive, hc'.queue, hc'.numcells, ?_⟩,
    ⟨hscr'.mv1, hscr'.mv2, hscr'.vm1, hscr'.vm2, hscr'.hits⟩, hV', hb'⟩
  show mash s'.longcode s'.numcells = _
  rw [hc'.longcode, hc'.numcells, mash_nat]

theorem runHexPos : RunHexPos := by
  intro n G level t P s hn0 hG hlev _ hn30 hM hm hv1 hv2 hV hbud hlc hsat hc hscr hcs
  have hn := hG.size
  have hD : Dom P s := {
    n_pos := by omega
    n_le := by omega
    m_lt := hm
    last := by
      rw [hn, hc.ptn (n - 1) (by omega), hlev]
      exact_mod_cast hV.closed
    lab := fun i hi => by
      rw [hn] at hi
      rw [hc.lab i hi, hn]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast perm_bound hV.lab hi⟩
    lab_inj := fun i hi j hj he => by
      rw [hn] at hi hj
      rw [hc.lab i hi, hc.lab j hj] at he
      exact perm_injective hV.lab hi hj (by exact_mod_cast he)
    rows := fun x hx => by
      rw [hn] at hx
      obtain ⟨hpv, hpd, hE⟩ := row_edges hG hx
      have h1 := G.offset_le (i := x + 1) (by omega)
      have h2 := G.offset_mono (i := x) (j := x + 1) (by omega) (by omega)
      have h3 := hG.elen
      refine ⟨?_, fun p hp => ?_⟩
      · rw [hpv, hpd]; simp only [Graph.ofGraph]; omega
      · rw [hpd] at hp
        obtain ⟨e1, e2⟩ := hE ((Graph.ofGraph G).offsets[x]! + p) (by omega) (by omega)
        rw [hpv, e1, hn]
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast e2⟩
    cst := fun hi i hi' => by
      rw [hn] at hi'
      rw [hcs hi i hi', hn]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast hV.index.vertex_le hV.size hV.closed hV.lab hi'⟩
    vm1sz := by omega
    vm2sz := by omega
    mv1 := hscr.mv1
    mv2 := hscr.mv2
    nactive := by rw [hc.nactive, hn]; exact queue_size_le hV
    act := fun i hi => by
      rw [hc.nactive] at hi
      rw [hc.queue i hi, hn]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast queue_lt hV i hi⟩
    longcode := by rw [hc.longcode]; exact hlc }
  unfold run
  rw [if_pos hD]
  cases hi : P.init
  · exact fin_rep hG hlev hn30 hM hv1 hv2 hV hbud hsat hc (hcs hi) hscr
  · exact fin_rep hG hlev hn30 hM hv1 hv2 hV hbud hsat
      ⟨hc.lab, hc.ptn, hc.active, hc.nactive, hc.queue, hc.numcells, hc.longcode⟩
      (starts_rep hV hn hlev hc.lab hc.ptn s.cst)
      ⟨hscr.mv1, hscr.mv2, hscr.vm1, hscr.vm2, hscr.hits⟩

end NautyVerified.Sparse.RefineSg
