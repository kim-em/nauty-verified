import NautyVerified.Proofs.Sparse.RefineSg.HexNtFrag
import NautyVerified.Proofs.Sparse.Refine.Count.Cell

/-!
# One touched cell of the nontrivial pass

`ntCell_rep`: the model's `ntCell` at a touched cell computes HexGraphIso's
`splitCounts level first false`, split as track 1 does (`splitCounts_split`, `finish_split`,
`tail`): the first run (`sameRun_eq`), the three-way insertion (`divScan_rep`), the
first two fragments installed (`install2`, `setRun_rep`), then either one push
(`pushSmaller`) or the extra fragments (`extra_rep`).
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty (IsCell)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph CellQueue perm_bound splitCounts)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep minima_eq splitCounts_split finish_split tail install2
  startsLit startsLit_eq restRes tail_rest firstRun_bounds)
open NautyVerified.Spec.SortC (iterF)

variable {n : Nat}

/-- One push of `pushSmaller`. -/
theorem pushSmaller_rep {P : Par} {s : St} {t : RefineSt n} {first v2 v3 : Nat} (hn : P.n = n) (hM : n ≤ 64 * P.m)
    (h : NRep P s t) (hf : first < n) (hv2 : v2 < n)
    (hQ : (if (decide (v2 - first ≤ v3 - v2) && !t.active.mem first) = true then t.push first else t.push v2).queue.size ≤ n) :
    ∃ s', pushSmaller P first v2 v3 s = some s' ∧
      NRep P s' (if (decide (v2 - first ≤ v3 - v2) && !t.active.mem first) = true then t.push first else t.push v2) ∧
      Keep s s' := by
  have hact : isElt s.active first = t.active.mem first := isElt_eq h.corr.active (by omega)
  unfold pushSmaller
  rw [hact]
  by_cases hD : v2 - first ≤ v3 - v2 ∧ t.active.mem first = false
  · have hD' : (decide (v2 - first ≤ v3 - v2) && !t.active.mem first) = true := by
      rw [hD.2]; simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]; exact hD.1
    rw [if_pos (by simpa using hD)]
    rw [if_pos hD'] at hQ ⊢
    obtain ⟨e1, e2⟩ := enqueue_rep h.corr hn hf (by simp [RefineSt.push] at hQ; omega)
    exact ⟨_, e1, ⟨e2, h.cst, h.hits⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have hD' : ¬ (decide (v2 - first ≤ v3 - v2) && !t.active.mem first) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; exact hD
    rw [if_neg (by simpa using hD)]
    rw [if_neg hD'] at hQ ⊢
    obtain ⟨e1, e2⟩ := enqueue_rep h.corr hn hv2 (by simp [RefineSt.push] at hQ; omega)
    exact ⟨_, e1, ⟨e2, h.cst, h.hits⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The cell starts, boundary and count of the first two fragments. -/
def ntInstall (P : Par) (v1 v2 v3 : Nat) (s : St) : St :=
  let s := if v2 = v1 + 1 then { s with cst := upd s.cst (s.lab v1).toNat P.n } else s
  let s := if v3 = v2 + 1 then { s with cst := upd s.cst (s.lab v2).toNat P.n }
    else { s with cst := setRun s.lab v2 v3 (v3 - v2) v2 s.cst }
  { s with numcells := i32 (s.numcells + 1), ptn := upd s.ptn (v2 - 1) P.level }

/-- `ntCell` after the three-way insertion. -/
def ntRest (P : Par) (v1 v2 v3 j : Nat) (s : St) : Option St :=
  if j = v2 then some s else
  let s := ntInstall P v1 v2 v3 s
  if j = v3 then pushSmaller P v1 v2 v3 s else extra P v1 v2 v3 j s

theorem ntCell_eq (P : Par) (v1 : Nat) (s : St) : ntCell P v1 s =
    let w1 := s.hits (s.lab v1).toNat
    let s := { s with longcode := mash s.longcode v1 }
    let v2 := sameRun P s.lab s.ptn s.hits w1 (P.n - v1) (v1 + 1)
    if s.ptn (v2 - 1) ≤ P.level then some s else
    let r := divScan P s.ptn s.hits (P.n - v2) v2 ⟨s.lab, v1, v2, v2, w1, infinity⟩
    ntRest P r.1.v1 r.1.v2 r.1.v3 r.2 { s with lab := r.1.lab, longcode := mash (mash s.longcode r.1.w1) r.1.v2 } := rfl

/-- The first two fragments installed. -/
theorem ntInstall_rep {P : Par} {s : St} {t : RefineSt n} {level first v2 v3 : Nat} (hn : P.n = n)
    (hn30 : n < 2 ^ 30) (hlev : P.level = (level : Int)) (h : NRep P s t) (hlb : ∀ i < n, t.lab[i]! < n)
    (hcs : t.cellstart.size = n) (hps : t.ptn.size = n) (h12 : first < v2) (h23 : v2 ≤ v3) (h3n : v3 ≤ n)
    (hv2n : v2 < n) (hnc : t.numcells ≤ 2 * n) :
    NRep P (ntInstall P first v2 v3 s) (install2 level first t v2 v3) ∧ Keep s (ntInstall P first v2 v3 s) ∧
      (ntInstall P first v2 v3 s).lab = s.lab := by
  have hfn : first < n := by omega
  have hl : ∀ i < n, (s.lab i).toNat = t.lab[i]! := fun i hi => by rw [h.corr.lab i hi, Int.toNat_natCast]
  have hPn : ((P.n : Nat) : Int) = ((n : Nat) : Int) := by rw [hn]
  -- the two cell-start updates
  have c1 : ∀ v < n, (if v2 = first + 1 then upd s.cst (s.lab first).toNat P.n else s.cst) v =
      ((if (v2 == first + 1) = true then t.cellstart.set! t.lab[first]! n else t.cellstart)[v]! : Int) := by
    by_cases hB : v2 = first + 1
    · rw [if_pos hB, if_pos (beq_iff_eq.mpr hB), hl first hfn, hPn]
      exact cst_set h.cst hcs (hlb first hfn) n
    · rw [if_neg hB, if_neg (fun e => hB (beq_iff_eq.mp e))]; exact h.cst
  have c1s : (if (v2 == first + 1) = true then t.cellstart.set! t.lab[first]! n else t.cellstart).size = n := by
    split <;> simp [hcs]
  have c2 : ∀ v < n,
      (if v3 = v2 + 1 then upd (if v2 = first + 1 then upd s.cst (s.lab first).toNat P.n else s.cst) (s.lab v2).toNat P.n
        else setRun s.lab v2 v3 (v3 - v2) v2 (if v2 = first + 1 then upd s.cst (s.lab first).toNat P.n else s.cst)) v =
      ((if (v3 == v2 + 1) = true then
          (if (v2 == first + 1) = true then t.cellstart.set! t.lab[first]! n else t.cellstart).set! t.lab[v2]! n
        else startsLit t.lab (if (v2 == first + 1) = true then t.cellstart.set! t.lab[first]! n else t.cellstart) v2 v3)[v]! : Int) := by
    by_cases hC : v3 = v2 + 1
    · rw [if_pos hC, if_pos (beq_iff_eq.mpr hC), hl v2 hv2n]
      have := cst_set c1 c1s (hlb v2 hv2n) n
      rwa [← hPn] at this
    · rw [if_neg hC, if_neg (fun e => hC (beq_iff_eq.mp e)), startsLit_eq]
      exact (setRun_rep h.corr.lab hlb v2 v3 h3n (v3 - v2) v2 _ _ (by omega) c1s c1).2
  have hce : (ntInstall P first v2 v3 s).cst =
      (if v3 = v2 + 1 then upd (if v2 = first + 1 then upd s.cst (s.lab first).toNat P.n else s.cst) (s.lab v2).toNat P.n
        else setRun s.lab v2 v3 (v3 - v2) v2 (if v2 = first + 1 then upd s.cst (s.lab first).toNat P.n else s.cst)) := by
    unfold ntInstall; dsimp only; split <;> split <;> rfl
  have hcst : ∀ v < n, (ntInstall P first v2 v3 s).cst v = ((install2 level first t v2 v3).cellstart[v]! : Int) := by
    rw [hce]; exact c2
  have hother : (ntInstall P first v2 v3 s).lab = s.lab ∧ (ntInstall P first v2 v3 s).ptn = upd s.ptn (v2 - 1) P.level ∧
      (ntInstall P first v2 v3 s).numcells = i32 (s.numcells + 1) ∧ Keep s (ntInstall P first v2 v3 s) ∧
      (ntInstall P first v2 v3 s).active = s.active ∧ (ntInstall P first v2 v3 s).act = s.act ∧
      (ntInstall P first v2 v3 s).nactive = s.nactive ∧ (ntInstall P first v2 v3 s).longcode = s.longcode := by
    unfold ntInstall; dsimp only
    split <;> split <;> exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hother
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcst, ?_⟩, o4, o1⟩
  · rw [o1]; exact h.corr.lab
  · rw [o2, hlev]; exact cst_set h.corr.ptn hps (x := v2 - 1) (by omega) level
  · rw [o5]; exact h.corr.active
  · rw [o7]; exact h.corr.nactive
  · rw [o6]; exact h.corr.queue
  · rw [o3, h.corr.numcells, i32_of (by omega) (by omega)]; push_cast; rfl
  · rw [o8]; exact h.corr.longcode
  · intro v hv; rw [o4.hits]; exact h.hits v hv

/-- One touched cell of the nontrivial pass. -/
theorem ntCell_rep {P : Par} {s : St} {level : Nat} {b : RefineSt n} {first : Nat}
    (hn : P.n = n) (hn30 : n < 2 ^ 30) (hM : n ≤ 64 * P.m) (hlev : P.level = (level : Int))
    (h : NRep P s b) (hp : b.lab.toList.Perm (List.range n)) (hcs : b.cellstart.size = n) (hps : b.ptn.size = n)
    (hqe : ∀ i < b.queue.size, b.queue[i]! < n)
    (hcell : IsCell b.ptn level first (b.cellend[first]! + 1 - first)) (hf : first < b.cellend[first]!)
    (hb : b.cellend[first]! < n) (hk : ∀ q, first ≤ q → q ≤ b.cellend[first]! → b.hits[b.lab[q]!]! ≤ n)
    (hnc : b.numcells ≤ 2 * n) (hQ : (splitCounts level first false b).queue.size ≤ n)
    (hN : (splitCounts level first false b).numcells ≤ 2 * n) :
    ∃ s', ntCell P first s = some s' ∧ NRep P s' (splitCounts level first false b) ∧ Keep s s' := by
  have hls : b.lab.size = n := by simpa using hp.length_eq
  have hlb : ∀ i < n, b.lab[i]! < n := fun i hi => perm_bound hp hi
  rw [splitCounts_split] at hQ hN ⊢
  generalize he : b.cellend[first]! = e at hcell hf hb hk hQ hN ⊢
  have hin : ∀ q, first ≤ q → q < e → b.ptn[q]! > level := fun q h1 h2 => hcell.2.2.1 q h1 (by omega)
  have hend : b.ptn[e]! ≤ level := by
    have := hcell.2.2.2; rwa [show first + (e + 1 - first) - 1 = e by omega] at this
  have hfn : first < n := by omega
  have hw1 : s.hits (s.lab first).toNat = (b.hits[b.lab[first]!]! : Int) := by
    rw [h.corr.lab first hfn, Int.toNat_natCast, h.hits _ (hlb _ hfn)]
  rw [ntCell_eq]
  simp only [hw1]
  have hsr := sameRun_eq (P := P) (lab := s.lab) (ptn := s.ptn) (hits := s.hits) hn hlev h.corr.lab hlb
    h.corr.ptn h.hits hb hf hin hend
  rw [hsr]
  obtain ⟨fr1, fr2, fr3⟩ := firstRun_bounds b.lab b.hits (first := first) (last := e + 1) (by omega)
  generalize hfr : Hex.GraphIso.Nauty.Sparse.CountSort.firstRun b.lab b.hits first (e + 1) = fr at fr1 fr2 fr3 hQ hN ⊢
  have hC1 : NRep P { s with longcode := mash s.longcode (first : Int) } (b.hash first) :=
    ⟨{ h.corr with longcode := (by simp only [RefineSt.hash]; rw [h.corr.longcode, mash_nat]) }, h.cst, h.hits⟩
  by_cases hfl : fr = e + 1
  · subst hfl
    rw [if_pos (by rw [show e + 1 - 1 = e by omega, h.corr.ptn _ hb, hlev]; omega)]
    simp only [BEq.rfl, ↓reduceIte]
    exact ⟨_, rfl, hC1, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [if_neg (by rw [h.corr.ptn _ (by omega), hlev]; have := hin (fr - 1) (by omega) (by omega); omega)]
    rw [if_neg (show ¬ ((fr == e + 1) = true) by simpa using hfl)] at hQ hN ⊢
    have hk2 : ∀ q, first ≤ q → q ≤ e → b.hits[b.lab[q]!]! < n + 2 := fun q h1 h2 => by
      have := hk q h1 h2; omega
    have hD0 : DRel n first b.lab ⟨s.lab, first, fr, fr, (b.hits[b.lab[first]!]! : Int), infinity⟩
        (b.hits[b.lab[first]!]!, fr, n + 2, fr, b.lab) fr :=
      ⟨h.corr.lab, hls, fun _ _ => rfl, rfl, rfl, rfl, rfl, by simp [cw], fr1, Nat.le_refl _, Nat.le_refl _,
        hk2 first (Nat.le_refl _) (by omega), Nat.le_refl _, hlb⟩
    obtain ⟨D', d1, d2⟩ := divScan_rep (P := P) (ptn := s.ptn) (hits := s.hits) hn30 hlev h.corr.ptn h.hits hlb hb
      hin hend hk2 (P.n - fr) fr _ _ (by omega) (by omega) (by omega) hD0
    rw [← minima_eq] at d2
    rw [d1]
    simp only
    generalize Hex.GraphIso.Nauty.Sparse.CountSort.minima b.lab b.hits (n + 2) first (e + 1) fr = M at d2 hQ hN ⊢
    obtain ⟨w1, v2, w2, v3, L⟩ := M
    obtain ⟨dl, ds, -, dv1, dv2, dv3, dw1, -, o12, o23, o3j, -, -, dbd⟩ := d2
    simp only at dl ds dv1 dv2 dv3 dw1 o12 o23 o3j dbd hQ hN ⊢
    rw [dv1, dv2, dv3, dw1]
    rw [finish_split] at hQ hN ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ hN ⊢
    have hC2 : NRep P { s with lab := D'.lab, longcode := mash (mash (mash s.longcode (first : Int)) (w1 : Int)) (v2 : Int) }
        ((({ b.hash first with lab := L } : RefineSt n).hash w1).hash v2) :=
      ⟨⟨dl, h.corr.ptn, h.corr.active, h.corr.nactive, h.corr.queue, h.corr.numcells,
        by simp only [RefineSt.hash]; rw [h.corr.longcode, mash_nat, mash_nat, mash_nat]⟩, h.cst, h.hits⟩
    have hK2 : Keep s { s with lab := D'.lab, longcode := mash (mash (mash s.longcode (first : Int)) (w1 : Int)) (v2 : Int) } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold ntRest
    by_cases hj : e + 1 = v2
    · rw [if_pos hj, if_pos (show (e + 1 == v2) = true by simpa using hj)]
      exact ⟨_, rfl, hC2, hK2⟩
    · rw [if_neg hj]
      rw [if_neg (show ¬ (e + 1 == v2) = true by simpa using hj)] at hQ hN ⊢
      have hv2n : v2 < n := by omega
      obtain ⟨i1, i2, i3⟩ := ntInstall_rep (level := level) (first := first) (v2 := v2) (v3 := v3) hn hn30 hlev hC2 dbd hcs hps (by omega) o23 (by omega) hv2n
        hnc
      have hf2 := NautyVerified.Proofs.Sparse.Refine.Count.install2_fields level first
        ((({ b.hash first with lab := L } : RefineSt n).hash w1).hash v2) v2 v3
      simp only
      unfold tail at hQ hN ⊢
      by_cases hj3 : e + 1 = v3
      · rw [if_pos hj3]
        rw [if_pos (show (e + 1 == v3) = true by simpa using hj3)] at hQ hN ⊢
        obtain ⟨s', g1, g2, g3⟩ := pushSmaller_rep (first := first) (v2 := v2) (v3 := v3) hn hM i1 hfn hv2n hQ
        exact ⟨s', g1, g2, hK2.trans (i2.trans g3)⟩
      · rw [if_neg hj3]
        rw [if_neg (show ¬ (e + 1 == v3) = true by simpa using hj3)] at hQ hN ⊢
        have htr := tail_rest level first (e + 1) false
          (install2 level first ((({ b.hash first with lab := L } : RefineSt n).hash w1).hash v2) v2 v3) v2 v3 hj3
        unfold tail at htr
        rw [if_neg (show ¬ (e + 1 == v3) = true by simpa using hj3)] at htr
        rw [htr] at hQ hN ⊢
        obtain ⟨s', g1, g2, g3⟩ := extra_rep (level := level) (first := first) (v2 := v2) (v3 := v3) (last := e + 1) hn hn30 hM hlev (by omega) o23 (by omega) (by omega) i1
          (by rw [hf2.1]; exact ds) (by rw [hf2.1]; exact dbd) (by rw [hf2.2.2.2.1]; exact hcs)
          (by rw [hf2.2.2.2.2.1]; exact hps) (by rw [hf2.2.2.1]; exact hqe) hQ hN
        exact ⟨s', g1, g2, hK2.trans (i2.trans g3)⟩

end NautyVerified.Sparse.RefineSg
