import Track4.Sp.Fn.RefineSg.NtLTDefs

/-!
# `NtTailSeg`: the model side (pure)

`lt_tail_eq`: `tail` (more than two fragments) as `replace` of the fragment loop from `big`;
`lt_fragNext`: one later fragment (`fragStep` when `k < last - 1`) as the run loop and its
post; `LFOk`: the model facts the fragment loop keeps.
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail big fragStep runStep fragLit replace
  fragLit_eq)
open NautyVerified.Spec.SortC (iterF)

set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- The state after `v2` is queued. -/
abbrev ltS2 {n : Nat} (σ : RefineSt n) (v2 v3 last : Nat) : RefineSt n := (ltS σ v3 last).push v2

theorem lt_tail_eq (level first last : Nat) (σ : RefineSt n) (v2 v3 : Nat) (h : last ≠ v3) :
    tail level first last false σ v2 v3 =
      replace first false
        (iterF (fragStep level last false) (last - v3)
          ((big first false (ltS2 σ v2 v3 last) v2 v3).1,
            (big first false (ltS2 σ v2 v3 last) v2 v3).2.1,
            (big first false (ltS2 σ v2 v3 last) v2 v3).2.2, v3 - 1)).1
        (iterF (fragStep level last false) (last - v3)
          ((big first false (ltS2 σ v2 v3 last) v2 v3).1,
            (big first false (ltS2 σ v2 v3 last) v2 v3).2.1,
            (big first false (ltS2 σ v2 v3 last) v2 v3).2.2, v3 - 1)).2.1 := by
  have hb : (last == v3) = false := by simp [h]
  unfold tail
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, fragLit_eq]
  rfl

/-- The fragment at `k + 1` before its run: `ptn[k]` closed, a cell, `k + 1` queued, hashed. -/
abbrev ltPre {n : Nat} (level : Nat) (s : RefineSt n) (k : Nat) : RefineSt n :=
  (({ s with ptn := s.ptn.set! k level, numcells := s.numcells + 1 }).push (k + 1)).hash
    s.hits[s.lab[k + 1]!]!

/-- The fragment from `l` after its run ended at `r.2`. -/
def ltPost {n : Nat} (l : Nat) (bp : Option Nat) (bs : Nat) (r : RefineSt n × Nat) :
    RefineSt n × Option Nat × Nat × Nat :=
  let s := { r.1 with cellend := r.1.cellend.set! l r.2 }
  if r.2 - l + 1 == 1 then ({ s with cellstart := s.cellstart.set! s.lab[l]! n }, bp, bs, r.2)
  else
    let s := { s with cellstart := s.cellstart.set! s.lab[l]! l }
    if r.2 - l + 1 > bs then (s, some (s.queue.size - 1), r.2 - l + 1, r.2)
    else (s, bp, bs, r.2)

theorem lt_fragStep (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat)
    (hk : ¬ k ≥ last - 1) :
    fragStep level last false (s, bp, bs, k) =
      .yield (ltPost (k + 1) bp bs
          (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
            (ltPre level s k, k + 1))) := by
  simp only [fragStep, ltPost, hk, ↓reduceIte, Bool.false_eq_true, Bool.not_false]
  rw [apply_ite (f := ForInStep.yield), apply_ite (f := ForInStep.yield)]
  rfl

theorem lt_frag_next (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat)
    (hk : ¬ k ≥ last - 1) (F : Nat) :
    iterF (fragStep level last false) (F + 1) (s, bp, bs, k) =
      iterF (fragStep level last false) F
        (ltPost (k + 1) bp bs
          (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
            (ltPre level s k, k + 1))) := by
  simp only [iterF]
  rw [lt_fragStep level last s bp bs k hk]

theorem lt_frag_done (level last : Nat) (st : RefineSt n × Option Nat × Nat × Nat)
    (h : st.2.2.2 ≥ last - 1) : ∀ F, iterF (fragStep level last false) F st = st
  | 0 => rfl
  | F + 1 => by
    obtain ⟨s, bp, bs, k⟩ := st
    simp only at h
    simp only [iterF, fragStep, h, ↓reduceIte]

/-- One step of the run loop. -/
theorem lt_run_stop (l w : Nat) (s : RefineSt n) (k F : Nat)
    (h : s.hits[s.lab[k + 1]!]! ≠ w) : iterF (runStep l w) (F + 1) (s, k) = (s, k) := by
  simp only [iterF, runStep, bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte]

theorem lt_run_go (l w : Nat) (s : RefineSt n) (k F : Nat)
    (h : s.hits[s.lab[k + 1]!]! = w) : iterF (runStep l w) (F + 1) (s, k) =
      iterF (runStep l w) F ({ s with cellstart := s.cellstart.set! s.lab[k + 1]! l }, k + 1) := by
  simp only [iterF, runStep, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- The model facts the fragment loop keeps (`L`, `H`: the sorted `lab`, the keys). -/
structure LFOk (n : Nat) (L H : Array Nat) (s : RefineSt n) : Prop where
  lab : s.lab = L
  hits : s.hits = H
  cs : s.cellstart.size = n
  ps : s.ptn.size = n
  code : s.longcode < 2 ^ 31
  qe : ∀ i < s.queue.size, s.queue[i]! < n

theorem LFOk.cellstart {L H : Array Nat} {s : RefineSt n} (h : LFOk n L H s) (cs : Array Nat)
    (hc : cs.size = n) : LFOk n L H { s with cellstart := cs } :=
  ⟨h.lab, h.hits, hc, h.ps, h.code, h.qe⟩

theorem LFOk.cellend {L H : Array Nat} {s : RefineSt n} (h : LFOk n L H s) (ce : Array Nat) :
    LFOk n L H { s with cellend := ce } :=
  ⟨h.lab, h.hits, h.cs, h.ps, h.code, h.qe⟩

theorem LFOk.pre {L H : Array Nat} {s : RefineSt n} (h : LFOk n L H s) (level k : Nat)
    (hk : k + 1 < n) : LFOk n L H (ltPre level s k) := by
  refine ⟨h.lab, h.hits, h.cs, by show (s.ptn.set! k level).size = n; simp [h.ps], Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide),
    fun i hi => ?_⟩
  simp only [RefineSt.hash, RefineSt.push, Array.size_push] at hi ⊢
  rw [push_getElem! _ _ _ (by omega)]
  split
  · omega
  · exact h.qe i (by omega)

/-- The run loop keeps everything but the cell starts (each set at a `lab` entry to `l`). -/
theorem lt_run_fields (l w : Nat) : ∀ (F : Nat) (s : RefineSt n) (k : Nat),
    ∃ cs, (iterF (runStep l w) F (s, k)).1 = { s with cellstart := cs } ∧
      cs.size = s.cellstart.size ∧ k ≤ (iterF (runStep l w) F (s, k)).2 ∧
      (iterF (runStep l w) F (s, k)).2 ≤ k + F
  | 0, s, k => ⟨s.cellstart, rfl, rfl, Nat.le_refl _, show k ≤ k + 0 by omega⟩
  | F + 1, s, k => by
    by_cases hc : s.hits[s.lab[k + 1]!]! = w
    · rw [lt_run_go l w s k F hc]
      obtain ⟨cs, h1, h2, h3, h4⟩ := lt_run_fields l w F
        { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } (k + 1)
      exact ⟨cs, h1, by rw [h2]; simp, by omega, by omega⟩
    · rw [lt_run_stop l w s k F hc]
      exact ⟨s.cellstart, rfl, rfl, Nat.le_refl _, by omega⟩

end Track4.Sp.Fn.RefineSg
