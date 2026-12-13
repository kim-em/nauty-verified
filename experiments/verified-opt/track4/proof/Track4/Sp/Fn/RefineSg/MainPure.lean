import Track4.Sp.Fn.RefineSg.Iface
import NautyVerified.Proofs.Sparse.Refine.Count.Model
import NautyVerified.Proofs.Sparse.Refine.Trivial.Model
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Model

/-!
# `refine_sg`'s assembly: the model facts

* `rm_pass_lc`: a pass (`splitSingleton`, `splitNontrivial`) leaves a `MASH` result as the code
  (every write to `longcode` in a pass is a `hash`, and each pass hashes at least once);
* `rm_withScrX_valid`/`rm_withScrX_same` (Clight `withScr_valid`/`withScr_same`);
* `rm_trivial`/`rm_nontrivial`: one turn of the main loop on the state the C holds (`preSplit`,
  then the pass on the scratch the C finds) is `Same` as HexGraphIso's `selected`, `Valid`, and
  keeps the budget and the code bound (`StI`).
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph splitSingleton splitNontrivial splitCounts)
open NautyVerified.Spec.SortC (iterF)
open NautyVerified.Proofs.Sparse.Refine (Same)

set_option linter.unusedSimpArgs false

theorem rm_mash_lt (l i : Nat) : mash l i < 32768 := by
  unfold mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- A property every step keeps holds after `iterF`. -/
theorem rm_iterF_inv {σ : Type} (Pr : σ → Prop) (body : σ → ForInStep σ)
    (h : ∀ x, Pr x → Pr (body x).value) : ∀ (f : Nat) (x : σ), Pr x → Pr (iterF body f x)
  | 0, _, hx => hx
  | f + 1, x, hx => by
    have hb := h x hx
    simp only [iterF]
    revert hb
    cases body x with
    | done y => exact fun hy => hy
    | yield y => exact fun hy => rm_iterF_inv Pr body h f y hy

/-- A property every element keeps holds after a fold. -/
theorem rm_foldl_inv {α σ : Type} (Pr : σ → Prop) (g : σ → α → σ) (h : ∀ x a, Pr x → Pr (g x a)) :
    ∀ (l : List α) (x : σ), Pr x → Pr (l.foldl g x)
  | [], _, hx => hx
  | a :: l, x, hx => rm_foldl_inv Pr g h l (g x a) (h x a hx)

section Code
variable {n : Nat}

theorem rm_runStep_lc (l w3 : Nat) (x : RefineSt n × Nat) :
    (NautyVerified.Proofs.Sparse.Refine.Count.runStep l w3 x).value.1.longcode = x.1.longcode := by
  unfold NautyVerified.Proofs.Sparse.Refine.Count.runStep
  split <;> rfl

theorem rm_runIter_lc (l w3 : Nat) (f : Nat) (y : RefineSt n × Nat) :
    (iterF (NautyVerified.Proofs.Sparse.Refine.Count.runStep l w3) f y).1.longcode =
      y.1.longcode :=
  rm_iterF_inv (fun z : RefineSt n × Nat => z.1.longcode = y.1.longcode) _
    (fun z hz => by rw [rm_runStep_lc]; exact hz) f y rfl

theorem rm_fragStep_lc (level last : Nat) (d : Bool) (x : RefineSt n × Option Nat × Nat × Nat)
    (hx : x.1.longcode < 32768) :
    (NautyVerified.Proofs.Sparse.Refine.Count.fragStep level last d x).value.1.longcode < 32768 := by
  obtain ⟨s, bp, bs, k⟩ := x
  unfold NautyVerified.Proofs.Sparse.Refine.Count.fragStep
  dsimp only
  split
  · exact hx
  · cases d <;> (repeat' split) <;>
      simp only [ForInStep.value, rm_runIter_lc, RefineSt.push, RefineSt.hash, rm_mash_lt,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;>
      exact hx

open NautyVerified.Proofs.Sparse.Refine.Count in
theorem rm_tail_lc (level first last : Nat) (d : Bool) (s : RefineSt n) (v2 v3 : Nat)
    (hs : s.longcode < 32768) : (tail level first last d s v2 v3).longcode < 32768 := by
  unfold tail
  split
  · split <;> exact hs
  · dsimp only
    rw [fragLit_eq]
    generalize hb : big first d _ v2 v3 = b
    have hb1 : b.1.longcode < 32768 := by
      rw [← hb]; unfold big
      cases d <;> split <;> simp only [RefineSt.push, RefineSt.hash, rm_mash_lt, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> exact hs
    have hr := rm_iterF_inv (fun x : RefineSt n × Option Nat × Nat × Nat => x.1.longcode < 32768)
      (fragStep level last d) (fun x hx => rm_fragStep_lc level last d x hx) (last - v3)
      (b.1, b.2.1, b.2.2, v3 - 1) hb1
    generalize iterF (fragStep level last d) (last - v3) (b.1, b.2.1, b.2.2, v3 - 1) = r at hr ⊢
    obtain ⟨r1, r2, r3⟩ := r
    unfold replace
    dsimp only at hr ⊢
    cases r2 with
    | none => exact hr
    | some pos =>
      dsimp only [Id.run]
      split
      · split
        · exact rm_mash_lt _ _
        · exact hr
      · exact hr

open NautyVerified.Proofs.Sparse.Refine.Count in
theorem rm_splitCounts_lc (level first : Nat) (d : Bool) (s : RefineSt n) :
    (splitCounts level first d s).longcode < 32768 := by
  rw [splitCounts_split]
  split
  · exact rm_mash_lt _ _
  · dsimp only
    rw [finish_split]
    split
    · exact rm_mash_lt _ _
    · exact rm_tail_lc _ _ _ _ _ _ _ (rm_mash_lt _ _)

theorem rm_nontrivial_lc (g : Graph n) (level split : Nat) (s : RefineSt n) :
    (splitNontrivial g level split s).longcode < 32768 := by
  rw [NautyVerified.Proofs.Sparse.Refine.Nontrivial.splitNontrivial_eq]
  exact rm_foldl_inv (fun t : RefineSt n => t.longcode < 32768) _
    (fun t a _ => rm_splitCounts_lc level a false t) _ _ (rm_mash_lt _ _)

theorem rm_cellT_lc (level stamp first : Nat) (s : RefineSt n) :
    (NautyVerified.Proofs.Sparse.Refine.Trivial.cellT level stamp first s).longcode < 32768 := by
  unfold NautyVerified.Proofs.Sparse.Refine.Trivial.cellT
  dsimp only [Id.run]
  (repeat' split) <;> exact rm_mash_lt _ _

theorem rm_singleton_lc (g : Graph n) (level split : Nat) (s : RefineSt n) :
    (splitSingleton g level split s).longcode < 32768 := by
  rw [NautyVerified.Proofs.Sparse.Refine.Trivial.splitSingleton_eq]
  exact rm_foldl_inv (fun t : RefineSt n => t.longcode < 32768) _
    (fun t a _ => rm_cellT_lc level _ a t) _ _ (rm_mash_lt _ _)

end Code

/-! ## The scratch the C finds -/

section Turn
variable {n : Nat}

theorem rm_rep0_get {i : Nat} (hi : i < n) : (Array.replicate n 0)[i]! = 0 := by
  rw [getElem!_pos (Array.replicate n 0) i (by simpa using hi)]; simp

theorem rm_withScrX_valid {level : Nat} {t : RefineSt n} (h : t.Valid level) (w3 : Nat → Int) :
    (withScrX t w3).Valid level :=
  ⟨h.lab, h.size, h.closed, h.index,
    ⟨h.scratch.starts_size, h.scratch.ends_size, by simp [withScrX, RefineSt.toScratch],
      by simp [withScrX, RefineSt.toScratch], by simp [withScrX, RefineSt.toScratch],
      fun i hi => by simp [withScrX, RefineSt.toScratch, rm_rep0_get hi],
      fun i hi => by simp [withScrX, RefineSt.toScratch, rm_rep0_get hi]⟩, h.queue⟩

theorem rm_withScrX_same (t : RefineSt n) (w3 : Nat → Int) : Same t (withScrX t w3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Choosing the same position in two admissible states that are `Same` (Clight
`selected_same`). -/
theorem rm_selected_same (G : Hex.SparseGraph n) (level : Nat) {a b : RefineSt n}
    (ha : a.Valid level) (hb : b.Valid level) (h : Same a b) {pos : Nat}
    (hp : pos < a.queue.size) :
    Same (RefineSt.selected (.ofGraph G) level pos a) (RefineSt.selected (.ofGraph G) level pos b) :=
  NautyVerified.Proofs.Sparse.Refine.Same.of_equiv
    (h.equiv.selected G G (Hex.GraphIso.Perm.id n) (by intro u v; simp) ha hb _ hp)
    (h.equiv.selected_lab G ha hb h.lab.symm _ hp).symm

theorem rm_iterF_stop {g : Graph n} {level : Nat} {t : RefineSt n}
    (h : (t.queue.isEmpty || decide (t.numcells ≥ n)) = true) :
    ∀ F, iterF (NautyVerified.Proofs.Sparse.Refine.loopStep g level) F t = t
  | 0 => rfl
  | F + 1 => by simp only [iterF, NautyVerified.Proofs.Sparse.Refine.loopStep, h, ite_true]

theorem rm_iterF_go {g : Graph n} {level : Nat} {t : RefineSt n} (F : Nat)
    (h : (t.queue.isEmpty || decide (t.numcells ≥ n)) = false) :
    iterF (NautyVerified.Proofs.Sparse.Refine.loopStep g level) (F + 1) t =
      iterF (NautyVerified.Proofs.Sparse.Refine.loopStep g level) F
        (RefineSt.selected g level (RefineSt.position level t) t) := by
  simp only [iterF, NautyVerified.Proofs.Sparse.Refine.loopStep, h, Bool.false_eq_true, ite_false]

theorem rm_nodup_len : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, l, _, hb => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hb x (by simp)) (by omega)
  | n + 1, l, h, hb => by
    have ih := rm_nodup_len n (l.erase n) (h.erase n) fun x hx => by
      rw [h.mem_erase_iff] at hx
      have := hb x hx.2; omega
    rw [List.length_erase] at ih
    split at ih <;> omega

theorem rm_qle {level : Nat} {s : RefineSt n} (h : s.Valid level) : s.queue.size ≤ n := by
  have := rm_nodup_len n s.queue.toList h.queue.set.nodup fun x hx => h.queue.set.bound hx
  simpa using this

end Turn

/-! ## One turn of the main loop -/

/-- The state after the trivial pass, on the scratch the C finds. -/
abbrev trivR (P : RP) (st : RefineSt P.n) (w3 : Nat → Int) : RefineSt P.n :=
  splitSingleton P.g P.level st.queue[RefineSt.position P.level st]!
    (withScrX (preSplit (RefineSt.position P.level st) st) w3)

/-- The state after the nontrivial pass, on the scratch the C finds. -/
abbrev ntR (P : RP) (st : RefineSt P.n) (w3 : Nat → Int) : RefineSt P.n :=
  splitNontrivial P.g P.level st.queue[RefineSt.position P.level st]!
    (withScrX (preSplit (RefineSt.position P.level st) st) w3)

theorem rm_sti_of {P : RP} {s r : RefineSt P.n} (hs : StI P s) (hv : r.Valid P.level)
    (hst : RefineSt.Step P.level s r) (hc : r.longcode < 32768) : StI P r := by
  have hc' := hst.cuts.count
  have hb := hs.budget
  exact ⟨hv, by omega, by omega, rm_qle hv⟩

theorem rm_turn_t {P : RP} {st : RefineSt P.n} (hsti : StI P st) (hq : 0 < st.queue.size)
    (w3 : Nat → Int)
    (hs : st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level) :
    StI P (trivR P st w3) ∧
      Same (RefineSt.selected P.g P.level (RefineSt.position P.level st) st) (trivR P st w3) := by
  have hv := hsti.valid
  have hp := RefineSt.position_lt P.level st hq
  have hcell := hv.queue_cell hp
  have hva : (withScrX (preSplit (RefineSt.position P.level st) st) w3).Valid P.level :=
    rm_withScrX_valid ((hv.remove hp).hash st.queue[RefineSt.position P.level st]!) w3
  have hst := hva.singleton P.G _ hcell.1
  have hsti' : StI P (withScrX (preSplit (RefineSt.position P.level st) st) w3) :=
    ⟨hva, hsti.budget, Nat.lt_trans (rm_mash_lt _ _) (by decide), rm_qle hva⟩
  refine ⟨rm_sti_of hsti' hst.1 hst.2 (rm_singleton_lc _ _ _ _), ?_⟩
  have h := rm_selected_same P.G P.level hv (rm_withScrX_valid hv w3) (rm_withScrX_same st w3) hp
  have heq : RefineSt.selected P.g P.level (RefineSt.position P.level st) (withScrX st w3) =
      trivR P st w3 := by
    unfold RefineSt.selected
    simp only [withScrX, RefineSt.hash, hs, ite_true]
    rfl
  exact heq ▸ h

theorem rm_turn_n {P : RP} {st : RefineSt P.n} (hsti : StI P st) (hq : 0 < st.queue.size)
    (w3 : Nat → Int)
    (hs : P.level < st.ptn[st.queue[RefineSt.position P.level st]!]!) :
    StI P (ntR P st w3) ∧
      Same (RefineSt.selected P.g P.level (RefineSt.position P.level st) st) (ntR P st w3) := by
  have hv := hsti.valid
  have hp := RefineSt.position_lt P.level st hq
  have hcell := hv.queue_cell hp
  have hva : (withScrX (preSplit (RefineSt.position P.level st) st) w3).Valid P.level :=
    rm_withScrX_valid ((hv.remove hp).hash st.queue[RefineSt.position P.level st]!) w3
  have hst := hva.nontrivial P.G _ _ hcell.2.1 (by have := hcell.2.2; omega)
  have hsti' : StI P (withScrX (preSplit (RefineSt.position P.level st) st) w3) :=
    ⟨hva, hsti.budget, Nat.lt_trans (rm_mash_lt _ _) (by decide), rm_qle hva⟩
  refine ⟨rm_sti_of hsti' hst.1 hst.2 (rm_nontrivial_lc _ _ _ _), ?_⟩
  have h := rm_selected_same P.G P.level hv (rm_withScrX_valid hv w3) (rm_withScrX_same st w3) hp
  have heq : RefineSt.selected P.g P.level (RefineSt.position P.level st) (withScrX st w3) =
      ntR P st w3 := by
    unfold RefineSt.selected
    simp only [withScrX, RefineSt.hash, Nat.not_le.mpr hs, ite_false]
    rfl
  exact heq ▸ h

end Track4.Sp.Fn.RefineSg
