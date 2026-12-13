import Track4.Sp.Fn.RefineSg.NtLTPure

/-!
# `NtTailSeg`: what one later fragment keeps (pure)
-/

namespace Track4.Sp.Fn.RefineSg

open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (fragStep runStep)
open NautyVerified.Spec.SortC (iterF)

variable {n : Nat}

/-- The run loop's result from `ltPre`: fields kept, `k + 1 ≤ r ≤ last - 1`. -/
theorem lt_run_ok {L H : Array Nat} (level last : Nat) (s : RefineSt n) (k : Nat)
    (h : LFOk n L H s) (hk : k + 1 < last) (hl : last ≤ n) (w : Nat) :
    LFOk n L H (iterF (runStep (k + 1) w) (last - 1 - (k + 1)) (ltPre level s k, k + 1)).1 ∧
    (iterF (runStep (k + 1) w) (last - 1 - (k + 1)) (ltPre level s k, k + 1)).1.queue.size =
      s.queue.size + 1 ∧
    (iterF (runStep (k + 1) w) (last - 1 - (k + 1)) (ltPre level s k, k + 1)).1.numcells =
      s.numcells + 1 ∧
    k + 1 ≤ (iterF (runStep (k + 1) w) (last - 1 - (k + 1)) (ltPre level s k, k + 1)).2 ∧
    (iterF (runStep (k + 1) w) (last - 1 - (k + 1)) (ltPre level s k, k + 1)).2 ≤ last - 1 := by
  obtain ⟨cs, h1, h2, h3, h4⟩ := lt_run_fields (k + 1) w (last - 1 - (k + 1)) (ltPre level s k)
    (k + 1)
  have hpre := h.pre level k (by omega)
  rw [h1]
  refine ⟨hpre.cellstart cs (by rw [h2]; exact hpre.cs), ?_, rfl, h3, by omega⟩
  simp [ltPre, RefineSt.hash, RefineSt.push]

/-- `ltPost` keeps the fields; the new `bp` is queued and `bs ≤ n`. -/
theorem lt_post_ok {L H : Array Nat} {l : Nat} {bp : Option Nat} {bs : Nat}
    {R : RefineSt n × Nat} (h : LFOk n L H R.1) (hbp : ∀ p, bp = some p → p < R.1.queue.size)
    (hbs : bs ≤ n) (hR : l ≤ R.2) (hRn : R.2 < n) (hq : 0 < R.1.queue.size) :
    LFOk n L H (ltPost l bp bs R).1 ∧ (ltPost l bp bs R).1.queue.size = R.1.queue.size ∧
      (ltPost l bp bs R).1.numcells = R.1.numcells ∧ (ltPost l bp bs R).2.2.2 = R.2 ∧
      (∀ p, (ltPost l bp bs R).2.1 = some p → p < R.1.queue.size) ∧
      (ltPost l bp bs R).2.2.1 ≤ n := by
  have hce := h.cellend (R.1.cellend.set! l R.2)
  simp only [ltPost]
  split
  · exact ⟨hce.cellstart _ (by simp [h.cs]), rfl, rfl, rfl, hbp, hbs⟩
  · split
    · refine ⟨hce.cellstart _ (by simp [h.cs]), rfl, rfl, rfl, fun p hp => ?_, by show R.2 - l + 1 ≤ n; omega⟩
      simp only [Option.some.injEq] at hp
      subst hp
      show R.1.queue.size - 1 < R.1.queue.size
      omega
    · exact ⟨hce.cellstart _ (by simp [h.cs]), rfl, rfl, rfl, hbp, hbs⟩

end Track4.Sp.Fn.RefineSg
