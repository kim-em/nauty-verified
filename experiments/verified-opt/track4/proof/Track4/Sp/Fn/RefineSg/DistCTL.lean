import Track4.Sp.Fn.RefineSg.DistCTE1
import Track4.Sp.Fn.RefineSg.DistCTF
import Track4.Sp.Fn.RefineSg.DistCTG
import Track4.Sp.Fn.RefineSg.DistCTI

/-!
# `TailSeg`, part L: the run loop and the fragment loop (1411-1473), by induction
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (fragStep runStep)
open NautyVerified.Spec.SortC (iterF)

set_option linter.unusedSimpArgs false

section Pure
variable {n : Nat}

theorem dt_post_fields (l : Nat) (bp : Option Nat) (bs : Nat) (r : RefineSt n × Nat) :
    (dtPost l bp bs r).2.2.2 = r.2 ∧ (dtPost l bp bs r).1.queue = r.1.queue ∧
      (dtPost l bp bs r).1.lab = r.1.lab ∧ (dtPost l bp bs r).1.hits = r.1.hits ∧
      (dtPost l bp bs r).1.ptn = r.1.ptn ∧
      (dtPost l bp bs r).1.cellstart.size = r.1.cellstart.size ∧
      (((dtPost l bp bs r).2.1 = bp ∧ (dtPost l bp bs r).2.2.1 = bs) ∨
        ((dtPost l bp bs r).2.1 = some (r.1.queue.size - 1) ∧
          (dtPost l bp bs r).2.2.1 = r.2 - l + 1)) := by
  unfold dtPost
  split
  · simp
  · split <;> simp

/-- The model facts kept by one fragment. -/
theorem dt_FI_step {L H : Array Nat} (level last : Nat) (s : RefineSt n) (bp : Option Nat)
    (bs k : Nat) (hI : FI n L H (s, bp, bs, k)) (hk : k + 1 < last) (hln : last ≤ n) :
    FI n L H (dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (dtPre level s k, k + 1))) := by
  obtain ⟨cs, h1, h2, h3, h4⟩ := dt_run_fields (k + 1) s.hits[s.lab[k + 1]!]! (last - 1 - (k + 1))
    (dtPre level s k) (k + 1)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := dt_post_fields (k + 1) bp bs
    (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1)) (dtPre level s k, k + 1))
  have hI1 := hI.lab; have hI2 := hI.hits; have hI3 := hI.cs; have hI4 := hI.ps
  have hI5 := hI.qe; have hI6 := hI.bp; have hI7 := hI.bs
  simp only at hI1 hI2 hI3 hI4 hI5 hI6 hI7
  rw [h1] at p2 p3 p4 p5 p6 p7
  have hq : (dtPre level s k).queue = s.queue.push (k + 1) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p3]; exact hI1
  · rw [p4]; exact hI2
  · rw [p6, h2]; exact hI3
  · rw [p5]; show (s.ptn.set! k level).size = n; simp [hI4]
  · intro i hi
    rw [p2, hq] at hi ⊢
    simp only [Array.size_push] at hi
    rw [push_get! _ _ _ hi]
    split
    · exact hI5 i (by assumption)
    · omega
  · intro p hp
    rw [p2, hq, Array.size_push]
    rcases p7 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1] at hp; have := hI6 p hp; omega
    · rw [e1] at hp
      simp only [Option.some.injEq] at hp
      rw [← hp]; simp only [hq, Array.size_push]; omega
  · rcases p7 with ⟨-, e2⟩ | ⟨-, e2⟩
    · rw [e2]; exact hI7
    · rw [e2]; omega

/-- The queue grows by one in a fragment. -/
theorem dt_step_q (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat) :
    (dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (dtPre level s k, k + 1))).1.queue.size = s.queue.size + 1 := by
  obtain ⟨cs, h1, -, -, -⟩ := dt_run_fields (k + 1) s.hits[s.lab[k + 1]!]! (last - 1 - (k + 1))
    (dtPre level s k) (k + 1)
  obtain ⟨-, p2, -⟩ := dt_post_fields (k + 1) bp bs
    (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1)) (dtPre level s k, k + 1))
  rw [p2, h1]
  show (s.queue.push (k + 1)).size = _
  simp

theorem dt_step_k (level last : Nat) (s : RefineSt n) (bp : Option Nat) (bs k : Nat) :
    k + 1 ≤ (dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (dtPre level s k, k + 1))).2.2.2 ∧
    (dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (dtPre level s k, k + 1))).2.2.2 ≤ max (k + 1) (last - 1) := by
  obtain ⟨cs, -, -, h3, h4⟩ := dt_run_fields (k + 1) s.hits[s.lab[k + 1]!]! (last - 1 - (k + 1))
    (dtPre level s k) (k + 1)
  obtain ⟨p1, -⟩ := dt_post_fields (k + 1) bp bs
    (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1)) (dtPre level s k, k + 1))
  rw [p1]; omega

end Pure

section
variable [WellFormedLayout refineSgProg]

/-- **The run loop** from 1452 at `k` (fuel `F = last - 1 - k`). -/
theorem dt_run (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l w : Nat)
    (hF : Fixed t P) (hln : last ≤ P.n) (hw : w ≤ P.n) :
    ∀ (F k : Nat) (s : RefineSt P.n) (V : BV) (m : MachineData),
      k + F = last - 1 → k + 1 < last → l ≤ k →
      (∀ q < P.n, s.lab[q]! < P.n) → (∀ v < P.n, s.hits[v]! ≤ P.n) →
      s.cellstart.size = P.n →
      DtRH t P first last bp bs l w k s V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1457 1555) ∧ ∃ V',
          DtRE t P first last bp bs l (iterF (runStep l w) F (s, k)).2
            (iterF (runStep l w) F (s, k)).1 V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 1452⟩ := by
  intro F
  induction F with
  | zero => intro k s V m h1 h2; omega
  | succ F ih =>
    intro k s V m hkF hk hl hlab hh hcs hR
    have hl1 : s.lab[k + 1]! < P.n := hlab _ (by omega)
    refine eventually_trans _ _ _ _ (dt_1452 t P first last bp bs l w k s V m hF hR hk hln hl
      hl1 hcs hw (hh _ hl1)) ?_
    rintro ⟨m1, pc1⟩ (⟨hpc, hne, V1, hE⟩ | ⟨hpc, heq, hend, V1, hE⟩ | ⟨hpc, heq, hmore, V1, hR1⟩)
    · obtain rfl : pc1 = _ := hpc
      rw [dt_run_stop l w s k F hne]
      exact .done _ ⟨rfl, V1, hE⟩
    · obtain rfl : pc1 = _ := hpc
      rw [dt_run_go l w s k F heq, show F = 0 by omega]
      exact .done _ ⟨rfl, V1, hE⟩
    · obtain rfl : pc1 = _ := hpc
      rw [dt_run_go l w s k F heq]
      exact ih (k + 1) _ V1 m1 (by omega) (by omega) (by omega) hlab hh (by simp [hcs]) hR1

/-- The machine-side facts kept by the fragment loop. -/
structure LI (n : Nat) (L H : Array Nat) (st : RefineSt n × Option Nat × Nat × Nat) : Prop where
  fi : FI n L H st
  labLt : ∀ q < n, L[q]! < n
  hitsLe : ∀ v < n, H[v]! ≤ n

/-- **One fragment** from the head 1411 to the latch 1470. -/
theorem dt_frag (t : MachineData) (P : RP) (first last : Nat) (L H : Array Nat)
    (s : RefineSt P.n) (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : DtFH t P first last (s, bp, bs, k) V m) (hk : k < last - 1) (hln : last ≤ P.n)
    (hI : LI P.n L H (s, bp, bs, k)) (hqn : s.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1470 1555) ∧ ∃ V',
        FJ t P first last (dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
          (last - 1 - (k + 1)) (dtPre P.level s k, k + 1))) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1411⟩ := by
  have hlab : ∀ q < P.n, s.lab[q]! < P.n := by rw [hI.fi.lab]; exact hI.labLt
  have hh : ∀ v < P.n, s.hits[v]! ≤ P.n := by rw [hI.fi.hits]; exact hI.hitsLe
  have hcs : s.cellstart.size = P.n := hI.fi.cs
  have hps : s.ptn.size = P.n := hI.fi.ps
  have hbs : bs ≤ P.n := hI.fi.bs
  have hl1 : s.lab[k + 1]! < P.n := hlab _ (by omega)
  refine eventually_trans _ _ _ _ (dt_1411 t P first last s bp bs k V m hF hH (by omega) hln hps hqn) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc1, V1, hG⟩
  obtain rfl : pc1 = _ := hpc1
  refine eventually_trans _ _ _ _ (dt_1423 t P first last s bp bs k V1 m1 hF hG (by omega) hln hqn) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hJ⟩
  obtain rfl : pc2 = _ := hpc2
  refine eventually_trans _ _ _ _ (dt_1434 t P first last s bp bs k V2 m2 hF hJ (by omega) hln hqn
    hl1) ?_
  have hq0 : 0 < (dtPre P.level s k).queue.size := by simp [RefineSt.push, RefineSt.hash]
  rintro ⟨m3, pc3⟩ (⟨hpc3, hmore, V3, hR⟩ | ⟨hpc3, hone, V3, hS⟩)
  · obtain rfl : pc3 = _ := hpc3
    refine eventually_trans _ _ _ _ (dt_run t P first last bp bs (k + 1) s.hits[s.lab[k + 1]!]! hF
      hln (hh _ hl1) (last - 1 - (k + 1)) (k + 1) (dtPre P.level s k) V3 m3 (by omega) (by omega)
      (Nat.le_refl _) hlab hh hcs hR) ?_
    rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hE⟩
    obtain rfl : pc4 = _ := hpc4
    obtain ⟨cs, h1, h2, h3, h4⟩ := dt_run_fields (k + 1) s.hits[s.lab[k + 1]!]!
      (last - 1 - (k + 1)) (dtPre P.level s k) (k + 1)
    generalize hr : iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
      (dtPre P.level s k, k + 1) = r at hE h1 h2 h3 h4 ⊢
    obtain ⟨r1, r2⟩ := r
    simp only at hE h1 h2 h3 h4 ⊢
    subst h1
    have hq1 : 0 < ({ dtPre P.level s k with cellstart := cs } : RefineSt P.n).queue.size := hq0
    refine eventually_trans _ _ _ _ (dt_1457 t P first last bp bs (k + 1) r2 _ V4 m4 hF hE h3
      (by omega) hl1 (by rw [h2]; exact hcs) hbs hq1) ?_
    rintro ⟨m5, pc5⟩ (⟨hpc5, heq, V5, hS⟩ | ⟨hpc5, hlt, V5, hJ5⟩)
    · obtain rfl : pc5 = _ := hpc5
      subst heq
      refine eventually_trans _ _ _ _ (dt_1507 t P first last bp bs (k + 1) _ V5 m5 hF hS hl1
        (by rw [h2]; exact hcs)) ?_
      rintro ⟨m6, pc6⟩ ⟨hpc6, V6, hJ6⟩
      obtain rfl : pc6 = _ := hpc6
      exact .done _ ⟨rfl, V6, hJ6⟩
    · obtain rfl : pc5 = _ := hpc5
      exact .done _ ⟨rfl, V5, hJ5⟩
  · obtain rfl : pc3 = _ := hpc3
    refine eventually_trans _ _ _ _ (dt_1507 t P first last bp bs (k + 1) _ V3 m3 hF hS hl1
      hcs) ?_
    rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hJ4⟩
    obtain rfl : pc4 = _ := hpc4
    rw [show last - 1 - (k + 1) = 0 by omega]
    exact .done _ ⟨rfl, V4, hJ4⟩

/-- **The fragment loop** from the head 1411 (fuel `F ≥ last - 1 - k`) to the exit 1474. -/
theorem dt_loop (t : MachineData) (P : RP) (first last : Nat) (L H : Array Nat) (hF : Fixed t P)
    (hln : last ≤ P.n) :
    ∀ (F : Nat) (st : RefineSt P.n × Option Nat × Nat × Nat) (V : BV) (m : MachineData),
      last - 1 - st.2.2.2 ≤ F → st.2.2.2 < last - 1 → LI P.n L H st →
      (iterF (fragStep P.level last true) F st).1.queue.size ≤ P.n →
      DtFH t P first last st V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1474 1555) ∧ ∃ V',
          DtFX t P first last (iterF (fragStep P.level last true) F st).1
            (iterF (fragStep P.level last true) F st).2.1 V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 1411⟩ := by
  intro F
  induction F with
  | zero => intro st V m h1 h2; omega
  | succ F ih =>
    rintro ⟨s, bp, bs, k⟩ V m hF1 hk hI hfin hH
    simp only at hF1 hk
    rw [dt_frag_next P.level last s bp bs k (by omega) F] at hfin ⊢
    have hmono := dt_frag_qmono P.level last F (dtPost (k + 1) bp bs
      (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
        (dtPre P.level s k, k + 1)))
    rw [dt_step_q] at hmono
    have hqn : s.queue.size < P.n := by omega
    refine eventually_trans _ _ _ _ (dt_frag t P first last L H s bp bs k V m hF hH hk hln hI hqn) ?_
    rintro ⟨m1, pc1⟩ ⟨hpc1, V1, hJ⟩
    obtain rfl : pc1 = _ := hpc1
    generalize hst : dtPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (dtPre P.level s k, k + 1)) = st' at hJ hfin hmono ⊢
    have hI' : LI P.n L H st' := ⟨hst ▸ dt_FI_step P.level last s bp bs k hI.fi (by omega) hln,
      hI.labLt, hI.hitsLe⟩
    have hkk := dt_step_k P.level last s bp bs k
    rw [hst] at hkk
    have hq' := dt_step_q P.level last s bp bs k
    rw [hst] at hq'
    refine eventually_trans _ _ _ _ (dt_1470 t P first last st' V1 m1 hF hJ (by omega) (by omega)
      hln (by omega)) ?_
    rintro ⟨m2, pc2⟩ (⟨hpc2, hlt, hH2⟩ | ⟨hpc2, hge, hX⟩)
    · obtain rfl : pc2 = _ := hpc2
      exact ih st' V1 m2 (by omega) hlt hI' hfin hH2
    · obtain rfl : pc2 = _ := hpc2
      rw [dt_frag_done P.level last st' (by omega) F]
      exact .done _ ⟨rfl, V1, hX⟩

end
end Track4.Sp.Fn.RefineSg
