import Track4.Sp.Fn.RefineSg.NtLTJ
import Track4.Sp.Fn.RefineSg.NtLTQ

/-!
# `NtTailSeg`, part N: the run loop and the fragment loop (1045-1103), by induction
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

theorem lt_post_k (l : Nat) (bp : Option Nat) (bs : Nat) (r : RefineSt n × Nat) :
    (ltPost l bp bs r).2.2.2 = r.2 := by
  unfold ltPost
  split
  · rfl
  · split <;> rfl

/-- The fragment loop's invariant (`q0`, `c0`: queue size and cell count at `k0`). -/
structure LTI (n : Nat) (L H : Array Nat) (q0 c0 k0 last : Nat)
    (st : RefineSt n × Option Nat × Nat × Nat) : Prop where
  ok : LFOk n L H st.1
  labLt : ∀ q < n, L[q]! < n
  bs : st.2.2.1 ≤ n
  bp : ∀ p, st.2.1 = some p → p < st.1.queue.size
  q : st.1.queue.size + k0 ≤ q0 + st.2.2.2
  nc : st.1.numcells + k0 ≤ c0 + st.2.2.2
  k0 : k0 ≤ st.2.2.2
  qpos : 0 < st.1.queue.size
  kl : st.2.2.2 ≤ last - 1

theorem lt_LTI_step {L H : Array Nat} {q0 c0 k0 : Nat} (level last : Nat) (s : RefineSt n)
    (bp : Option Nat) (bs k : Nat) (hI : LTI n L H q0 c0 k0 last (s, bp, bs, k)) (hk : k + 1 < last)
    (hln : last ≤ n) :
    LTI n L H q0 c0 k0 last (ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (ltPre level s k, k + 1))) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := lt_run_ok level last s k hI.ok hk hln s.hits[s.lab[k + 1]!]!
  have hbp := hI.bp; have hq := hI.q; have hnc := hI.nc; have hk0 := hI.k0; have hbs := hI.bs
  simp only at hbp hq hnc hk0 hbs
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := lt_post_ok (l := k + 1) (bp := bp) (bs := bs) r1
    (fun p hp => by have := hbp p hp; omega) hbs r4 (by omega) (by omega)
  exact ⟨p1, hI.labLt, p6, fun p hp => by have := p5 p hp; omega, by omega, by omega, by omega,
    by omega, by omega⟩

theorem lt_LTI_iter {L H : Array Nat} {q0 c0 k0 : Nat} (level last : Nat) (hln : last ≤ n) :
    ∀ (F : Nat) (st : RefineSt n × Option Nat × Nat × Nat), LTI n L H q0 c0 k0 last st →
      LTI n L H q0 c0 k0 last (iterF (fragStep level last false) F st)
  | 0, _, h => h
  | F + 1, ⟨s, bp, bs, k⟩, h => by
    by_cases hk : k ≥ last - 1
    · rw [lt_frag_done level last _ hk]; exact h
    · rw [lt_frag_next level last s bp bs k hk F]
      exact lt_LTI_iter level last hln F _ (lt_LTI_step level last s bp bs k h (by omega) hln)

end Pure

section
variable [WellFormedLayout refineSgProg]

/-- **The run loop** from 1083 at `k` (fuel `F = last - 1 - k`). -/
theorem lt_run (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (bp : Option Nat)
    (bs l w : Nat) (hF : Fixed t P) (hln : last ≤ P.n) (hw : w < 2 ^ 31) (hl : l < 2 ^ 31) :
    ∀ (F k : Nat) (s : RefineSt P.n) (V : BV) (m : MachineData),
      k + F = last - 1 → k + 1 < last →
      (∀ q < P.n, s.lab[q]! < P.n) → s.cellstart.size = P.n →
      RH t P T i first last s bp bs l w k V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => ∃ V', m'.pc = refineSgProg.toExecutable.addrOf (min 1088 1555) ∧
          RE t P T i first last (iterF (runStep l w) F (s, k)).1 bp bs l
            (iterF (runStep l w) F (s, k)).2 V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 1083⟩ := by
  intro F
  induction F with
  | zero => intro k s V m h1 h2; omega
  | succ F ih =>
    intro k s V m hkF hk hlab hcs hR
    refine eventually_trans _ _ _ _ (lt_1083 t P T i first last s bp bs l w k V m hF hR hk hln
      (hlab _ (by omega)) hcs hw hl) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hne, hE⟩ | ⟨hpc, heq, hend, hE⟩ | ⟨hpc, heq, hmore, hR1⟩⟩
    · obtain rfl : pc1 = _ := hpc
      rw [lt_run_stop l w s k F hne]
      exact .done _ ⟨V1, rfl, hE⟩
    · obtain rfl : pc1 = _ := hpc
      rw [lt_run_go l w s k F heq, show F = 0 by omega]
      exact .done _ ⟨V1, rfl, hE⟩
    · obtain rfl : pc1 = _ := hpc
      rw [lt_run_go l w s k F heq]
      exact ih (k + 1) _ V1 m1 (by omega) (by omega) hlab (by simp [hcs]) hR1

set_option maxHeartbeats 4000000 in
/-- **One fragment** from the head 1045 to the latch 1100. -/
theorem lt_frag (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat)
    (s : RefineSt P.n) (bp : Option Nat) (bs k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hH : FH t P T i first last s bp bs k V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hlab : ∀ q < P.n, s.lab[q]! < P.n) (hcs : s.cellstart.size = P.n) (hps : s.ptn.size = P.n)
    (hbs : bs ≤ P.n) (hqn : s.queue.size < P.n) (hnc : s.numcells + 1 < 2 ^ 31)
    (hlc : s.longcode < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V', m'.pc = refineSgProg.toExecutable.addrOf (min 1100 1555) ∧
        FE t P T i first last
          (ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
            (last - 1 - (k + 1)) (ltPre P.level s k, k + 1))).1
          (ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
            (last - 1 - (k + 1)) (ltPre P.level s k, k + 1))).2.1
          (ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
            (last - 1 - (k + 1)) (ltPre P.level s k, k + 1))).2.2.1
          (ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
            (last - 1 - (k + 1)) (ltPre P.level s k, k + 1))).2.2.2 V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1045⟩ := by
  have hn1 := hF.nm.nlt
  have hl1 : s.lab[k + 1]! < P.n := hlab _ (by omega)
  rw [lt_post_k]
  refine eventually_trans _ _ _ _ (lt_1045 t P T i first last s bp bs k V m hF hH hk hln
    (by omega) hps) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc1, V1, hA1⟩
  obtain rfl : pc1 = _ := hpc1
  refine eventually_trans _ _ _ _ (lt_1059 t P T i first last _ s.longcode s.queue.size bp bs
    (k + 1) V1 m1 hF hA1 (by omega) rfl hqn hnc) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hA2⟩
  obtain rfl : pc2 = _ := hpc2
  refine eventually_trans _ _ _ _ (lt_1067 t P T i first last _ s.queue.size bp bs (k + 1) V2 m2
    hF hA2 (by omega) hln (by simp [RefineSt.push]) hl1 hlc) ?_
  have hlab' : ∀ q < P.n, (ltPre P.level s k).lab[q]! < P.n := hlab
  have hcs' : (ltPre P.level s k).cellstart.size = P.n := hcs
  rintro ⟨m3, pc3⟩ ⟨V3, ⟨hpc3, hmore, hR⟩ | ⟨hpc3, hone, hR1⟩⟩
  · obtain rfl : pc3 = _ := hpc3
    have hR' : RH t P T i first last (ltPre P.level s k) bp bs (k + 1) s.hits[s.lab[k + 1]!]! (k + 1)
        V3 m3 := hR
    have hw : s.hits[s.lab[k + 1]!]! < 2 ^ 31 := by
      have hC := hR'.ti.tc
      have hl3 : s.lab[k + 1]! < P.c3 := Nat.lt_of_lt_of_le hl1 hF.c3
      have := (hC.rq.marks.hits _ hl3).2
      rw [hC.hits _ hl1] at this
      have h' : ((s.hits[s.lab[k + 1]!]! : Nat) : Int) < 2147483648 := this
      omega
    refine eventually_trans _ _ _ _ (lt_run t P T i first last bp bs (k + 1) _ hF hln hw (by omega)
      (last - 1 - (k + 1)) (k + 1) (ltPre P.level s k) V3 m3 (by omega) (by omega) hlab' hcs'
      hR') ?_
    rintro ⟨m4, pc4⟩ ⟨V4, hpc4, hE⟩
    obtain rfl : pc4 = _ := hpc4
    obtain ⟨cs, h1, h2, h3, h4⟩ := lt_run_fields (k + 1) s.hits[s.lab[k + 1]!]!
      (last - 1 - (k + 1)) (ltPre P.level s k) (k + 1)
    generalize iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!) (last - 1 - (k + 1))
      (ltPre P.level s k, k + 1) = r at hE h1 h2 h3 h4 ⊢
    obtain ⟨r1, r2⟩ := r
    simp only at hE h1 h2 h3 h4 ⊢
    subst h1
    have hcs1 : cs.size = P.n := by rw [h2]; exact hcs
    refine eventually_trans _ _ _ _ (lt_1088 t P T i first last _ bp bs (k + 1) r2 V4 m4 hF hE h3
      (by omega) hln hl1 hcs1 hbs) ?_
    rintro ⟨m5, pc5⟩ ⟨V5, ⟨hpc5, heq, hE5, hrdx⟩ | ⟨hpc5, hne, hE5⟩⟩
    · obtain rfl : pc5 = _ := hpc5
      subst heq
      exact lt_1136 t P T i first last _ bp bs (k + 1) V5 m5 hF hE5 hrdx hl1 hcs1
    · obtain rfl : pc5 = _ := hpc5
      exact .done _ ⟨V5, rfl, hE5⟩
  · obtain rfl : pc3 = _ := hpc3
    rw [show last - 1 - (k + 1) = 0 by omega]
    exact lt_1136 t P T i first last (ltPre P.level s k) bp bs (k + 1) V3 m3 hF hR1.fe hR1.rdx hl1
      hcs'

/-- **The fragment loop** from the head 1045 (fuel `F ≥ last - 1 - k`) to the exit 1104. -/
theorem lt_loop (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (L H : Array Nat)
    (q0 c0 k0 : Nat) (hF : Fixed t P) (hln : last ≤ P.n) (hQ : q0 + last ≤ P.n + k0 + 1)
    (hN : c0 + last ≤ 2 * P.n + k0 + 1) :
    ∀ (F : Nat) (st : RefineSt P.n × Option Nat × Nat × Nat) (V : BV) (m : MachineData),
      last - 1 - st.2.2.2 ≤ F → st.2.2.2 < last - 1 → LTI P.n L H q0 c0 k0 last st →
      FH t P T i first last st.1 st.2.1 st.2.2.1 st.2.2.2 V m →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1104 1555) ∧ ∃ V',
          FX t P T i first last (iterF (fragStep P.level last false) F st).1
            (iterF (fragStep P.level last false) F st).2.1 V' m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 1045⟩ := by
  have hn1 := hF.nm.nlt
  intro F
  induction F with
  | zero => intro st V m h1 h2; omega
  | succ F ih =>
    rintro ⟨s, bp, bs, k⟩ V m hF1 hk hI hH
    simp only at hF1 hk hH
    rw [lt_frag_next P.level last s bp bs k (by omega) F]
    have hq := hI.q; have hnc := hI.nc; have hk0 := hI.k0
    simp only at hq hnc hk0
    have hlab : ∀ q < P.n, s.lab[q]! < P.n := by rw [hI.ok.lab]; exact hI.labLt
    refine eventually_trans _ _ _ _ (lt_frag t P T i first last s bp bs k V m hF hH (by omega) hln
      hlab hI.ok.cs hI.ok.ps hI.bs (by omega) (by omega) hI.ok.code) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, hpc1, hE⟩
    obtain rfl : pc1 = _ := hpc1
    have hI' := lt_LTI_step P.level last s bp bs k hI (by omega) hln
    obtain ⟨-, -, -, r4, r5⟩ := lt_run_ok P.level last s k hI.ok (by omega) hln
      s.hits[s.lab[k + 1]!]!
    have hkk := lt_post_k (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (ltPre P.level s k, k + 1))
    rw [← hkk] at r4 r5
    generalize ltPost (k + 1) bp bs (iterF (runStep (k + 1) s.hits[s.lab[k + 1]!]!)
      (last - 1 - (k + 1)) (ltPre P.level s k, k + 1)) = st' at hE hI' r4 r5 ⊢
    refine eventually_trans _ _ _ _ (lt_1100 t P T i first last st'.1 st'.2.1 st'.2.2.1 st'.2.2.2
      V1 m1 hF hE hI'.qpos (by omega) hln (by omega)) ?_
    rintro ⟨m2, pc2⟩ (⟨hpc2, hlt, hH2⟩ | ⟨hpc2, hge, hX⟩)
    · obtain rfl : pc2 = _ := hpc2
      exact ih st' V1 m2 (by omega) hlt hI' hH2
    · obtain rfl : pc2 = _ := hpc2
      rw [lt_frag_done P.level last st' (by omega) F]
      exact .done _ ⟨rfl, V1, hX⟩

end
end Track4.Sp.Fn.RefineSg
