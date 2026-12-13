import NautyVerified.Proofs.Sparse.RefineSg.C.Base

/-!
# `RESETMARKS`: the clearing loops and the stamp

`wp_clearLoop`: `for (ij = 0; ij < sz; ++ij) vm[ij] = 0;` for a `short *` temporary `vm`
and a `size_t` temporary `sz`, transporting any memory predicate that holds the array and
survives a store of `0` into it. `clear1Loop`/`clear2Loop` are instances.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' base I32)
open NautyVerified.Proofs.RefineSg (Ctx MemOk Fix Dims)

variable {xi : ExternalCalls} {ge : genv}

/-- `for (; ij < sz; ++ij) vm[ij] = 0;`. -/
abbrev clearLoopG (vm sz : ident) : statement :=
  .Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Olt (.Etempvar sparse.id.«ij» tulong) (.Etempvar sz tulong) tint) .Sskip .Sbreak))
      (sk (.Sassign (sx vm (.Etempvar sparse.id.«ij» tulong)) (ci 0 tint))))
    (sk (.Sset sparse.id.«ij» (.Ebinop .Oadd (.Etempvar sparse.id.«ij» tulong) (ci 1 tint) tulong)))

theorem clear1Loop_eq : clear1Loop = clearLoopG sparse.id.«vm1» sparse.id.«vm1sz» := rfl
theorem clear2Loop_eq : clear2Loop = clearLoopG sparse.id.«vm2» sparse.id.«vm2sz» := rfl

theorem cast_zero_short (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint (ir 0)) tint tshort m = some (.Vint (ir 0)) := rfl

theorem wp_clearLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {vm sz : ident}
    {b : block} {ofs : ptrofs} {N : Nat} {vals : Nat → Int} (R : mem → (Nat → Int) → Prop)
    (hR : R m vals)
    (hA : ∀ m' vs, R m' vs → ArrayAt m' .Mint16signed b (base ofs) (I32 vs) N)
    (hst : ∀ m' m'' vs k, R m' vs → k < N →
      Mem.store .Mint16signed m' b (elemOfs .Mint16signed (base ofs) k) (.Vint (ir 0)) = some m'' →
      R m'' (Sparse.RefineSg.upd vs k 0))
    (hN : N < 2 ^ 63)
    (hp : PTree.get vm le = some (.Vptr b ofs)) (hsz : PTree.get sz le = some (.Vlong (lr N)))
    (hvm : vm ≠ sparse.id.«ij») (hszi : sz ≠ sparse.id.«ij»)
    (hij : PTree.get sparse.id.«ij» le = some (.Vlong (lr 0)))
    (hQ : ∀ le' m', Frame [sparse.id.«ij»] le le' → R m' (fun i => if i < N then 0 else vals i) →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (clearLoopG vm sz) Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, k ≤ N ∧ v = N - k ∧ PTree.get sparse.id.«ij» le' = some (.Vlong (lr k)) ∧
      R m' (fun i => if i < k then 0 else vals i) ∧ Frame [sparse.id.«ij»] le le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ k, k < N ∧ v = N - k ∧ PTree.get sparse.id.«ij» le' = some (.Vlong (lr k)) ∧
      R m' (fun i => if i < k + 1 then 0 else vals i) ∧ Frame [sparse.id.«ij»] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := N - 0)
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, hij, by simpa using hR, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hk', hR', hfr⟩
    have hp' : PTree.get vm le' = some (.Vptr b ofs) := (hfr vm (by simpa using hvm)).trans hp
    have hsz' : PTree.get sz le' = some (.Vlong (lr N)) := (hfr sz (by simpa using hszi)).trans hsz
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hk', hsz']
    simp only [typeof, cop, Alloc.ltu_lr (a := k) (b := N) (by omega) (by omega)]
    by_cases hkc : k < N
    · rw [ite_eq_left (by simpa using hkc)]
      apply wp_skip
      wp_step; wp_step
      refine wp_idx_storeM_l (chunk := .Mint16signed) (bo := b) (ofs := ofs) (hA _ _ hR') (by omega)
        (by simp only [Exec.evalExpr, hp']) rfl rfl rfl (.Etempvar sparse.id.«ij» tulong) k hkc
        (by simp only [Exec.evalExpr, hk']) rfl _ tint rfl _ (.Vint (ir 0)) rfl
        (cast_zero_short m') rfl ?_
      intro m'' hst' _
      refine ⟨by simp, rfl, k, hkc, rfl, hk', ?_, hfr⟩
      have := hst _ _ _ k hR' hkc hst'
      have e : Sparse.RefineSg.upd (fun i => if i < k then (0 : Int) else vals i) k 0 =
          fun i => if i < k + 1 then 0 else vals i := by
        funext i
        simp only [Sparse.RefineSg.upd]
        by_cases hik : i = k
        · subst hik; simp
        · simp only [hik, if_false]
          by_cases hi : i < k
          · rw [if_pos hi, if_pos (show i < k + 1 by omega)]
          · rw [if_neg hi, if_neg (show ¬ i < k + 1 by omega)]
      rw [e] at this
      exact this
    · rw [ite_eq_right (by simpa using hkc)]
      apply wp_break
      have : k = N := by omega
      subst this
      exact hQ le' m' hfr hR'
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hk', hR', hfr⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hk']
    simp only [typeof, cop, Alloc.add_lr_one]
    exact ⟨N - (k + 1), by omega, by simp, rfl, k + 1, hk, rfl, temps_gss _ _ _, hR',
      Frame.set' hfr (by simp) _⟩

/-- `RESETMARKS` of `vm1`/`mv1`. -/
theorem wp_reset1 {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hmv : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000)
    (hmt : PTree.get sparse.id.«mv1» le = some (.Vint (ir s.mv1)))
    (hQ : ∀ le' m', Frame [idOf 709, sparse.id.«ij», sparse.id.«mv1»] le le' →
      PTree.get sparse.id.«mv1» le' =
        some (.Vint (ir (Sparse.RefineSg.resetMarks C.P.vm1sz s.vm1 s.mv1).2)) →
      MemOk C m' { s with vm1 := (Sparse.RefineSg.resetMarks C.P.vm1sz s.vm1 s.mv1).1 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f reset1S Q empty_env le m := by
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, hmt]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
  apply wp_if_eval
  simp only [Exec.evalExpr]
  rw [temps_gso (i := idOf 709) (j := sparse.id.«mv1»), temps_gss]
  simp only [typeof, cop]
  rw [ir_lt (a := s.mv1) (b := 32000) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  have hfr0 : Frame [idOf 709, sparse.id.«ij», sparse.id.«mv1»] le
      (PTree.set sparse.id.«mv1» (.Vint (ir (s.mv1 + 1))) (PTree.set (idOf 709) (.Vint (ir s.mv1)) le)) :=
    Frame.set' (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) _
  have hF0 := hF.frame hfr0
  by_cases hge : 32000 ≤ s.mv1
  · have hr : Sparse.RefineSg.resetMarks C.P.vm1sz s.vm1 s.mv1 =
        (fun i => if i < C.P.vm1sz then 0 else s.vm1 i, 1) := by
      simp [Sparse.RefineSg.resetMarks, show s.mv1 ≥ 32000 from hge]
    rw [hr] at hQ
    simp only [show ¬ s.mv1 < 32000 by omega, decide_false, Bool.not_false, ite_true]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, E0_append]
    have hfr1 := Frame.set' hfr0 (x := sparse.id.«ij») (by simp) (.Vlong (lr ((0 : Nat) : Int)))
    refine wp_clearLoop (vals := s.vm1) (N := C.P.vm1sz) (R := fun m' vs => MemOk C m' { s with vm1 := vs })
      hM (fun _ _ h => h.vm1) (fun m' m'' vs k h hk hst => ?_) hD.vm1_lt
      (by rw [temps_gso (i := sparse.id.«vm1») (j := sparse.id.«ij»)]; exact hF0.vm1)
      (by rw [temps_gso (i := sparse.id.«vm1sz») (j := sparse.id.«ij»)]; exact hF0.vm1sz)
      (by decide) (by decide) ?_ ?_
    · obtain ⟨m3, hst3, harr3, -⟩ := store_array h.vm1 hk (.Vint (ir 0)) rfl
      rw [hst3] at hst; cases hst
      exact h.setVm1 (s := { s with vm1 := vs }) hk hst3 harr3
    · exact temps_gss _ _ _
    · intro le2 m2 hfr2 hM2
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, E0_append]
      refine hQ _ m2 (Frame.set' (fun z hz => (hfr2 z (by simp at hz ⊢; exact hz.2.1)).trans (hfr1 z hz))
        (by simp) _) (temps_gss _ _ _) hM2
  · have hr : Sparse.RefineSg.resetMarks C.P.vm1sz s.vm1 s.mv1 = (s.vm1, s.mv1 + 1) := by
      simp [Sparse.RefineSg.resetMarks, show ¬ s.mv1 ≥ 32000 by omega]
    rw [hr] at hQ
    simp only [show s.mv1 < 32000 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    apply wp_skip
    exact hQ _ m hfr0 (temps_gss _ _ _) hM

/-- `RESETMARKS` of `vm2`/`mv2`. -/
theorem wp_reset2 {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hmv : 1 ≤ s.mv2 ∧ s.mv2 ≤ 32000)
    (hmt : PTree.get sparse.id.«mv2» le = some (.Vint (ir s.mv2)))
    (hQ : ∀ le' m', Frame [idOf 710, sparse.id.«ij», sparse.id.«mv2»] le le' →
      PTree.get sparse.id.«mv2» le' =
        some (.Vint (ir (Sparse.RefineSg.resetMarks C.P.vm2sz s.vm2 s.mv2).2)) →
      MemOk C m' { s with vm2 := (Sparse.RefineSg.resetMarks C.P.vm2sz s.vm2 s.mv2).1 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f reset2S Q empty_env le m := by
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, hmt]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
  apply wp_if_eval
  simp only [Exec.evalExpr]
  rw [temps_gso (i := idOf 710) (j := sparse.id.«mv2»), temps_gss]
  simp only [typeof, cop]
  rw [ir_lt (a := s.mv2) (b := 32000) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  have hfr0 : Frame [idOf 710, sparse.id.«ij», sparse.id.«mv2»] le
      (PTree.set sparse.id.«mv2» (.Vint (ir (s.mv2 + 1))) (PTree.set (idOf 710) (.Vint (ir s.mv2)) le)) :=
    Frame.set' (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) _
  have hF0 := hF.frame hfr0
  by_cases hge : 32000 ≤ s.mv2
  · have hr : Sparse.RefineSg.resetMarks C.P.vm2sz s.vm2 s.mv2 =
        (fun i => if i < C.P.vm2sz then 0 else s.vm2 i, 1) := by
      simp [Sparse.RefineSg.resetMarks, show s.mv2 ≥ 32000 from hge]
    rw [hr] at hQ
    simp only [show ¬ s.mv2 < 32000 by omega, decide_false, Bool.not_false, ite_true]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, E0_append]
    have hfr1 := Frame.set' hfr0 (x := sparse.id.«ij») (by simp) (.Vlong (lr ((0 : Nat) : Int)))
    refine wp_clearLoop (vals := s.vm2) (N := C.P.vm2sz) (R := fun m' vs => MemOk C m' { s with vm2 := vs })
      hM (fun _ _ h => h.vm2) (fun m' m'' vs k h hk hst => ?_) hD.vm2_lt
      (by rw [temps_gso (i := sparse.id.«vm2») (j := sparse.id.«ij»)]; exact hF0.vm2)
      (by rw [temps_gso (i := sparse.id.«vm2sz») (j := sparse.id.«ij»)]; exact hF0.vm2sz)
      (by decide) (by decide) ?_ ?_
    · obtain ⟨m3, hst3, harr3, -⟩ := store_array h.vm2 hk (.Vint (ir 0)) rfl
      rw [hst3] at hst; cases hst
      exact h.setVm2 (s := { s with vm2 := vs }) hk hst3 harr3
    · exact temps_gss _ _ _
    · intro le2 m2 hfr2 hM2
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, E0_append]
      refine hQ _ m2 (Frame.set' (fun z hz => (hfr2 z (by simp at hz ⊢; exact hz.2.1)).trans (hfr1 z hz))
        (by simp) _) (temps_gss _ _ _) hM2
  · have hr : Sparse.RefineSg.resetMarks C.P.vm2sz s.vm2 s.mv2 = (s.vm2, s.mv2 + 1) := by
      simp [Sparse.RefineSg.resetMarks, show ¬ s.mv2 ≥ 32000 by omega]
    rw [hr] at hQ
    simp only [show s.mv2 < 32000 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    apply wp_skip
    exact hQ _ m hfr0 (temps_gss _ _ _) hM

end NautyVerified.Proofs.RefineSg
