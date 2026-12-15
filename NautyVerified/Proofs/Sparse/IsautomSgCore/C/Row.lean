import NautyVerified.Proofs.Sparse.IsautomSgCore.C.Loops

/-!
# One row of `isautom_sg_core`'s loop

`wp_moved`: the body for a vertex that is not skipped runs the model's `row` (the degree
test, `RESETMARKS1`, the mark loop and the check loop), finishing normally when the row
goes on and returning `0` through `retS 0` when it stops. `wp_row` adds the skip test.
-/

namespace NautyVerified.Proofs.IsautomSgCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memdata CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.IsautomSgCore (Par St lo)
open NautyVerified.Proofs.RefineCells (base base_nonneg I32 RO toMem fofs fofs_unsigned w2l unch_of inW)
open NautyVerified.Proofs.RefineSg (ROI epOf ep_unsigned)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The temporaries a row changes. -/
abbrev rowIds : List ident :=
  [NautyVerified.Proofs.idOf 705, sparse.id.«pi», sparse.id.«di», sparse.id.«vi», sparse.id.«vpi»,
   sparse.id.«ij», sparse.id.«val», sparse.id.«tv», sparse.id.«wp», NautyVerified.Proofs.idOf 703,
   NautyVerified.Proofs.idOf 704]

theorem Frame.setR {le le' : temp_env} (h : Frame rowIds le le') {x : ident} (hx : x ∈ rowIds) (v : val) :
    Frame rowIds le (PTree.set x v le') := RefineCells.Frame.set' h hx v

theorem Frame.sub {xs : List ident} {le le' : temp_env} (h : Frame xs le le') (hxs : ∀ z ∈ xs, z ∈ rowIds) :
    Frame rowIds le le' := RefineCells.Frame.mono h hxs

theorem reset_val {s : St} (h : InInt s.val) : InInt (Sparse.IsautomSgCore.reset s).val := by
  unfold Sparse.IsautomSgCore.reset; split
  · exact ⟨by decide, by decide⟩
  · dsimp only; constructor <;> omega

theorem reset_small {s : St} (h : ∀ i, s.mark i < 65536) :
    ∀ i, (Sparse.IsautomSgCore.reset s).mark i < 65536 := by
  unfold Sparse.IsautomSgCore.reset; split
  · intro _; show (0 : Nat) < 65536; decide
  · exact h

theorem lo_lt (x : Int) : lo x < 65536 := by unfold lo; omega

/-- The body for a vertex `i` that is not skipped. -/
theorem wp_moved {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {s : St} {i : Nat}
    (hF : Fix C le) (hM : MemOk C m s.mark) (hD : Dims C.P) (hv : InInt s.val) (hi : i < C.P.n)
    (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i)))
    (hval : PTree.get sparse.id.«val» le = some (.Vint (ir s.val)))
    (hmv : ¬ (C.P.p i = i ∧ C.P.digraph = 0))
    (hQn : ∀ s', Sparse.IsautomSgCore.row C.P i s = (true, s') → ∀ le' m', MemOk C m' s'.mark →
      InInt s'.val → PTree.get sparse.id.«val» le' = some (.Vint (ir s'.val)) → Frame rowIds le le' →
      Q.normal E0 empty_env le' m')
    (hQr : ∀ s', Sparse.IsautomSgCore.row C.P i s = (false, s') → ∀ m', MemOk C m' s'.mark →
      Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 s'.val)) →
      Q.ret E0 (.Vlong (lr 0)) m') :
    Wp xi sge F moved Q empty_env le m := by
  have hn31 := hD.dom.n_lt
  have hnm := hD.dom.n_le
  obtain ⟨hp0, hpn⟩ := hD.dom.p i hi
  have hpi := Int.toNat_of_nonneg hp0
  generalize hπ : (C.P.p i).toNat = π at hpi
  have hπn : π < C.P.n := by omega
  have hrow : Sparse.IsautomSgCore.row C.P i s =
      (if C.P.d π ≠ C.P.d i then (false, s) else
        (Sparse.IsautomSgCore.check C.P (lo (Sparse.IsautomSgCore.reset s).val)
            (Sparse.IsautomSgCore.markLoop C.P (lo (Sparse.IsautomSgCore.reset s).val) (C.P.d i).toNat
              (C.P.v i) (Sparse.IsautomSgCore.reset s).mark) (C.P.d i).toNat (C.P.v π),
          ⟨Sparse.IsautomSgCore.markLoop C.P (lo (Sparse.IsautomSgCore.reset s).val) (C.P.d i).toNat
              (C.P.v i) (Sparse.IsautomSgCore.reset s).mark, (Sparse.IsautomSgCore.reset s).val⟩)) := by
    unfold Sparse.IsautomSgCore.row
    rw [if_neg hmv]; simp only [hπ]
  -- `pi = p[i];`
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_ixE (ge := sge) hM.p hF.p hi (by omega) (by simp only [Exec.evalExpr, hit]) rfl, ← hpi]
  let le1 := PTree.set sparse.id.«pi» (.Vint (ir (π : Int))) le
  have hfr1 : Frame rowIds le le1 := Frame.setR (RefineCells.Frame.refl _ _) (by simp) _
  have hF1 := hF.frame hfr1
  -- `di = d[i];`
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_ixE (ge := sge) hM.d hF1.d hi (by omega)
    (by simp only [Exec.evalExpr]; rw [temps_gso _ _ (by decide)]; exact hit) rfl]
  let le2 := PTree.set sparse.id.«di» (.Vint (ir (C.P.d i))) le1
  have hfr2 : Frame rowIds le le2 := Frame.setR hfr1 (by simp) _
  have hF2 := hF.frame hfr2
  have hpi2 : PTree.get sparse.id.«pi» le2 = some (.Vint (ir (π : Int))) := by
    rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _
  have hi2 : PTree.get sparse.id.«i» le2 = some (.Vint (ir i)) := (hfr2 _ (by decide)).trans hit
  have hval2 : PTree.get sparse.id.«val» le2 = some (.Vint (ir s.val)) := by
    rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hval
  -- `if (d[pi] != di) { a->val = val; return 0; }`
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_if_eval
  rw [Exec.evalExpr, eval_ixE (ge := sge) hM.d hF2.d hπn (by omega) (by simp only [Exec.evalExpr, hpi2]) rfl]
  simp only [Exec.evalExpr, temps_gss, typeof, cop]
  rw [ir_eq (hD.d π) (hD.d i)]
  by_cases hdeg : C.P.d π = C.P.d i
  · rw [show decide (C.P.d π = C.P.d i) = true from decide_eq_true hdeg]
    simp (config := {decide := true}) only [Bool.not_true, cop, ite_false]
    apply wp_skip
    rw [if_neg (by simpa using hdeg)] at hrow
    obtain ⟨hd0, hdv⟩ := hD.dom.deg i hi
    obtain ⟨hd0', hdv'⟩ := hD.dom.deg π hπn
    have hdD := Int.toNat_of_nonneg hd0
    generalize hDd : (C.P.d i).toNat = D at hdD hdv hrow
    have hDπ : (C.P.d π).toNat = D := by rw [hdeg, hDd]
    have hD31 : D < 2147483648 := by have := (hD.d i).2; omega
    -- `vi = v[i]; vpi = v[pi];`
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    apply wp_set_eval
    rw [eval_vx hF2 hM hD hi hi2]
    let le3 := PTree.set sparse.id.«vi» (.Vlong (lr (C.P.v i))) le2
    have hfr3 : Frame rowIds le le3 := Frame.setR hfr2 (by simp) _
    have hF3 := hF.frame hfr3
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip; simp only [E0_append]
    apply wp_set_eval
    rw [eval_vx hF3 hM hD hπn (by rw [temps_gso _ _ (by decide)]; exact hpi2)]
    let le4 := PTree.set sparse.id.«vpi» (.Vlong (lr (C.P.v π))) le3
    have hfr4 : Frame rowIds le le4 := Frame.setR hfr3 (by simp) _
    have hF4 := hF.frame hfr4
    have hval4 : PTree.get sparse.id.«val» le4 = some (.Vint (ir s.val)) := by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hval2
    -- `RESETMARKS1`
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_reset hF4 hM hD hv hval4 ?_
    intro le5 m5 hM5 hval5 hfr45
    have hfr5 : Frame rowIds le le5 := RefineCells.Frame.trans hfr4 (Frame.sub hfr45 (by decide))
    have hF5 := hF.frame hfr5
    have hdi5 : PTree.get sparse.id.«di» le5 = some (.Vint (ir (C.P.d i))) := by
      rw [hfr45 _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact temps_gss _ _ _
    have hvi5 : PTree.get sparse.id.«vi» le5 = some (.Vlong (lr (C.P.v i))) := by
      rw [hfr45 _ (by decide), temps_gso _ _ (by decide)]; exact temps_gss _ _ _
    have hvpi5 : PTree.get sparse.id.«vpi» le5 = some (.Vlong (lr (C.P.v π))) := by
      rw [hfr45 _ (by decide)]; exact temps_gss _ _ _
    have hpi5 : PTree.get sparse.id.«pi» le5 = some (.Vint (ir (π : Int))) := by
      rw [hfr45 _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hpi2
    generalize hs2 : Sparse.IsautomSgCore.reset s = s2 at hM5 hval5 hrow
    have hv2 : InInt s2.val := hs2 ▸ reset_val hv
    -- `if (di > 0)`
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hdi5, typeof, cop]
    rw [ir_lt (a := 0) (b := C.P.d i) ⟨by decide, by decide⟩ (hD.d i)]
    by_cases hDp : 0 < D
    · rw [show decide ((0 : Int) < C.P.d i) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      -- `tv = (short)val;`
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      have hc : Exec.evalExpr sge empty_env le5 m5
          (.Ecast (.Ecast (tv sparse.id.«val») tshort) tshort) =
          some (.Vint (Lib.Integers.Int.sign_ext (zOfInt 16)
            (Lib.Integers.Int.sign_ext (zOfInt 16) (ir s2.val)))) := by
        simp only [Exec.evalExpr, hval5, typeof]; rfl
      rw [hc, sx_lo _ hv2, sx_sx _ (lo_lt _)]
      let t := lo s2.val
      let le6 := PTree.set sparse.id.«tv» (.Vint (ir (sx t))) le5
      have hfr6 : Frame rowIds le le6 := Frame.setR hfr5 (by simp) _
      have hF6 := hF.frame hfr6
      -- `wp = e + vi;`
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      rw [eval_wpInit hF6 (by rw [temps_gso _ _ (by decide)]; exact hvi5)]
      let le7 := PTree.set sparse.id.«wp» (.Vptr C.be (epOf C.oe (C.P.v i))) le6
      have hfr7 : Frame rowIds le le7 := Frame.setR hfr6 (by simp) _
      have hF7 := hF.frame hfr7
      apply wp_seq; simp only [seqPost, Post.after]
      refine wp_markLoop hF7 hM5 hD (lo_lt _) hDp hD31 hdv (fun j hj => hD.dom.e i hi j (by omega))
        (temps_gss _ _ _)
        (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hdi5, ← hdD])
        (by rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _) ?_
      intro le8 m8 hM8 hfr78
      have hfr8 : Frame rowIds le le8 := RefineCells.Frame.trans hfr7 (Frame.sub hfr78 (by decide))
      have hF8 := hF.frame hfr8
      -- `wp = e + vpi; di = d[pi];`
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      rw [eval_wpInit hF8 (by
        rw [hfr78 _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hvpi5)]
      let le9 := PTree.set sparse.id.«wp» (.Vptr C.be (epOf C.oe (C.P.v π))) le8
      have hfr9 : Frame rowIds le le9 := Frame.setR hfr8 (by simp) _
      have hF9 := hF.frame hfr9
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip; simp only [E0_append]
      apply wp_set_eval
      rw [eval_ixE (ge := sge) hM8.d hF9.d hπn (by omega) (by
        simp only [Exec.evalExpr]
        rw [temps_gso _ _ (by decide), hfr78 _ (by decide), temps_gso _ _ (by decide),
          temps_gso _ _ (by decide)]
        exact hpi5) rfl, show C.P.d π = (D : Int) by omega]
      let le10 := PTree.set sparse.id.«di» (.Vint (ir (D : Int))) le9
      have hfr10 : Frame rowIds le le10 := Frame.setR hfr9 (by simp) _
      have hF10 := hF.frame hfr10
      have htv10 : PTree.get sparse.id.«tv» le10 = some (.Vint (ir (sx t))) := by
        rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hfr78 _ (by decide),
          temps_gso _ _ (by decide)]; exact temps_gss _ _ _
      have hval10 : PTree.get sparse.id.«val» le10 = some (.Vint (ir s2.val)) := by
        rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), hfr78 _ (by decide),
          temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hval5
      refine wp_checkLoop hF10 hM8 hD (lo_lt _) hDp hD31 (by rw [← hDπ]; exact hdv')
        (fun j hj => hD.dom.e π hπn j (by omega))
        (by rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _) (temps_gss _ _ _) htv10 hval10 ?_ ?_
      · intro hck le11 hfr11
        refine hQn ⟨_, s2.val⟩ (by rw [hrow, hck]) le11 m8 hM8 hv2 ?_
          (RefineCells.Frame.trans hfr10 (Frame.sub hfr11 (by decide)))
        rw [hfr11 _ (by decide)]; exact hval10
      · intro hck m' hM' hb
        exact hQr ⟨_, s2.val⟩ (by rw [hrow, hck]) m' hM' hb
    · rw [show decide ((0 : Int) < C.P.d i) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_skip
      have hD0 : D = 0 := by omega
      subst hD0
      refine hQn s2 (by rw [hrow]; rfl) le5 m5 hM5 hv2 hval5 hfr5
  · rw [show decide (C.P.d π = C.P.d i) = false from decide_eq_false hdeg]
    simp (config := {decide := true}) only [Bool.not_false, cop, ite_true]
    rw [if_pos (by simpa using hdeg)] at hrow
    exact wp_retS hF2 hM ⟨by decide, by decide⟩ hval2 fun m' hM' hb => hQr s hrow m' hM' hb

/-- `ir x` is `zero` exactly for `x = 0`. -/
theorem ir_eq_zero {x : Int} (hx : InInt x) : Lib.Integers.Int.eq (ir x) Lib.Integers.Int.zero = decide (x = 0) :=
  ir_eq (b := 0) hx ⟨by decide, by decide⟩

/-- One row: the skip test, then `moved`. -/
theorem wp_row {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {s : St} {i : Nat}
    (hF : Fix C le) (hM : MemOk C m s.mark) (hD : Dims C.P) (hv : InInt s.val) (hi : i < C.P.n)
    (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i)))
    (hval : PTree.get sparse.id.«val» le = some (.Vint (ir s.val)))
    (hQn : ∀ s', Sparse.IsautomSgCore.row C.P i s = (true, s') → ∀ le' m', MemOk C m' s'.mark →
      InInt s'.val → PTree.get sparse.id.«val» le' = some (.Vint (ir s'.val)) → Frame rowIds le le' →
      Q.normal E0 empty_env le' m')
    (hQr : ∀ s', Sparse.IsautomSgCore.row C.P i s = (false, s') → ∀ m', MemOk C m' s'.mark →
      Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 s'.val)) →
      Q.ret E0 (.Vlong (lr 0)) m') :
    Wp xi sge F row Q empty_env le m := by
  have hn31 := hD.dom.n_lt
  obtain ⟨hp0, hpn⟩ := hD.dom.p i hi
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_if_eval
  rw [Exec.evalExpr, eval_ixE (ge := sge) hM.p hF.p hi (by omega) (by simp only [Exec.evalExpr, hit]) rfl]
  simp only [Exec.evalExpr, hit, typeof, cop]
  rw [ir_eq (hD.p i) ⟨by omega, by omega⟩]
  by_cases hfix : C.P.p i = i
  · rw [show decide (C.P.p i = (i : Int)) = true from decide_eq_true hfix]
    simp (config := {decide := true}) only [Bool.not_true, cop, ite_false]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hF.digraph, typeof]
    by_cases hdg : C.P.digraph = 0
    · have hc : Cfrontend.Cop.sem_cast (.Vint (ir C.P.digraph)) tint tbool m = some (Val.of_bool false) := by
        rw [hdg]; rfl
      rw [hc]
      apply wp_if_eval
      simp (config := {decide := true}) only [Exec.evalExpr, temps_gss, typeof, cop, ite_false,
        RefineSg.bool_val_of_bool]
      apply wp_skip
      refine hQn s (by unfold Sparse.IsautomSgCore.row; rw [if_pos ⟨hfix, hdg⟩]) _ m hM hv
        (by rw [temps_gso _ _ (by decide)]; exact hval) (Frame.setR (RefineCells.Frame.refl _ _) (by simp) _)
    · have hc : Cfrontend.Cop.sem_cast (.Vint (ir C.P.digraph)) tint tbool m = some (Val.of_bool true) := by
        simp only [Cfrontend.Cop.sem_cast, Cfrontend.Cop.classify_cast, ir_eq_zero hD.dg, hdg, decide_false]
        rfl
      rw [hc]
      apply wp_if_eval
      simp (config := {decide := true}) only [Exec.evalExpr, temps_gss, typeof, cop, ite_true,
        RefineSg.bool_val_of_bool]
      have hfr : Frame rowIds le (PTree.set (NautyVerified.Proofs.idOf 705) (Val.of_bool true) le) :=
        Frame.setR (RefineCells.Frame.refl _ _) (by simp) _
      refine wp_moved (hF.frame hfr) hM hD hv hi (by rw [temps_gso _ _ (by decide)]; exact hit)
        (by rw [temps_gso _ _ (by decide)]; exact hval) (fun h => hdg h.2)
        (fun s' h le' m' h1 h2 h3 h4 => hQn s' h le' m' h1 h2 h3 (RefineCells.Frame.trans hfr h4)) hQr
  · rw [show decide (C.P.p i = (i : Int)) = false from decide_eq_false hfix]
    simp (config := {decide := true}) only [Bool.not_false, cop, ite_true]
    apply wp_set_eval
    simp only [Exec.evalExpr]
    apply wp_if_eval
    simp (config := {decide := true}) only [Exec.evalExpr, temps_gss, typeof, cop, ite_true]
    have hfr : Frame rowIds le (PTree.set (NautyVerified.Proofs.idOf 705) (.Vint (ir 1)) le) :=
      Frame.setR (RefineCells.Frame.refl _ _) (by simp) _
    refine wp_moved (hF.frame hfr) hM hD hv hi (by rw [temps_gso _ _ (by decide)]; exact hit)
      (by rw [temps_gso _ _ (by decide)]; exact hval) (fun h => hfix h.1)
      (fun s' h le' m' h1 h2 h3 h4 => hQn s' h le' m' h1 h2 h3 (RefineCells.Frame.trans hfr h4)) hQr

theorem loop_true {P : Par} {k i : Nat} {s s' : St} (h : Sparse.IsautomSgCore.row P i s = (true, s')) :
    Sparse.IsautomSgCore.loop P (k + 1) i s = Sparse.IsautomSgCore.loop P k (i + 1) s' := by
  simp only [Sparse.IsautomSgCore.loop, h]

theorem loop_false {P : Par} {k i : Nat} {s s' : St} (h : Sparse.IsautomSgCore.row P i s = (false, s')) :
    Sparse.IsautomSgCore.loop P (k + 1) i s = (false, s') := by
  simp only [Sparse.IsautomSgCore.loop, h]

/-- The loop over `i`, then `a->val = val; return 1;`. -/
theorem wp_main {Q : Post} {C : Ctx} {le : temp_env} {m : mem} {s0 : St}
    (hF : Fix C le) (hM : MemOk C m s0.mark) (hD : Dims C.P) (hv : InInt s0.val)
    (hval : PTree.get sparse.id.«val» le = some (.Vint (ir s0.val)))
    (hQ : ∀ b s', Sparse.IsautomSgCore.loop C.P C.P.n 0 s0 = (b, s') → ∀ m', MemOk C m' s'.mark →
      Mem.loadbytes m' C.bs (zOfInt 56) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 s'.val)) →
      Q.ret E0 (.Vlong (lr (if b then 1 else 0))) m') :
    Wp xi sge F (.Ssequence iLoop (retS 1)) Q empty_env le m := by
  have hn31 := hD.dom.n_lt
  generalize hfinD : Sparse.IsautomSgCore.loop C.P C.P.n 0 s0 = fin at hQ
  let Inv := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c s, c ≤ C.P.n ∧ k = C.P.n - c ∧ PTree.get sparse.id.«i» le' = some (.Vint (ir c)) ∧
      MemOk C m' s.mark ∧ InInt s.val ∧ PTree.get sparse.id.«val» le' = some (.Vint (ir s.val)) ∧
      Fix C le' ∧ Sparse.IsautomSgCore.loop C.P (C.P.n - c) c s = fin
  let J := fun (k : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ c s, c < C.P.n ∧ k = C.P.n - c ∧ PTree.get sparse.id.«i» le' = some (.Vint (ir c)) ∧
      MemOk C m' s.mark ∧ InInt s.val ∧ PTree.get sparse.id.«val» le' = some (.Vint (ir s.val)) ∧
      Fix C le' ∧ Sparse.IsautomSgCore.loop C.P (C.P.n - (c + 1)) (c + 1) s = fin
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr]
  refine wp_loop (I := Inv) (J := J) ?_ ?_ (n := C.P.n - 0)
    ⟨rfl, rfl, 0, s0, Nat.zero_le _, rfl, temps_gss _ _ _, hM, hv,
      by rw [temps_gso _ _ (by decide)]; exact hval,
      hF.frame (xs := [sparse.id.«i»]) (RefineCells.Frame.set' (RefineCells.Frame.refl _ _) (by simp) _),
      by simpa using hfinD⟩
  · rintro k t e' le' m' ⟨rfl, rfl, c, s, hc, rfl, hi, hM', hv', hval', hF', hfin⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hF'.n, typeof, cop]
    rw [ir_lt (a := (c : Int)) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hcn : c < C.P.n
    · rw [show decide ((c : Int) < C.P.n) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [ite_true]
      apply wp_skip
      have hk : C.P.n - c = (C.P.n - (c + 1)) + 1 := by omega
      refine wp_row hF' hM' hD hv' hcn hi hval' ?_ ?_
      · intro s' hrow le'' m'' hM'' hv'' hval'' hfr
        refine ⟨by simp, rfl, c, s', hcn, rfl, (hfr _ (by decide)).trans hi, hM'', hv'', hval'',
          hF'.frame hfr, ?_⟩
        rw [← hfin, hk, loop_true hrow]
      · intro s' hrow m'' hM'' hb
        have := hQ false s' (by rw [← hfin, hk, loop_false hrow]) m'' hM'' hb
        simpa using this
    · rw [show decide ((c : Int) < C.P.n) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [ite_false]
      apply wp_break
      have hcn' : c = C.P.n := by omega
      subst hcn'
      simp only [Nat.sub_self, Sparse.IsautomSgCore.loop] at hfin
      simp only [E0_append]
      exact wp_retS hF' hM' ⟨by decide, by decide⟩ hval' fun m'' hM'' hb =>
        by simpa using hQ true s hfin.symm m'' hM'' hb
  · rintro k t e' le' m' ⟨rfl, rfl, c, s, hc, rfl, hi, hM', hv', hval', hF', hfin⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨C.P.n - (c + 1), by omega, by simp, rfl, c + 1, s, hc, rfl, ?_, hM', hv',
      by rw [temps_gso _ _ (by decide)]; exact hval',
      hF'.frame (xs := [sparse.id.«i»]) (RefineCells.Frame.set' (RefineCells.Frame.refl _ _) (by simp) _), hfin⟩
    simp only [temps_gss]; rfl

end NautyVerified.Proofs.IsautomSgCore
