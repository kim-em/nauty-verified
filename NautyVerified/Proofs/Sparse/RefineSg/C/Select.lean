import NautyVerified.Proofs.Sparse.RefineSg.C.Phases
import NautyVerified.Proofs.Sparse.RefineSg.C.Init

/-!
# Taking the splitter off the queue

`wp_first`: `for (i = 0; i < nactive && i < 10; ++i) if (ptn[act[i]] <= level) break;`
leaves `i` at `firstTrivial`'s index, or `min nactive 10`. `wp_sel`: the selection runs
`selectSt`. `wp_del`: `NV_SGDEL(isplit)` clears its bit.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls} {ge : genv}

/-- A `Frame` goal for a chain of `PTree.set`s of the listed temporaries. -/
macro "tget" : tactic => `(tactic| simp (disch := decide) only [temps_gso, temps_gss])

macro "frm" : tactic => `(tactic| (
  intro z hz
  repeat rw [temps_gso (h := fun h => hz (by subst h; simp))]))

/-- Advance through sequences and skips to the next primitive statement. -/
macro "adv" : tactic => `(tactic| repeat (first
  | (apply wp_seq; simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [E0_append, append_E0])))

theorem find_range {p : Nat → Bool} {i k : Nat} (hi : i < k) (hp : p i = true)
    (hlt : ∀ j < i, p j = false) : (List.range k).find? p = some i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.find?_append]
    by_cases h : i < k
    · rw [ih h]; rfl
    · have : i = k := by omega
      subst this
      have : (List.range i).find? p = none :=
        List.find?_eq_none.2 (fun x hx => by simp [hlt x (List.mem_range.1 hx)])
      rw [this]; simp [hp]

theorem find_range_none {p : Nat → Bool} {k : Nat} (hlt : ∀ j < k, p j = false) :
    (List.range k).find? p = none :=
  List.find?_eq_none.2 (fun x hx => by simp [hlt x (List.mem_range.1 hx)])

theorem first_some {P : Par} {s : St} {i : Nat} (h : Sparse.RefineSg.firstTrivial P s = some i) :
    i < min s.nactive 10 := by
  unfold Sparse.RefineSg.firstTrivial at h
  exact List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- `ptn[act[i]]`. -/
theorem eval_ptnAct {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {y : ident} {i : Nat} (hi : i < s.nactive)
    (hit : PTree.get y le = some (.Vint (ir i))) :
    Exec.evalExpr ge e le m (ix sparse.id.«ptn» (ix sparse.id.«act» (tv y))) =
      some (.Vint (ir (s.ptn (s.act i).toNat))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hia : i < C.P.n := by have := hI.nact; omega
  have ha := hI.act i hi
  have hact : Exec.evalExpr ge e le m (ix sparse.id.«act» (tv y)) =
      some (.Vint (ir ((s.act i).toNat : Nat))) := by
    rw [eval_ix hM.aq hn hF.aq hia (by simp only [Exec.evalExpr, hit]) rfl]
    simp only [RefineCells.I32, Int.toNat_of_nonneg ha.1]
  rw [eval_ix hM.ptn hn hF.ptn (c := (s.act i).toNat) (by omega) hact rfl]

theorem wp_first {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hQ : ∀ le', Frame [sparse.id.«i», idOf 705] le le' →
      PTree.get sparse.id.«i» le' =
        some (.Vint (ir ((Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) : Nat))) →
      Q.normal E0 empty_env le' m) :
    Wp xi ge f (.Ssequence (sk (.Sset sparse.id.«i» (ci 0 tint))) firstLoop) Q empty_env le m := by
  have hna := hI.nact
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  let p := fun i => decide (s.ptn (s.act i).toNat ≤ C.P.level)
  have hft : Sparse.RefineSg.firstTrivial C.P s = (List.range (min s.nactive 10)).find? p := rfl
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ i, i ≤ min s.nactive 10 ∧ v = 10 - i ∧ (∀ j < i, p j = false) ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ Frame [sparse.id.«i», idOf 705] le le'
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ i, i < min s.nactive 10 ∧ v = 10 - i ∧ (∀ j < i + 1, p j = false) ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ Frame [sparse.id.«i», idOf 705] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := 10 - 0) ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, fun j hj => by omega, temps_gss _ _ _,
      Frame.set' (Frame.refl _ _) (by simp) _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, i, hi1, rfl, hlt, hit, hfr⟩
    have hF' := hF.frame hfr
    have hT' := hT.frame hfr
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hit, hT'.nactive, typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := (s.nactive : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfr1 : ∀ x : val, Frame [sparse.id.«i», idOf 705] le (PTree.set (idOf 705) x le') :=
      fun x => Frame.set' hfr (by simp) x
    have hit1 : ∀ x : val, PTree.get sparse.id.«i» (PTree.set (idOf 705) x le') = some (.Vint (ir i)) :=
      fun x => by rw [temps_gso (i := sparse.id.«i») (j := idOf 705)]; exact hit
    by_cases hc : i < min s.nactive 10
    · simp only [show (i : Int) < s.nactive by omega, decide_true, ite_true]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, hit, typeof, cop]
      rw [ir_lt (a := (i : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
      simp only [cast_bool, decide_eq_true (show (i : Int) < 10 by omega), E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, ite_true]
      apply wp_skip
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_if_eval
      rw [Exec.evalExpr, eval_ptnAct (hF.frame (hfr1 _)) hM hD hI (by omega) (hit1 _)]
      simp only [Exec.evalExpr]
      rw [temps_gso (i := sparse.id.«level») (j := idOf 705), hF'.level]
      simp only [typeof, cop]
      rw [ir_lt hD.lev (hI.ptn _)]
      by_cases hp : s.ptn (s.act i).toNat ≤ C.P.level
      · rw [ite_eq_left (by simp; omega)]
        apply wp_break
        have hf : Sparse.RefineSg.firstTrivial C.P s = some i := by
          rw [hft]; exact find_range hc (by simp [p, hp]) hlt
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hf]; exact hit1 _)
      · rw [ite_eq_right (by simp; omega)]
        apply wp_skip
        refine ⟨by simp, rfl, rfl, i, hc, rfl, fun j hj => ?_, hit1 _, hfr1 _⟩
        rcases Nat.lt_or_ge j i with h | h
        · exact hlt j h
        · have : j = i := by omega
          subst this; simp [p, hp]
    · have hf : Sparse.RefineSg.firstTrivial C.P s = none := by
        rw [hft]; exact find_range_none (fun j hj => hlt j (by omega))
      have hgd : (Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) = i := by
        rw [hf]; simp; omega
      by_cases hna' : i < s.nactive
      · simp only [show (i : Int) < s.nactive by omega, decide_true, ite_true]
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip
        apply wp_set_eval
        simp only [Exec.evalExpr, hit, typeof, cop]
        rw [ir_lt (a := (i : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
        simp only [cast_bool, decide_eq_false (show ¬ (i : Int) < 10 by omega), E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
        apply wp_break
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hgd]; exact hit1 _)
      · simp only [show ¬ (i : Int) < s.nactive by omega, decide_false, Bool.false_eq_true, ite_false]
        apply wp_set_eval
        simp only [Exec.evalExpr, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
        apply wp_break
        simp only [E0_append]
        exact hQ _ (hfr1 _) (by rw [hgd]; exact hit1 _)
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, i, hi1, rfl, hlt, hit, hfr⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hit, typeof, cop, ir_add]
    refine ⟨10 - (i + 1), by omega, by simp, rfl, rfl, i + 1, by omega, rfl, hlt, ?_, Frame.set' hfr (by simp) _⟩
    rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]

theorem of_bool_true : Val.of_bool true = .Vint (Lib.Integers.Int.repr (zOfInt 1)) := rfl

theorem cast_int_self (i : Lib.Integers.int) (m : mem) :
    Cfrontend.Cop.sem_cast (.Vint i) tint tint m = some (.Vint i) := rfl

theorem wp_sel {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hT : StT le s) (hI : Inv C.P s)
    (hg : 0 < s.nactive)
    (hit : PTree.get sparse.id.«i» le =
        some (.Vint (ir ((Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) : Nat))))
    (hQ : ∀ le' m', Fix C le' → StT le' (selectSt C.P s).2.2 →
      PTree.get sparse.id.«isplit» le' = some (.Vint (ir ((selectSt C.P s).1 : Nat))) →
      PTree.get sparse.id.«trivsplit» le' = some (Val.of_bool (selectSt C.P s).2.1) →
      MemOk C m' (selectSt C.P s).2.2 → Q.normal E0 empty_env le' m') :
    Wp xi ge f selS Q empty_env le m := by
  have hna := hI.nact
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hact : ∀ (le' : temp_env) (y : ident) (k : Nat), Fix C le' → k < s.nactive →
      PTree.get y le' = some (.Vint (ir k)) →
      Exec.evalExpr ge empty_env le' m (ix sparse.id.«act» (tv y)) = some (.Vint (ir ((s.act k).toNat : Nat))) := by
    intro le' y k hF' hk hy
    rw [eval_ix hM.aq hn hF'.aq (c := k) (by omega) (by simp only [Exec.evalExpr, hy]) rfl]
    simp only [RefineCells.I32, Int.toNat_of_nonneg (hI.act k hk).1]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip
  apply wp_if_eval
  simp only [Exec.evalExpr, hit, hT.nactive, typeof, cop]
  have hle : (Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) ≤ min s.nactive 10 := by
    cases h : Sparse.RefineSg.firstTrivial C.P s with
    | none => simp
    | some j => have := first_some h; simp; omega
  generalize hgd : (Sparse.RefineSg.firstTrivial C.P s).getD (min s.nactive 10) = i at hit hle ⊢
  rw [ir_lt (a := (i : Int)) (b := (s.nactive : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hfa := hI.act (s.nactive - 1) (by omega)
  have hsub : ((s.nactive : Int) - 1) = ((s.nactive - 1 : Nat) : Int) := by omega
  cases hft : Sparse.RefineSg.firstTrivial C.P s with
  | some j =>
    have hj := first_some hft
    rw [hft] at hgd; simp only [Option.getD_some] at hgd; subst j
    have hsel : selectSt C.P s = ((s.act i).toNat, true,
        { s with act := Sparse.RefineSg.upd s.act i (s.act (s.nactive - 1)), nactive := s.nactive - 1 }) := by
      simp [selectSt, hft]
    rw [hsel] at hQ
    simp only [show (i : Int) < s.nactive by omega, decide_true, ite_true]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, hit, typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    simp only [cast_bool, decide_eq_true (show (i : Int) < 10 by omega), E0_append]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, ite_true]
    -- trivsplit = 1
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_set_eval
    simp only [Exec.evalExpr, E0_append]
    -- isplit = act[i]
    let le1 := PTree.set sparse.id.«trivsplit» (.Vint (Lib.Integers.Int.repr (zOfInt 1)))
      (PTree.set (idOf 708) (Val.of_bool true) le)
    have hfr1 : Frame [idOf 708, sparse.id.«trivsplit»] le le1 :=
      Frame.set' (Frame.set' (Frame.refl _ _) (by simp) _) (by simp) _
    have hF1 := hF.frame hfr1
    have hit1 : PTree.get sparse.id.«i» le1 = some (.Vint (ir i)) := by
      rw [temps_gso (i := sparse.id.«i») (j := sparse.id.«trivsplit»),
        temps_gso (i := sparse.id.«i») (j := idOf 708)]; exact hit
    adv
    apply wp_set_eval
    rw [hact le1 _ i hF1 (by omega) hit1]
    adv
    apply wp_set_eval
    simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss, hT.nactive, typeof, cop, ir_sub,
      cast_int_self]
    rw [hsub]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, E0_append]
    refine wp_storeI (ge := ge) hM.aq hn (by tget; exact hF.aq) (c := i) (by omega)
      (by simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss]; exact hit) rfl
      (x := s.act (s.nactive - 1))
      (eval_ix hM.aq hn (by tget; exact hF.aq) (c := s.nactive - 1) (by omega)
        (by simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss]) rfl) rfl ?_
    intro m' hst harr
    have hM' := hM.setAq (by omega : i < C.P.n) hst harr
    refine hQ _ m' (hF.frame (xs := [idOf 708, sparse.id.«trivsplit», sparse.id.«isplit», idOf 706,
      sparse.id.«nactive»]) (by frm)) ⟨by tget, by tget; exact hT.numcells, by tget; exact hT.mv1,
      by tget; exact hT.mv2, by tget; exact hT.longcode⟩ (by tget) (by tget; rfl) (hM'.scal (s.nactive - 1) s.longcode s.numcells s.mv1 s.mv2)
  | none =>
    rw [hft] at hgd; simp only [Option.getD_none] at hgd; subst hgd
    have hsel : selectSt C.P s = ((s.act (s.nactive - 1)).toNat,
        decide (s.ptn (s.act (s.nactive - 1)).toNat ≤ C.P.level), { s with nactive := s.nactive - 1 }) := by
      simp [selectSt, hft]
    rw [hsel] at hQ
    have hB : ∀ le' : temp_env, Fix C le' → StT le' s → Frame [idOf 708] le le' →
        Wp xi ge f
          (.Ssequence (.Ssequence (.Ssequence
            (sk (.Sset (idOf 707) (.Ecast (.Ebinop .Osub (tv sparse.id.«nactive») (ci 1 tint) tint) tint)))
            (.Sset sparse.id.«nactive» (tv (idOf 707))))
            (.Sset sparse.id.«isplit» (ix sparse.id.«act» (tv (idOf 707)))))
            (sk (.Sset sparse.id.«trivsplit» (.Ebinop .Ole (ix sparse.id.«ptn» (tv sparse.id.«isplit»))
              (tv sparse.id.«level») tint))))
          Q empty_env le' m := by
      intro le' hF' hT' hfr
      adv
      apply wp_set_eval
      simp (disch := decide) only [Exec.evalExpr, temps_gso, hT'.nactive, typeof, cop, ir_sub, cast_int_self]
      rw [hsub]
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss]
      apply wp_set_eval
      rw [hact _ _ (s.nactive - 1) (hF'.frame (xs := [idOf 707, sparse.id.«nactive»]) (by frm)) (by omega)
        (by tget)]
      adv
      apply wp_set_eval
      have hpe : ∀ le2 : temp_env, PTree.get sparse.id.«ptn» le2 = some (.Vptr C.bptn C.optn) →
          PTree.get sparse.id.«isplit» le2 = some (.Vint (ir ((s.act (s.nactive - 1)).toNat : Nat))) →
          Exec.evalExpr ge empty_env le2 m (ix sparse.id.«ptn» (tv sparse.id.«isplit»)) =
            some (.Vint (ir (s.ptn (s.act (s.nactive - 1)).toNat))) := fun le2 hp hi =>
        eval_ix hM.ptn hn hp (c := (s.act (s.nactive - 1)).toNat) (by omega)
          (by simp only [Exec.evalExpr, hi]) rfl
      rw [Exec.evalExpr, hpe _ ?hp ?hi]
      case hp => tget; exact hF'.ptn
      case hi => tget
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«level» _ = some (.Vint (ir C.P.level)) by tget; exact hF'.level]
      simp only [RefineCells.I32, typeof, cop]
      rw [ir_lt hD.lev (hI.ptn _)]
      refine hQ _ m (hF'.frame (xs := [idOf 707, sparse.id.«nactive», sparse.id.«isplit»,
        sparse.id.«trivsplit»]) (by frm)) ⟨by tget, by tget; exact hT'.numcells, by tget; exact hT'.mv1,
        by tget; exact hT'.mv2, by tget; exact hT'.longcode⟩ (by tget) ?_
        (hM.scal (s.nactive - 1) s.longcode s.numcells s.mv1 s.mv2)
      tget
      rw [show (!decide (C.P.level < s.ptn (s.act (s.nactive - 1)).toNat)) =
          decide (s.ptn (s.act (s.nactive - 1)).toNat ≤ C.P.level) by
        by_cases h : s.ptn (s.act (s.nactive - 1)).toNat ≤ C.P.level <;> simp [h] <;> omega]
    by_cases hna' : min s.nactive 10 < s.nactive
    · simp only [show ((min s.nactive 10 : Nat) : Int) < s.nactive by omega, decide_true, ite_true]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_set_eval
      simp only [Exec.evalExpr, hit, typeof, cop]
      rw [ir_lt (a := ((min s.nactive 10 : Nat) : Int)) (b := 10) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
      simp only [cast_bool, decide_eq_false (show ¬ ((min s.nactive 10 : Nat) : Int) < 10 by omega), E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
      exact hB _ (hF.frame (xs := [idOf 708]) (by frm)) (hT.frame (xs := [idOf 708]) (by frm)) (by frm)
    · simp only [show ¬ ((min s.nactive 10 : Nat) : Int) < s.nactive by omega, decide_false,
        Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr, E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      exact hB _ (hF.frame (xs := [idOf 708]) (by frm)) (hT.frame (xs := [idOf 708]) (by frm)) (by frm)

/-- `NV_SGDEL(isplit)`. -/
theorem wp_del {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {c : Nat} (hc : c < C.P.n)
    (hit : PTree.get sparse.id.«isplit» le = some (.Vint (ir c)))
    (hQ : ∀ m', MemOk C m' { s with active := Sparse.RefineSg.delElt s.active c } →
      Q.normal E0 empty_env le m') :
    Wp xi ge f (sk (.Sassign (aword (tv sparse.id.«isplit»))
      (.Ebinop .Oand (aword (tv sparse.id.«isplit»))
        (.Eunop .Onotint (nvBit (tv sparse.id.«isplit»)) tulong) tulong))) Q empty_env le m := by
  have hm : C.P.m < 2147483648 := by have := hD.m_lt; omega
  have hc64 : c / 64 < C.P.m := by have := hD.n_le; omega
  have hc' : c < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ha : Exec.evalExpr ge empty_env le m (tv sparse.id.«isplit») = some (.Vint (ir c)) := by
    simp only [Exec.evalExpr, hit]
  adv
  exact wp_storeA hM.as hm hF.as hc64 hc' ha rfl (eval_andnA hM.as hm hF.as hc64 hc' ha rfl) rfl
    fun m' hst harr => hQ m' (hM.setAs hc64 hst harr)

end NautyVerified.Proofs.RefineSg
