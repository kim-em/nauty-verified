import NautyVerified.Proofs.Sparse.RefineSg.C.NtSort

/-!
# `sortindirect`'s partition step and stack loop

`MemOk.setStk`/`wp_stkStore`/`eval_stkI` (the struct's `stk`), `wp_pushIf` (one guarded
push), `wp_partStep` (`partStepS` against `partStep`), `wp_sortLoop` (`sortLoop` against
`sortLoop`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base fofs_unsigned I32)

variable {xi : ExternalCalls}

theorem base160 : base (fofs 160) = 160 := by
  unfold base; rw [fofs_unsigned (by decide), intOfZ_zOfInt]; rfl

theorem MemOk.setStk {C : Ctx} {m m' : mem} {s : St} (h : MemOk C m s) {c : Nat} (hc : c < 80) {x : Int}
    (hst : Mem.store .Mint32 m C.bs (elemOfs .Mint32 (base (fofs 160)) c) (.Vint (ir x)) = some m')
    (harr : ArrayAt m' .Mint32 C.bs (base (fofs 160)) (Logic.upd (I32 s.stk) c (.Vint (ir x))) 80) :
    MemOk C m' { s with stk := Sparse.RefineSg.upd s.stk c x } := by
  have hu := RefineCells.unch_of hst
  have h4 : csize .Mint32 = 4 := by decide
  rw [base160] at hst harr
  have hin := RefineCells.inW (ls := C.locs) (l := ⟨C.bs, otail, 12 + 4 * 80 + 8 * 64, true, false⟩)
    (by simp [Ctx.locs]) rfl (o := 160 + csize .Mint32 * c) (sz := size_chunk_nat .Mint32)
    (by dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt, h4]; omega)
    (by dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt, h4,
          show size_chunk_nat .Mint32 = 4 by decide]; omega)
  exact ⟨h.agrees.store hst hin, h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne),
    RefineCells.actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne),
    h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne),
    h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne),
    upd_I32' s.stk c x ▸ harr, tail_store h.tail hst,
    bm_store h.bm hst (.inr (by
      simp only [elemOfs, intOfZ_zOfInt, h4, show size_chunk_nat .Mint32 = 4 by decide]; omega))⟩

/-- `stk[a] = rhs`. -/
theorem wp_stkStore {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) {a rhs : expr} {c : Nat} (hc : c < 80) {x : Int}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hr : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', MemOk C m' { s with stk := Sparse.RefineSg.upd s.stk c x } → Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix sparse.id.«stk» a) rhs) Q empty_env le m :=
  wp_storeI (by rw [base160]; exact hM.stk) (by decide) hF.stk hc ha hty hr hrty
    fun m' hst harr => hQ m' (hM.setStk hc hst harr)

/-- `stk[a]`. -/
theorem eval_stkI {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) {a : expr} {c : Nat} (hc : c < 80)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr sge e le m (ix sparse.id.«stk» a) = some (.Vint (ir (s.stk c))) := by
  rw [eval_ix (by rw [base160]; exact hM.stk) (by decide) hF.stk hc ha hty]

theorem eval_2t {e : env} {le : temp_env} {m : mem} {t : Nat}
    (h : PTree.get sparse.id.«top» le = some (.Vint (ir (t : Int)))) :
    Exec.evalExpr sge e le m (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint) =
      some (.Vint (ir ((2 * t : Nat) : Int))) := by
  simp only [Exec.evalExpr, h, typeof, cop, ir_mul]; exact ir_congr (by omega)

theorem eval_2t1 {e : env} {le : temp_env} {m : mem} {t : Nat}
    (h : PTree.get sparse.id.«top» le = some (.Vint (ir (t : Int)))) :
    Exec.evalExpr sge e le m (.Ebinop .Oadd (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint) (ci 1 tint) tint) =
      some (.Vint (ir ((2 * t + 1 : Nat) : Int))) := by
  simp only [Exec.evalExpr, h, typeof, cop, ir_mul, ir_add]; exact ir_congr (by omega)

/-- `stk[2*top] = e1; stk[2*top+1] = e2; ++top;` -/
abbrev pushE (e1 e2 : expr) : statement :=
  .Ssequence (sk (.Sassign (ix sparse.id.«stk» (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint)) e1))
    (.Ssequence
      (sk (.Sassign (ix sparse.id.«stk»
        (.Ebinop .Oadd (.Ebinop .Omul (ci 2 tint) (tv sparse.id.«top») tint) (ci 1 tint) tint)) e2))
      (incr sparse.id.«top»))

/-- `if (len > 1) push(off, len);` against `pushIf`. -/
theorem wp_pushIf {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) {t : Nat} {e1 : expr} {off len : Int}
    (htop : PTree.get sparse.id.«top» le = some (.Vint (ir (t : Int))))
    (h1 : ∀ m', Exec.evalExpr sge empty_env le m' e1 = some (.Vint (ir off))) (ht1 : typeof e1 = tint)
    {y : ident} (hy : PTree.get y le = some (.Vint (ir len))) (hlen : InInt len)
    {r : (Nat → Int) × Nat}
    (hr : Sparse.RefineSg.pushIf (some (s.stk, t)) off len = some r)
    (hQ : ∀ le' m', Frame [sparse.id.«top»] le le' →
      PTree.get sparse.id.«top» le' = some (.Vint (ir (r.2 : Int))) →
      MemOk C m' { s with stk := r.1 } → Q.normal E0 empty_env le' m') :
    Wp xi sge f (sk (.Sifthenelse (.Ebinop .Ogt (tv y) (ci 1 tint) tint) (pushE e1 (tv y)) .Sskip))
      Q empty_env le m := by
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hy, typeof, cop]
  rw [ir_lt (a := 1) (b := len) (by decide) hlen]
  simp only [Sparse.RefineSg.pushIf] at hr
  by_cases hg : len > 1
  · simp only [show (1 : Int) < len from hg, decide_true, ite_true]
    rw [if_pos hg] at hr
    unfold Sparse.RefineSg.push at hr
    split at hr
    · rename_i ht40
      simp only [Option.some.injEq] at hr
      subst hr
      adv
      refine wp_stkStore hF hM (c := 2 * t) (by omega) (eval_2t htop) rfl (h1 m) ht1 ?_
      intro m1 hM1
      adv
      refine wp_stkStore (s := { s with stk := Sparse.RefineSg.upd s.stk (2 * t) off }) hF hM1 (c := 2 * t + 1)
        (by omega) (eval_2t1 htop) rfl (eval_tv hy) rfl ?_
      intro m2 hM2
      adv
      refine wp_inc htop ?_
      exact hQ _ _ (Frame.set' (Frame.refl _ _) (by simp) _) (by rw [temps_gss]; exact ir_congr (by omega)) hM2
    · cases hr
  · simp only [show ¬ (1 : Int) < len from hg, decide_false, Bool.false_eq_true, ite_false]
    rw [if_neg hg] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    apply wp_skip
    exact hQ _ _ (Frame.refl _ _) htop hM

/-- `simp` through the temporaries and the integer operations, with extra facts. -/
macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (disch := decide) only [Exec.evalExpr, temps_gso,
  temps_gss, typeof, cop, ir_add, ir_sub, cast_int_self, $ts,*])

/-- `ev`, then close `some (ir a) = some (ir b)` by `omega`. -/
macro "evq" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| ((ev [$ts,*]) <;>
  first | rfl | exact ir_congr (by (try dsimp only); omega)))

theorem wp_ifgt {f : function} {Q : Post} {le : temp_env} {m : mem} {a b : expr} {s1 s2 : statement}
    (x y : Int) (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir x)))
    (hb : Exec.evalExpr sge empty_env le m b = some (.Vint (ir y))) (hta : typeof a = tint) (htb : typeof b = tint)
    (hx : InInt x) (hy : InInt y)
    (h1 : y < x → Wp xi sge f s1 Q empty_env le m) (h2 : ¬ y < x → Wp xi sge f s2 Q empty_env le m) :
    Wp xi sge f (.Sifthenelse (.Ebinop .Ogt a b tint) s1 s2) Q empty_env le m := by
  apply wp_if_eval
  rw [Exec.evalExpr, ha, hb, hta, htb]
  simp only [cop]
  rw [ir_lt hy hx]
  by_cases h : y < x
  · simp only [h, decide_true, ite_true]; exact h1 h
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact h2 h

theorem pivot_in {y lab : Nat → Int} (hy : ∀ i, InInt (y i)) (x0 nn : Nat) :
    InInt (Sparse.RefineSg.pivot y lab x0 nn) := by
  unfold Sparse.RefineSg.pivot
  split
  · exact med3_in (hy _) (hy _) (hy _)
  · exact med3_in (med3_in (hy _) (hy _) (hy _)) (med3_in (hy _) (hy _) (hy _)) (med3_in (hy _) (hy _) (hy _))

abbrev psIds : List ident :=
  pvIds ++ [idOf 739, sparse.id.«xb», sparse.id.«xa», idOf 740, sparse.id.«xd», sparse.id.«xc»] ++ plIds ++
  [sparse.id.«sa», sparse.id.«ba», sparse.id.«s», sparse.id.«xl», sparse.id.«xh», sparse.id.«t1», sparse.id.«sd»,
   sparse.id.«dc», sparse.id.«top»]

theorem Frame.sub {xs ys : List ident} {le le' : temp_env} (h : Frame xs le le')
    (hs : ∀ z ∈ xs, z ∈ ys := by decide) : Frame ys le le' :=
  RefineCells.Frame.mono h hs

theorem wp_ifSet {f : function} {Q : Post} {le : temp_env} {m : mem} {a b e1 e2 : expr} {z : ident}
    (x y : Int) (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir x)))
    (hb : Exec.evalExpr sge empty_env le m b = some (.Vint (ir y))) (hta : typeof a = tint) (htb : typeof b = tint)
    (hx : InInt x) (hy : InInt y) {v1 v2 v : val}
    (h1 : Exec.evalExpr sge empty_env le m e1 = some v1) (h2 : Exec.evalExpr sge empty_env le m e2 = some v2)
    (hv : (if y < x then v1 else v2) = v) (hQ : Q.normal E0 empty_env (PTree.set z v le) m) :
    Wp xi sge f (.Sifthenelse (.Ebinop .Ogt a b tint) (sk (.Sset z e1)) (sk (.Sset z e2))) Q empty_env le m := by
  refine wp_ifgt x y ha hb hta htb hx hy (fun h => ?_) (fun h => ?_)
  · rw [if_pos h] at hv; subst hv
    adv
    exact wp_setE h1 hQ
  · rw [if_neg h] at hv; subst hv
    adv
    exact wp_setE h2 hQ

/-- One partition step of `lab[x0..x0+nn-1]`, `nn >= 11`. -/
theorem wp_partStep {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn t : Nat}
    (hs : x0 + nn ≤ C.P.n) (h11 : 11 ≤ nn)
    (hx0 : PTree.get sparse.id.«x0» le = some (.Vint (ir (x0 : Int))))
    (hnn : PTree.get sparse.id.«nn» le = some (.Vint (ir (nn : Int))))
    (htop : PTree.get sparse.id.«top» le = some (.Vint (ir (t : Int))))
    {r : (Nat → Int) × (Nat → Int) × Nat}
    (hr : Sparse.RefineSg.partStep s.hits x0 nn s.lab s.stk t = some r)
    (hQ : ∀ le' m', Frame psIds le le' → PTree.get sparse.id.«top» le' = some (.Vint (ir (r.2.2 : Int))) →
      MemOk C m' { s with lab := r.1, stk := r.2.1 } → Q.normal E0 empty_env le' m') :
    Wp xi sge f partStepS Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hl : LabOK C.P.n s.lab := ⟨hI.lab, hI.labI⟩
  unfold Sparse.RefineSg.partStep at hr
  dsimp only at hr
  generalize hv : Sparse.RefineSg.pivot s.hits s.lab x0 nn = v at hr
  have hvI : InInt v := hv ▸ pivot_in hI.hits x0 nn
  have hp0 : PartOK C.P.n x0 nn ⟨s.lab, 0, 0, (nn : Int) - 1, (nn : Int) - 1⟩ :=
    ⟨hl, hs, Int.le_refl _, Int.le_refl _, by dsimp only; omega, Int.le_refl _, Int.le_refl _⟩
  obtain ⟨hP1, hP2⟩ := partLoop_ok hn s.hits x0 nn v (nn + 1) _ hp0 (by dsimp only; omega)
  generalize hP : Sparse.RefineSg.partLoop s.hits x0 nn v (nn + 1) ⟨s.lab, 0, 0, (nn : Int) - 1, (nn : Int) - 1⟩ = P
    at hr hP1 hP2
  have := hP1.a0; have := hP1.ab; have := hP1.bc; have := hP1.cd; have := hP1.dn
  generalize hs1 : (if P.xb - P.xa > P.xa then P.xa else P.xb - P.xa) = S1 at hr
  generalize hs2 : (if P.xd - P.xc > (nn : Int) - 1 - P.xd then (nn : Int) - 1 - P.xd else P.xd - P.xc) = S2 at hr
  have q1 : 0 ≤ S1 ∧ S1 ≤ P.xa ∧ S1 ≤ P.xb - P.xa := by rw [← hs1]; split <;> omega
  have q2 : 0 ≤ S2 ∧ S2 ≤ P.xd - P.xc ∧ S2 ≤ (nn : Int) - 1 - P.xd := by rw [← hs2]; split <;> omega
  have L1 := swapRun_ok hn x0 (x0 + (P.xb - S1).toNat) S1.toNat 0 P.lab hP1.lab (by omega) (by omega)
  have L2 := swapRun_ok hn (x0 + P.xb.toNat) (x0 + nn - S2.toNat) S2.toNat 0 _ L1 (by omega) (by omega)
  generalize hl1 : Sparse.RefineSg.swapRun x0 (x0 + (P.xb - S1).toNat) S1.toNat 0 P.lab = lab1 at hr L2
  generalize hl2 : Sparse.RefineSg.swapRun (x0 + P.xb.toNat) (x0 + nn - S2.toNat) S2.toNat 0 lab1 = lab2 at hr
  -- the pivot
  seq1
  refine wp_pivotS hF hM hD hI hl hs h11 hx0 hnn ?_
  intro le1 hf1 hpv1
  rw [hv] at hpv1
  have gx : PTree.get sparse.id.«x0» le1 = some (.Vint (ir (x0 : Int))) := (hf1 _ (by decide)).trans hx0
  have gn : PTree.get sparse.id.«nn» le1 = some (.Vint (ir (nn : Int))) := (hf1 _ (by decide)).trans hnn
  have gt : PTree.get sparse.id.«top» le1 = some (.Vint (ir (t : Int))) := (hf1 _ (by decide)).trans htop
  have hF1 := hF.frame hf1
  -- the cursors
  adv
  apply wp_set_eval
  ev [gx]
  refine wp_setv (v := .Vint (ir (x0 : Int))) (by tget) ?_
  refine wp_setv (v := .Vint (ir (x0 : Int))) (by tget) ?_
  adv
  apply wp_set_eval
  ev [gx, gn]
  refine wp_setv (v := .Vint (ir ((x0 : Int) + ((nn : Int) - 1)))) (by tget) ?_
  refine wp_setv (v := .Vint (ir ((x0 : Int) + ((nn : Int) - 1)))) (by tget) ?_
  adv
  refine wp_partLoop (p := ⟨s.lab, 0, 0, (nn : Int) - 1, (nn : Int) - 1⟩) (g0 := nn + 1) hF1.st.st.st.st.st.st hD hI hM
    hp0 (by dsimp only; omega) ⟨by gq, by gq, by gq, by gq⟩ hvI (by tget; exact hpv1) ?_
  intro le3 m3 hfr3 hT3 hM3
  rw [hP] at hT3 hM3
  have hf3 : Frame psIds le le3 := by
    intro z hz
    rw [hfr3 z (nmem_sub (by decide) hz)]
    repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    exact hf1 z (nmem_sub (by decide) hz)
  have hF3 := hF.frame hf3
  have gx3 : PTree.get sparse.id.«x0» le3 = some (.Vint (ir (x0 : Int))) := (hf3 _ (by decide)).trans hx0
  have gn3 : PTree.get sparse.id.«nn» le3 = some (.Vint (ir (nn : Int))) := (hf3 _ (by decide)).trans hnn
  have gt3 : PTree.get sparse.id.«top» le3 = some (.Vint (ir (t : Int))) := by
    rw [hfr3 _ (by decide)]; tget; exact gt
  -- the left exchange
  adv
  refine wp_setE (v := .Vint (ir P.xa)) (by evq [hT3.xa, gx3]) ?_
  adv
  refine wp_setE (v := .Vint (ir (P.xb - P.xa))) (by evq [hT3.xa, hT3.xb]) ?_
  adv
  have ii : ∀ a : Int, -2147483648 ≤ a → a < 2147483648 → InInt a := fun _ h1 h2 => ⟨h1, h2⟩
  have hS1 : ((S1.toNat : Nat) : Int) = S1 := by omega
  refine wp_ifSet (v := .Vint (ir ((S1.toNat : Nat) : Int))) (P.xb - P.xa) P.xa (by evq []) (by evq [])
    rfl rfl (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega)) (by evq []) (by evq [])
    (by rw [hS1, ← hs1]; split <;> rfl) ?_
  dsimp only
  adv
  refine wp_setv (v := .Vint (ir (x0 : Int))) (by tget; exact gx3) ?_
  refine wp_setE (v := .Vint (ir ((x0 + (P.xb - S1).toNat : Nat) : Int))) (by evq [hT3.xb]) ?_
  refine wp_swapRun (s := s) (p := x0) (q := x0 + (P.xb - S1).toNat) (k0 := S1.toNat) hF3.st.st.st.st.st hD hM3 hP1.lab (by omega) (by omega) (by tget) (by tget) (by tget) ?_
  intro le5 m5 hfr5 hM5
  rw [hl1] at hM5
  have hf5 : Frame psIds le le5 := by
    intro z hz
    rw [hfr5 z (nmem_sub (by decide) hz)]
    repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    exact hf3 z hz
  have hF5 := hF.frame hf5
  have gx5 : PTree.get sparse.id.«x0» le5 = some (.Vint (ir (x0 : Int))) := (hf5 _ (by decide)).trans hx0
  have gn5 : PTree.get sparse.id.«nn» le5 = some (.Vint (ir (nn : Int))) := (hf5 _ (by decide)).trans hnn
  have gt5 : PTree.get sparse.id.«top» le5 = some (.Vint (ir (t : Int))) := by
    rw [hfr5 _ (by decide)]; tget; exact gt3
  have gxb5 : PTree.get sparse.id.«xb» le5 = some (.Vint (ir ((x0 : Int) + P.xb))) := by
    rw [hfr5 _ (by decide)]; tget; exact hT3.xb
  have gxc5 : PTree.get sparse.id.«xc» le5 = some (.Vint (ir ((x0 : Int) + P.xc))) := by
    rw [hfr5 _ (by decide)]; tget; exact hT3.xc
  have gxd5 : PTree.get sparse.id.«xd» le5 = some (.Vint (ir ((x0 : Int) + P.xd))) := by
    rw [hfr5 _ (by decide)]; tget; exact hT3.xd
  have gba5 : PTree.get sparse.id.«ba» le5 = some (.Vint (ir (P.xb - P.xa))) := by
    rw [hfr5 _ (by decide)]; tget
  -- the right exchange
  dsimp only
  adv
  refine wp_setE (v := .Vint (ir P.xd)) (by evq [gxd5, gx5]) ?_
  adv
  refine wp_setE (v := .Vint (ir (P.xd - P.xc))) (by evq [gxd5, gxc5]) ?_
  adv
  have hS2 : ((S2.toNat : Nat) : Int) = S2 := by omega
  refine wp_ifSet (v := .Vint (ir ((S2.toNat : Nat) : Int))) (P.xd - P.xc) ((nn : Int) - 1 - P.xd)
    (by evq []) (by evq [gn5]) rfl rfl (ii _ (by omega) (by omega)) (ii _ (by omega) (by omega))
    (by evq [gn5]) (by evq []) (by rw [hS2, ← hs2]; split <;> rfl) ?_
  dsimp only
  adv
  refine wp_setE (v := .Vint (ir ((x0 + P.xb.toNat : Nat) : Int))) (by evq [gxb5]) ?_
  refine wp_setE (v := .Vint (ir ((x0 + nn - S2.toNat : Nat) : Int))) (by evq [gx5, gn5]) ?_
  refine wp_swapRun (s := s) (p := x0 + P.xb.toNat) (q := x0 + nn - S2.toNat) (k0 := S2.toNat)
    hF5.st.st.st.st.st hD hM5 (hl1 ▸ L1) (by omega) (by omega) (by tget) (by tget) (by tget) ?_
  intro le6 m6 hfr6 hM6
  rw [hl2] at hM6
  have hf6 : Frame psIds le le6 := by
    intro z hz
    rw [hfr6 z (nmem_sub (by decide) hz)]
    repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
    exact hf5 z hz
  have hF6 := hF.frame hf6
  have gx6 : PTree.get sparse.id.«x0» le6 = some (.Vint (ir (x0 : Int))) := (hf6 _ (by decide)).trans hx0
  have gn6 : PTree.get sparse.id.«nn» le6 = some (.Vint (ir (nn : Int))) := (hf6 _ (by decide)).trans hnn
  have gt6 : PTree.get sparse.id.«top» le6 = some (.Vint (ir (t : Int))) := by
    rw [hfr6 _ (by decide)]; tget; exact gt5
  have gba6 : PTree.get sparse.id.«ba» le6 = some (.Vint (ir (P.xb - P.xa))) := by
    rw [hfr6 _ (by decide)]; tget; exact gba5
  have gdc6 : PTree.get sparse.id.«dc» le6 = some (.Vint (ir (P.xd - P.xc))) := by
    rw [hfr6 _ (by decide)]; tget
  have hba : InInt (P.xb - P.xa) := ii _ (by omega) (by omega)
  have hdc : InInt (P.xd - P.xc) := ii _ (by omega) (by omega)
  -- the pushes
  dsimp only
  adv
  refine wp_ifgt (P.xb - P.xa) (P.xd - P.xc) (by evq [gba6]) (by evq [gdc6]) rfl rfl hba hdc (fun h => ?_) (fun h => ?_)
  · rw [if_pos (show P.xb - P.xa > P.xd - P.xc from h)] at hr
    cases hq1 : Sparse.RefineSg.pushIf (some (s.stk, t)) (x0 : Int) (P.xb - P.xa) with
    | none => rw [hq1] at hr; cases hr
    | some r1 =>
    obtain ⟨stk1, t1⟩ := r1
    rw [hq1] at hr
    cases hq2 : Sparse.RefineSg.pushIf (some (stk1, t1)) ((x0 : Int) + ((nn : Int) - (P.xd - P.xc))) (P.xd - P.xc) with
    | none => rw [hq2] at hr; cases hr
    | some r2 =>
    rw [hq2] at hr
    have hr' := Option.some.inj hr
    subst hr'
    seq1
    refine wp_pushIf (s := { s with lab := lab2 }) (e1 := tv sparse.id.«x0») hF6 hM6 gt6 (fun _ => by evq [gx6]) rfl gba6 hba hq1 ?_
    intro le7 m7 hfr7 ht7 hM7
    have hf7 := hf6.trans (Frame.sub hfr7)
    dsimp only
    refine wp_pushIf (s := { s with lab := lab2, stk := stk1 }) (hF.frame hf7) hM7 ht7
      (fun _ => by evq [(hf7 _ (by decide)).trans hx0, (hf7 _ (by decide)).trans hnn, (hfr7 _ (by decide)).trans gdc6])
      rfl ((hfr7 _ (by decide)).trans gdc6) hdc hq2 ?_
    intro le8 m8 hfr8 ht8 hM8
    exact hQ _ _ (hf7.trans (Frame.sub hfr8)) ht8 hM8
  · rw [if_neg (show ¬ (P.xb - P.xa > P.xd - P.xc) from h)] at hr
    cases hq1 : Sparse.RefineSg.pushIf (some (s.stk, t)) ((x0 : Int) + ((nn : Int) - (P.xd - P.xc))) (P.xd - P.xc) with
    | none => rw [hq1] at hr; cases hr
    | some r1 =>
    obtain ⟨stk1, t1⟩ := r1
    rw [hq1] at hr
    cases hq2 : Sparse.RefineSg.pushIf (some (stk1, t1)) (x0 : Int) (P.xb - P.xa) with
    | none => rw [hq2] at hr; cases hr
    | some r2 =>
    rw [hq2] at hr
    have hr' := Option.some.inj hr
    subst hr'
    seq1
    refine wp_pushIf (s := { s with lab := lab2 }) hF6 hM6 gt6
      (fun _ => by evq [gx6, gn6, gdc6]) rfl gdc6 hdc hq1 ?_
    intro le7 m7 hfr7 ht7 hM7
    have hf7 := hf6.trans (Frame.sub hfr7)
    dsimp only
    refine wp_pushIf (s := { s with lab := lab2, stk := stk1 }) (e1 := tv sparse.id.«x0») (hF.frame hf7) hM7 ht7
      (fun _ => by evq [(hf7 _ (by decide)).trans hx0]) rfl ((hfr7 _ (by decide)).trans gba6) hba hq2 ?_
    intro le8 m8 hfr8 ht8 hM8
    exact hQ _ _ (hf7.trans (Frame.sub hfr8)) ht8 hM8

end NautyVerified.Proofs.RefineSg
