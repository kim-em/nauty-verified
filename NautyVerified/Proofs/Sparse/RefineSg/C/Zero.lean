import NautyVerified.Proofs.Sparse.RefineSg.C.TrivHits

/-!
# Zeroing a cell's hit counts

`wp_zeroLoop`: `do { hits[lab[k]] = 0; } while (ptn[k++] > level);` runs `zeroCell`.
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

theorem ir_i32 (x : Int) : ir (Sparse.RefineSg.i32 x) = ir x := by
  apply bv32_inj.1
  rw [bv32_ir, bv32_ir]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, Sparse.RefineSg.i32]
  omega

theorem i32_inInt (x : Int) : InInt (Sparse.RefineSg.i32 x) := by
  simp only [Sparse.RefineSg.i32]; omega

theorem Inv.setHits {P : Par} {s : St} (h : Inv P s) (c : Nat) {x : Int} (hx : InInt x) :
    Inv P { s with hits := Sparse.RefineSg.upd s.hits c x } := by
  refine { h with hits := fun i => ?_ }
  show InInt (Sparse.RefineSg.upd s.hits c x i)
  simp only [Sparse.RefineSg.upd]; split
  · exact hx
  · exact h.hits i

theorem zeroCell_inI (P : Par) (lab ptn : Nat → Int) :
    ∀ f k (h : Nat → Int), (∀ i, InInt (h i)) → ∀ i, InInt (Sparse.RefineSg.zeroCell P lab ptn f k h i) := by
  intro f
  induction f with
  | zero => intro k h hh; exact hh
  | succ f ih =>
    intro k h hh
    have hh' : ∀ i, InInt (Sparse.RefineSg.upd h (lab k).toNat 0 i) := fun i => by
      simp only [Sparse.RefineSg.upd]; split
      · exact ⟨by decide, by decide⟩
      · exact hh i
    simp only [Sparse.RefineSg.zeroCell]
    split
    · exact ih _ _ hh'
    · exact hh'

/-- `lab[k]`, as an index. -/
theorem eval_labY {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) (hO : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {y : ident} {i : Nat} (hi : i < C.P.n) (hit : PTree.get y le = some (.Vint (ir i))) :
    Exec.evalExpr ge e le m (ix sparse.id.«lab» (tv y)) =
      some (.Vint (ir ((s.lab i).toNat : Nat))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  rw [eval_ix hM.lab hn hF.lab hi (by simp only [Exec.evalExpr, hit]) rfl]
  simp only [RefineCells.I32, Int.toNat_of_nonneg (hO i hi).1]

/-- The zeroing run of a cell from `k = c`. -/
theorem wp_zeroLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {c : Nat} (hc : c < C.P.n)
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir c)))
    (hQ : ∀ le' m', Frame [sparse.id.«k», idOf 714] le le' →
      MemOk C m' { s with hits := Sparse.RefineSg.zeroCell C.P s.lab s.ptn (C.P.n - c) c s.hits } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f zeroLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.zeroCell C.P s.lab s.ptn (C.P.n - c) c s.hits = r at hQ
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i g : Nat) (h : Nat → Int), i < C.P.n ∧ C.P.n - i ≤ g ∧ v = C.P.n - i ∧
      Sparse.RefineSg.zeroCell C.P s.lab s.ptn g i h = r ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir i)) ∧ MemOk C m' { s with hits := h } ∧
      Frame [sparse.id.«k», idOf 714] le le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (i g : Nat) (h : Nat → Int), i < C.P.n ∧ C.P.n - i ≤ g + 1 ∧ v = C.P.n - i ∧
      Sparse.RefineSg.zeroCell C.P s.lab s.ptn (g + 1) i h = r ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir i)) ∧
      MemOk C m' { s with hits := Sparse.RefineSg.upd h (s.lab i).toNat 0 } ∧
      Frame [sparse.id.«k», idOf 714] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := C.P.n - c) ⟨rfl, rfl, c, C.P.n - c, s.hits, hc, Nat.le_refl _, rfl, hr, hkt,
      hM, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, h, hi2, hg, rfl, hrun, hkt', hM', hfr⟩
    have hF' := hF.frame hfr
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    have hlc : (s.lab i).toNat < C.P.n := by have := hI.lab i hi2; omega
    refine wp_storeI hM'.hits hn hF'.hits hlc
      (eval_labY (s := { s with hits := h }) hF' hM' hD hI.lab hi2 hkt') rfl (x := 0)
      (by simp only [Exec.evalExpr]) rfl ?_
    intro m2 hst2 harr2
    exact ⟨by simp, rfl, i, g, h, hi2, hg, rfl, hrun, hkt', hM'.setHits hlc hst2 harr2, hfr⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, h, hi2, hg, rfl, hrun, hkt', hM2, hfr⟩
    have hF' := hF.frame hfr
    simp only [Sparse.RefineSg.zeroCell] at hrun
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hkt', E0_append]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
    apply wp_if_eval
    have hpe := eval_ix (ge := sge) (e := empty_env)
      (le := PTree.set sparse.id.«k» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 714) (.Vint (ir i)) le'))
      hM2.ptn hn (by rw [temps_gso (i := sparse.id.«ptn») (j := sparse.id.«k»),
        temps_gso (i := sparse.id.«ptn») (j := idOf 714)]; exact hF'.ptn)
      (a := tv (idOf 714)) (c := i) hi2
      (by simp only [Exec.evalExpr]; rw [temps_gso, temps_gss]) rfl
    rw [Exec.evalExpr, hpe]
    simp only [Exec.evalExpr]
    rw [temps_gso (i := sparse.id.«level») (j := sparse.id.«k»),
      temps_gso (i := sparse.id.«level») (j := idOf 714), hF'.level]
    simp only [RefineCells.I32, typeof, cop]
    rw [ir_lt hD.lev (hI.ptn i)]
    have hfr2 : Frame [sparse.id.«k», idOf 714] le
        (PTree.set sparse.id.«k» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 714) (.Vint (ir i)) le')) :=
      Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
    by_cases hgt : C.P.level < s.ptn i
    · rw [ite_eq_left (by simpa using hgt)]
      simp only [hgt, ite_true] at hrun
      have hi3 : i + 1 < C.P.n := by
        have := hI.last
        rcases Nat.lt_or_ge (i + 1) C.P.n with h | h
        · exact h
        · have : i = C.P.n - 1 := by omega
          subst this; omega
      apply wp_skip
      refine ⟨C.P.n - (i + 1), by omega, by simp, rfl, i + 1, g, _, hi3, by omega, rfl, hrun,
        ?_, hM2, hfr2⟩
      rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]
    · rw [ite_eq_right (by simpa using hgt)]
      simp only [hgt, ite_false] at hrun
      apply wp_break
      subst hrun
      exact hQ _ _ hfr2 hM2

end NautyVerified.Proofs.RefineSg
