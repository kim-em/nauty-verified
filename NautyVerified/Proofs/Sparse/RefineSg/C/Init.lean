import NautyVerified.Proofs.Sparse.RefineSg.C.Entry

/-!
# `CELLSTART`

`wp_startRun`: `j = i; do { cst[lab[i]] = j; } while (ptn[i++] > level);` runs `startRun`;
`wp_starts`: `for (i = 0; i < n; )` runs `starts`. Only `cst` changes, so the memory facts
are `MemOk C m {s with cst := c}` for a varying `c`.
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

theorem cast_bool (b : Bool) (m : mem) :
    Cfrontend.Cop.sem_cast (Val.of_bool b) tint tbool m = some (Val.of_bool b) := by
  cases b <;> rfl

theorem bool_val_of_bool (b : Bool) (m : mem) :
    Cfrontend.Cop.bool_val (Val.of_bool b) tint m = some b := by
  cases b <;> rfl

theorem bool_val_zero (m : mem) :
    Cfrontend.Cop.bool_val (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint m = some false := rfl

/-- What `CELLSTART` reads of the state. -/
structure InitOk (P : Par) (s : St) : Prop where
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  ptn : ∀ j, InInt (s.ptn j)

/-- `lab[i]`, as an index. -/
theorem eval_lab {e : env} {le : temp_env} {m : mem} {C : Ctx} {s : St} (hF : Fix C le)
    (hM : MemOk C m s) (hD : Dims C.P) (hO : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {i : Nat} (hi : i < C.P.n) (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i))) :
    Exec.evalExpr ge e le m (ix sparse.id.«lab» (tv sparse.id.«i»)) =
      some (.Vint (ir ((s.lab i).toNat : Nat))) := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  rw [eval_ix hM.lab hn hF.lab hi (by simp only [Exec.evalExpr, hit]) rfl]
  simp only [RefineCells.I32, Int.toNat_of_nonneg (hO i hi).1]

/-- One `cst[lab[i]] = x` store. -/
theorem wp_cstStore {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    (hO : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {i : Nat} (hi : i < C.P.n) (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i)))
    {y : ident} {x : Int} (hy : PTree.get y le = some (.Vint (ir x)))
    (hQ : ∀ m', MemOk C m' { s with cst := Sparse.RefineSg.upd s.cst (s.lab i).toNat x } →
      Q.normal E0 empty_env le m') :
    Wp xi ge f (.Sassign (ix sparse.id.«cst» (ix sparse.id.«lab» (tv sparse.id.«i»))) (tv y))
      Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hc : (s.lab i).toNat < C.P.n := by have := hO i hi; omega
  exact wp_storeI hM.cst hn hF.cst hc (eval_lab hF hM hD hO hi hit) rfl
    (by simp only [Exec.evalExpr, hy]) rfl fun m' hst harr => hQ m' (hM.setCst hc hst harr)

/-- The run of a cell from `i0` (the start, in `j`). -/
theorem wp_startRun {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {c0 : Nat → Int} (hF : Fix C le) (hM : MemOk C m { s with cst := c0 }) (hD : Dims C.P)
    (hO : InitOk C.P s) {i0 : Nat} (hi0 : i0 < C.P.n)
    (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i0)))
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir i0)))
    (hQ : ∀ le' m', Frame [sparse.id.«i», idOf 703] le le' →
      i0 < (Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (C.P.n - i0) i0 c0).1 →
      (Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (C.P.n - i0) i0 c0).1 ≤ C.P.n →
      PTree.get sparse.id.«i» le' =
        some (.Vint (ir (Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (C.P.n - i0) i0 c0).1)) →
      MemOk C m' { s with cst := (Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (C.P.n - i0) i0 c0).2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f startRunLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (C.P.n - i0) i0 c0 = r at hQ
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i g c, i0 ≤ i ∧ i < C.P.n ∧ C.P.n - i ≤ g ∧ v = C.P.n - i ∧
      Sparse.RefineSg.startRun C.P s.lab s.ptn i0 g i c = r ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«i», idOf 703] le le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i g c, i0 ≤ i ∧ i < C.P.n ∧ C.P.n - i ≤ g + 1 ∧ v = C.P.n - i ∧
      Sparse.RefineSg.startRun C.P s.lab s.ptn i0 (g + 1) i c = r ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧
      MemOk C m' { s with cst := Sparse.RefineSg.upd c (s.lab i).toNat i0 } ∧
      Frame [sparse.id.«i», idOf 703] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := C.P.n - i0) ⟨rfl, rfl, i0, C.P.n - i0, c0, Nat.le_refl _, hi0, Nat.le_refl _, rfl, hr, hit,
      hM, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, c, hi1, hi2, hg, rfl, hrun, hit', hM', hfr⟩
    have hF' := hF.frame hfr
    have hjt' : PTree.get sparse.id.«j» le' = some (.Vint (ir i0)) :=
      (hfr _ (by decide)).trans hjt
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    refine wp_cstStore (s := { s with cst := c }) hF' hM' hD hO.lab hi2 hit' hjt' ?_
    intro m2 hM2
    exact ⟨by simp, rfl, i, g, c, hi1, hi2, hg, rfl, hrun, hit', hM2, hfr⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, c, hi1, hi2, hg, rfl, hrun, hit', hM2, hfr⟩
    have hF' := hF.frame hfr
    simp only [Sparse.RefineSg.startRun] at hrun
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hit', E0_append]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
    apply wp_if_eval
    have hpe := eval_ix (ge := ge) (e := empty_env)
      (le := PTree.set sparse.id.«i» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 703) (.Vint (ir i)) le'))
      hM2.ptn hn (by rw [temps_gso (i := sparse.id.«ptn») (j := sparse.id.«i»),
        temps_gso (i := sparse.id.«ptn») (j := idOf 703)]; exact hF'.ptn)
      (a := tv (idOf 703)) (c := i) hi2
      (by simp only [Exec.evalExpr]; rw [temps_gso, temps_gss]) rfl
    rw [Exec.evalExpr, hpe]
    simp only [Exec.evalExpr]
    rw [temps_gso (i := sparse.id.«level») (j := sparse.id.«i»),
      temps_gso (i := sparse.id.«level») (j := idOf 703), hF'.level]
    simp only [RefineCells.I32, typeof, cop]
    rw [ir_lt hD.lev (hO.ptn i)]
    have hfr2 : Frame [sparse.id.«i», idOf 703] le
        (PTree.set sparse.id.«i» (.Vint (ir ((i : Int) + 1))) (PTree.set (idOf 703) (.Vint (ir i)) le')) :=
      Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
    by_cases hgt : C.P.level < s.ptn i
    · rw [ite_eq_left (by simpa using hgt)]
      simp only [hgt, ite_true] at hrun
      have hi3 : i + 1 < C.P.n := by
        have := hO.last
        rcases Nat.lt_or_ge (i + 1) C.P.n with h | h
        · exact h
        · have : i = C.P.n - 1 := by omega
          subst this; omega
      apply wp_skip
      refine ⟨C.P.n - (i + 1), by omega, by simp, rfl, i + 1, g, _, by omega, hi3, by omega, rfl, hrun,
        ?_, hM2, hfr2⟩
      rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]
    · rw [ite_eq_right (by simpa using hgt)]
      simp only [hgt, ite_false] at hrun
      apply wp_break
      subst hrun
      exact hQ _ _ hfr2 (by simp; omega) (by simp; omega)
        (by rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]) hM2

/-- `for (; i < n; )` of `CELLSTART`, from `i` with `g ≥ n - i` cells of fuel. -/
theorem wp_starts {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {c0 : Nat → Int} (hF : Fix C le) (hM : MemOk C m { s with cst := c0 }) (hD : Dims C.P)
    (hO : InitOk C.P s) {i0 g0 : Nat} (hi0 : i0 ≤ C.P.n) (hg0 : C.P.n - i0 ≤ g0)
    (hit : PTree.get sparse.id.«i» le = some (.Vint (ir i0)))
    (hQ : ∀ le' m', Frame [sparse.id.«i», sparse.id.«j», idOf 703] le le' →
      MemOk C m' { s with cst := Sparse.RefineSg.starts C.P s.lab s.ptn g0 i0 c0 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f startsLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.starts C.P s.lab s.ptn g0 i0 c0 = r at hQ
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i g c, i ≤ C.P.n ∧ C.P.n - i ≤ g ∧ v = C.P.n - i ∧
      Sparse.RefineSg.starts C.P s.lab s.ptn g i c = r ∧
      PTree.get sparse.id.«i» le' = some (.Vint (ir i)) ∧ MemOk C m' { s with cst := c } ∧
      Frame [sparse.id.«i», sparse.id.«j», idOf 703] le le'
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v' < v, I v' t e' le' m') ?_ ?_
    (n := C.P.n - i0) ⟨rfl, rfl, i0, g0, c0, hi0, hg0, rfl, hr, hit, hM, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, g, c, hi1, hg, rfl, hrun, hit', hM', hfr⟩
    have hF' := hF.frame hfr
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_seq; simp only [seqPost, Post.after]
    apply wp_skip
    apply wp_if_eval
    simp only [Exec.evalExpr, hit', hF'.n, typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := (C.P.n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hin : i < C.P.n
    · rw [ite_eq_left (by simpa using hin)]
      apply wp_skip
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.starts, hin, ite_true] at hrun
      simp only [E0_append]
      apply wp_seq; simp only [seqPost, Post.after]
      apply wp_skip
      apply wp_if_eval
      have hpe := eval_ix (ge := ge) (e := empty_env) (le := le') hM'.ptn hn hF'.ptn
        (a := tv sparse.id.«i») (c := i) hin (by simp only [Exec.evalExpr, hit']) rfl
      rw [Exec.evalExpr, hpe]
      simp only [Exec.evalExpr, hF'.level, RefineCells.I32, typeof, cop]
      rw [ir_lt hD.lev (hO.ptn i)]
      by_cases hle : s.ptn i ≤ C.P.level
      · rw [ite_eq_left (by simpa using hle)]
        simp only [hle, ite_true] at hrun
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip
        refine wp_cstStore (s := { s with cst := c }) hF' hM' hD hO.lab hin hit' hF'.n ?_
        intro m2 hM2
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip
        apply wp_set_eval
        simp only [Exec.evalExpr, hit', typeof, cop, ir_add, E0_append]
        refine ⟨C.P.n - (i + 1), by omega, by simp, rfl, i + 1, g, _, by omega, by omega, rfl, hrun,
          ?_, hM2, Frame.set' hfr (by simp) _⟩
        rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]
      · rw [ite_eq_right (by simpa using hle)]
        simp only [hle, ite_false] at hrun
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_seq; simp only [seqPost, Post.after]
        apply wp_skip
        apply wp_set_eval
        simp only [Exec.evalExpr, hit', E0_append]
        have hfr1 : Frame [sparse.id.«i», sparse.id.«j», idOf 703] le
            (PTree.set sparse.id.«j» (.Vint (ir i)) le') := Frame.set' hfr (by simp) _
        refine wp_startRun (hF.frame hfr1) hM' hD hO hin
          (by rw [temps_gso (i := sparse.id.«i») (j := sparse.id.«j»)]; exact hit') (temps_gss _ _ _) ?_
        intro le2 m2 hfr2 hlt hle2 hit2 hM2
        have hfr3 : Frame [sparse.id.«i», sparse.id.«j», idOf 703] le le2 := by
          intro z hz
          rw [← hfr1 z hz]
          exact hfr2 z (by simp at hz ⊢; exact ⟨hz.1, hz.2.2⟩)
        exact ⟨C.P.n - (Sparse.RefineSg.startRun C.P s.lab s.ptn (↑i) (C.P.n - i) i c).1, by omega,
          by simp, rfl, _, g, _, hle2, by omega, rfl, hrun, hit2, hM2, hfr3⟩
    · rw [ite_eq_right (by simpa using hin)]
      apply wp_break
      have : Sparse.RefineSg.starts C.P s.lab s.ptn g i c = c := by
        cases g <;> simp [Sparse.RefineSg.starts, hin]
      rw [this] at hrun
      subst hrun
      simpa using hQ le' m' hfr hM'
  · rintro v t e' le' m' ⟨v', hv', hI⟩
    apply wp_skip
    exact ⟨v', hv', by rw [append_E0]; exact hI⟩

end NautyVerified.Proofs.RefineSg
