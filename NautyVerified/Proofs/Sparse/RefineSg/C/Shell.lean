import NautyVerified.Proofs.Sparse.RefineSg.C.Select
import NautyVerified.Proofs.Sparse.Sort.Pivot

/-!
# The shellsort of `HITCELL`

`wp_shell`: `h = 1; while (h < hitcells / 3) h = 3 * h + 1;` and Knuth's passes sort
`hcl[0 .. hitcells)` as `shellsort`.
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

/-- `for (sj = si; sj >= h && hcl[sj-h] > sv; sj -= h) hcl[sj] = hcl[sj-h];` -/
theorem wp_shellShift {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) {hc h i g : Nat} {v : Int} {x : Nat → Int}
    (hM : MemOk C m { s with hcl := x }) (hxI : ∀ k, InInt (x k)) (hvI : InInt v)
    (hh : 0 < h) (hh2 : h < 2147483648) (hi : i < hc) (hcn : hc ≤ C.P.n) (hg : i / h + 1 ≤ g)
    (hht : PTree.get sparse.id.«h» le = some (.Vint (ir h)))
    (hsv : PTree.get sparse.id.«sv» le = some (.Vint (ir v)))
    (hsj : PTree.get sparse.id.«sj» le = some (.Vint (ir i)))
    (hQ : ∀ le' m', Frame [sparse.id.«sj», idOf 715] le le' →
      PTree.get sparse.id.«sj» le' = some (.Vint (ir (Sparse.RefineSg.shellShift h v g i x).1)) →
      MemOk C m' { s with hcl := (Sparse.RefineSg.shellShift h v g i x).2 } →
      (∀ k, InInt ((Sparse.RefineSg.shellShift h v g i x).2 k)) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f shellShiftLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.shellShift h v g i x = r at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ j g x, j < hc ∧ j / h + 1 ≤ g ∧ w = j ∧
      Sparse.RefineSg.shellShift h v g j x = r ∧ PTree.get sparse.id.«sj» le' = some (.Vint (ir j)) ∧
      MemOk C m' { s with hcl := x } ∧ (∀ k, InInt (x k)) ∧ Frame [sparse.id.«sj», idOf 715] le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ j g x, h ≤ j ∧ j < hc ∧ (j - h) / h + 1 ≤ g ∧ w = j ∧
      Sparse.RefineSg.shellShift h v g (j - h) (Sparse.RefineSg.upd x j (x (j - h))) = r ∧
      PTree.get sparse.id.«sj» le' = some (.Vint (ir j)) ∧
      MemOk C m' { s with hcl := Sparse.RefineSg.upd x j (x (j - h)) } ∧ (∀ k, InInt (x k)) ∧
      Frame [sparse.id.«sj», idOf 715] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := i)
    ⟨rfl, rfl, i, g, x, hi, hg, rfl, hr, hsj, hM, hxI, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, j, g, x, hj, hg, hw, hrun, hsj', hM', hxI', hfr⟩
    subst w
    have hF' := hF.frame hfr
    have hht' : PTree.get sparse.id.«h» le' = some (.Vint (ir h)) := (hfr _ (by decide)).trans hht
    have hsv' : PTree.get sparse.id.«sv» le' = some (.Vint (ir v)) := (hfr _ (by decide)).trans hsv
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by have := hg; generalize j / h = q at this; omega⟩
    simp only [Sparse.RefineSg.shellShift] at hrun
    have hfr1 : ∀ y : val, Frame [sparse.id.«sj», idOf 715] le (PTree.set (idOf 715) y le') :=
      fun y => Frame.set' hfr (by simp) y
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hsj', hht', typeof, cop]
    rw [ir_lt (a := (j : Int)) (b := (h : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hjh : h ≤ j
    · simp only [show ¬ (j : Int) < h by omega, decide_false, Bool.not_false, ite_true]
      adv
      apply wp_set_eval
      have hidx : Exec.evalExpr sge empty_env le' m' (.Ebinop .Osub (tv sparse.id.«sj») (tv sparse.id.«h») tint) =
          some (.Vint (ir ((j - h : Nat) : Int))) := by
        simp only [Exec.evalExpr, hsj', hht', typeof, cop, ir_sub]
        rw [show (j : Int) - h = ((j - h : Nat) : Int) by omega]
      rw [Exec.evalExpr, Exec.evalExpr, eval_ix hM'.hcl hn hF'.hcl (c := j - h) (by omega) hidx rfl]
      simp only [Exec.evalExpr, hsv']
      simp only [RefineCells.I32, typeof, cop]
      rw [ir_lt hvI (hxI' _)]
      by_cases hgt : v < x (j - h)
      · simp only [cast_bool, decide_eq_true hgt, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, ite_true]
        apply wp_skip
        rw [if_pos ⟨hjh, hgt⟩] at hrun
        adv
        have hF1 := hF'.frame (le' := PTree.set (idOf 715) (Val.of_bool true) le') (xs := [idOf 715]) (by frm)
        refine wp_storeI hM'.hcl hn hF1.hcl (c := j) (by omega) (by simp only [Exec.evalExpr]; tget; exact hsj') rfl
          (x := x (j - h)) ?_ rfl ?_
        · rw [eval_ix hM'.hcl hn hF1.hcl (c := j - h) (by omega) ?_ rfl]
          simp only [Exec.evalExpr]; tget; rw [hsj', hht']
          simp only [typeof, cop, ir_sub]
          rw [show (j : Int) - h = ((j - h : Nat) : Int) by omega]
        · intro m2 hst harr
          exact ⟨rfl, rfl, j, g, x, hjh, hj, by
            have e : (j - h) / h + 1 = j / h := by
              conv => rhs; rw [show j = (j - h) + h by omega]
              rw [Nat.add_div_right _ hh]
            have := hg
            generalize j / h = q at e this
            generalize (j - h) / h = q2 at e ⊢
            omega, rfl, hrun, by tget; exact hsj', hM'.setHcl (by omega) hst harr, hxI', hfr1 _⟩
      · simp only [cast_bool, decide_eq_false hgt, E0_append]
        apply wp_if_eval
        simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool, Bool.false_eq_true, ite_false]
        rw [if_neg (fun h' => hgt h'.2)] at hrun
        apply wp_break
        subst hrun
        exact hQ _ _ (hfr1 _) (by tget; exact hsj') hM' hxI'
    · simp only [show (j : Int) < h by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr, E0_append]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      rw [if_neg (fun h' => hjh h'.1)] at hrun
      apply wp_break
      subst hrun
      exact hQ _ _ (hfr1 _) (by tget; exact hsj') hM' hxI'
  · rintro w t e' le' m' ⟨rfl, rfl, j, g, x, hjh, hj, hg, hw, hrun, hsj', hM', hxI', hfr⟩
    subst w
    have hht' : PTree.get sparse.id.«h» le' = some (.Vint (ir h)) := (hfr _ (by decide)).trans hht
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hsj', hht', typeof, cop, ir_sub]
    refine ⟨j - h, by omega, by simp, rfl, j - h, g, _, by omega, hg, rfl, hrun, ?_, hM', fun k => ?_,
      Frame.set' hfr (by simp) _⟩
    · rw [temps_gss, show (j : Int) - h = ((j - h : Nat) : Int) by omega]
    · simp only [Sparse.RefineSg.upd]; split
      · exact hxI' _
      · exact hxI' _

/-- `for (si = h; si < hitcells; ++si) { sv = hcl[si]; shift; hcl[sj] = sv; }`, from `si = i`. -/
theorem wp_shellPass {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) {hc h i g : Nat} {x : Nat → Int}
    (hM : MemOk C m { s with hcl := x }) (hxI : ∀ k, InInt (x k))
    (hh : 0 < h) (hhi : h ≤ i) (hi : i ≤ hc + 1) (hcn : hc ≤ C.P.n) (hg : hc - i ≤ g)
    (hht : PTree.get sparse.id.«h» le = some (.Vint (ir h)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)))
    (hsi : PTree.get sparse.id.«si» le = some (.Vint (ir i)))
    (hQ : ∀ le' m', Frame [sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le' →
      MemOk C m' { s with hcl := Sparse.RefineSg.shellPass h hc g i x } →
      (∀ k, InInt (Sparse.RefineSg.shellPass h hc g i x k)) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f shellPassLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hn' : C.P.n + 1 < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.shellPass h hc g i x = r at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i g x, h ≤ i ∧ i ≤ hc + 1 ∧ hc - i ≤ g ∧ w = hc - i ∧
      Sparse.RefineSg.shellPass h hc g i x = r ∧ PTree.get sparse.id.«si» le' = some (.Vint (ir i)) ∧
      MemOk C m' { s with hcl := x } ∧ (∀ k, InInt (x k)) ∧
      Frame [sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i g x, h ≤ i ∧ i < hc ∧ hc - (i + 1) ≤ g ∧ w = hc - i ∧
      Sparse.RefineSg.shellPass h hc g (i + 1) x = r ∧ PTree.get sparse.id.«si» le' = some (.Vint (ir i)) ∧
      MemOk C m' { s with hcl := x } ∧ (∀ k, InInt (x k)) ∧
      Frame [sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := hc - i)
    ⟨rfl, rfl, i, g, x, hhi, hi, hg, rfl, hr, hsi, hM, hxI, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, i, g, x, hhi, hi, hg, hw, hrun, hsi', hM', hxI', hfr⟩
    subst w
    have hF' := hF.frame hfr
    have hht' : PTree.get sparse.id.«h» le' = some (.Vint (ir h)) := (hfr _ (by decide)).trans hht
    have hhc' : PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) := (hfr _ (by decide)).trans hhc
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hsi', hhc', typeof, cop]
    rw [ir_lt (a := (i : Int)) (b := (hc : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hic : i < hc
    · simp only [show (i : Int) < hc by omega, decide_true, ite_true]
      apply wp_skip
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.shellPass, hic, ite_true] at hrun
      adv
      apply wp_set_eval
      rw [eval_ix hM'.hcl hn hF'.hcl (c := i) (by omega) (by simp only [Exec.evalExpr, hsi']) rfl]
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss]
      rw [temps_gso (i := sparse.id.«si») (j := sparse.id.«sv»), hsi']
      obtain ⟨hr1, -, -⟩ := shellShift_pres (fun _ => True) hh (x i) (i / h + 1) i x hic
        (fun _ _ => trivial)
      refine wp_shellShift (hF'.frame (xs := [sparse.id.«sv», sparse.id.«sj»]) (by frm)) hD hM' hxI'
        (hxI' i) hh (by omega) hic hcn (Nat.le_refl _) (by tget; exact hht') (by tget) (by tget) ?_
      intro le2 m2 hfr2 hsj2 hM2 hxI2
      adv
      have hF2 := (hF'.frame (le' := PTree.set sparse.id.«sj» (.Vint (ir i))
        (PTree.set sparse.id.«sv» (RefineCells.I32 x i) le')) (xs := [sparse.id.«sv», sparse.id.«sj»]) (by frm)).frame hfr2
      refine wp_storeI hM2.hcl hn hF2.hcl (c := (Sparse.RefineSg.shellShift h (x i) (i / h + 1) i x).1)
        (by omega) (by simp only [Exec.evalExpr, hsj2]) rfl (x := x i) ?_ rfl ?_
      · simp only [Exec.evalExpr]; rw [hfr2 _ (by decide)]; tget
      · intro m3 hst harr
        refine ⟨rfl, rfl, i, g, _, hhi, hic, by omega, rfl, hrun, ?_, hM2.setHcl (by omega) hst harr,
          fun k => ?_, ?_⟩
        · rw [hfr2 _ (by decide)]; tget; exact hsi'
        · simp only [Sparse.RefineSg.upd]; split
          · exact hxI' _
          · exact hxI2 _
        · intro z hz
          rw [hfr2 z (fun h => hz (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h <;> simp [h]))]
          rw [temps_gso (h := fun e => hz (by subst e; simp)), temps_gso (h := fun e => hz (by subst e; simp))]
          exact hfr z hz
    · simp only [show ¬ (i : Int) < hc by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have : Sparse.RefineSg.shellPass h hc g i x = x := by
        cases g <;> simp [Sparse.RefineSg.shellPass, hic]
      rw [this] at hrun
      subst hrun
      exact hQ _ _ hfr hM' hxI'
  · rintro w t e' le' m' ⟨rfl, rfl, i, g, x, hhi, hi, hg, hw, hrun, hsi', hM', hxI', hfr⟩
    subst w
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hsi', typeof, cop, ir_add]
    refine ⟨hc - (i + 1), by omega, by simp, rfl, i + 1, g, x, by omega, by omega, hg, rfl, hrun, ?_, hM',
      hxI', Frame.set' hfr (by simp) _⟩
    rw [temps_gss, show ((i + 1 : Nat) : Int) = (i : Int) + 1 by omega]

/-- `while (h < hitcells / 3) h = 3 * h + 1;` -/
theorem wp_shellStart {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx}
    (hD : Dims C.P) {hc h g : Nat} (hcn : hc ≤ C.P.n) (h1 : 1 ≤ h) (h2 : h ≤ max 1 hc)
    (hg : hc / 3 ≤ g + h)
    (hht : PTree.get sparse.id.«h» le = some (.Vint (ir h)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)))
    (hQ : ∀ le', Frame [sparse.id.«h»] le le' →
      PTree.get sparse.id.«h» le' = some (.Vint (ir (Sparse.RefineSg.shellStart hc g h))) →
      Q.normal E0 empty_env le' m) :
    Wp xi sge f shellStartLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.shellStart hc g h = r at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ h g, 1 ≤ h ∧ h ≤ max 1 hc ∧ hc / 3 ≤ g + h ∧ w = hc + 1 - h ∧
      Sparse.RefineSg.shellStart hc g h = r ∧ PTree.get sparse.id.«h» le' = some (.Vint (ir h)) ∧
      Frame [sparse.id.«h»] le le'
  refine wp_loop (I := I) (J := fun w t e' le' m' => ∃ w' < w, I w' t e' le' m') ?_ ?_
    (n := hc + 1 - h) ⟨rfl, rfl, rfl, h, g, h1, h2, hg, rfl, hr, hht, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, rfl, h, g, h1, h2, hg, hw, hrun, hht', hfr⟩
    subst w
    have hhc' : PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) := (hfr _ (by decide)).trans hhc
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hht', hhc', typeof, Exec.div_ii]
    rw [show Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 3)) Lib.Integers.Int.zero = false
      from by decide,
      show Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 3)) Lib.Integers.Int.mone = false
      from by decide, Bool.and_false, Bool.false_or]
    simp only [Bool.false_eq_true, ite_false]
    rw [show (Lib.Integers.Int.repr (zOfInt 3)) = ir ((3 : Nat) : Int) from rfl,
      Sparse.Sort.ir_divs (by omega) (by decide) (by decide)]
    simp only [typeof, cop]
    rw [ir_lt (a := (h : Int)) (b := ((hc / 3 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : h < hc / 3
    · simp only [show (h : Int) < ((hc / 3 : Nat) : Int) by omega, decide_true, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.shellStart, hlt, ite_true] at hrun
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr, hht', typeof, cop, ir_mul, ir_add]
      refine ⟨hc + 1 - (3 * h + 1), by omega, by simp, rfl, rfl, 3 * h + 1, g, by omega, by omega, by omega,
        rfl, hrun, ?_, Frame.set' hfr (by simp) _⟩
      rw [temps_gss, show ((3 * h + 1 : Nat) : Int) = 3 * (h : Int) + 1 by omega]
    · simp only [show ¬ (h : Int) < ((hc / 3 : Nat) : Int) by omega, decide_false, Bool.false_eq_true,
        ite_false]
      apply wp_break
      have : Sparse.RefineSg.shellStart hc g h = h := by
        cases g <;> simp [Sparse.RefineSg.shellStart, hlt]
      rw [this] at hrun
      subst hrun
      exact hQ _ hfr hht'
  · rintro w t e' le' m' ⟨w', hw', hI⟩
    apply wp_skip
    exact ⟨w', hw', by rw [append_E0]; exact hI⟩

/-- `for (; h > 0; h /= 3) pass`. -/
theorem wp_shellPasses {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) {hc h g : Nat} {x : Nat → Int}
    (hM : MemOk C m { s with hcl := x }) (hxI : ∀ k, InInt (x k))
    (hcn : hc ≤ C.P.n) (h2 : h ≤ hc + 1) (hg : h ≤ g)
    (hht : PTree.get sparse.id.«h» le = some (.Vint (ir h)))
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc)))
    (hQ : ∀ le' m', Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le' →
      MemOk C m' { s with hcl := Sparse.RefineSg.shellPasses hc g h x } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f shellPassesLoop Q empty_env le m := by
  have hn' : C.P.n + 1 < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.shellPasses hc g h x = r at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ h g x, h ≤ hc + 1 ∧ h ≤ g ∧ w = h ∧
      Sparse.RefineSg.shellPasses hc g h x = r ∧ PTree.get sparse.id.«h» le' = some (.Vint (ir h)) ∧
      MemOk C m' { s with hcl := x } ∧ (∀ k, InInt (x k)) ∧
      Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ h g x, 0 < h ∧ h ≤ hc + 1 ∧ h / 3 ≤ g ∧ w = h ∧
      Sparse.RefineSg.shellPasses hc g (h / 3) x = r ∧ PTree.get sparse.id.«h» le' = some (.Vint (ir h)) ∧
      MemOk C m' { s with hcl := x } ∧ (∀ k, InInt (x k)) ∧
      Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := h)
    ⟨rfl, rfl, h, g, x, h2, hg, rfl, hr, hht, hM, hxI, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, h, g, x, h2, hg, hw, hrun, hht', hM', hxI', hfr⟩
    subst w
    have hhc' : PTree.get sparse.id.«hitcells» le' = some (.Vint (ir hc)) := (hfr _ (by decide)).trans hhc
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hht', typeof, cop]
    rw [ir_lt (a := 0) (b := (h : Int)) ⟨by decide, by decide⟩ ⟨by omega, by omega⟩]
    by_cases hh : 0 < h
    · simp only [show (0 : Int) < h by omega, decide_true, ite_true]
      apply wp_skip
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.shellPasses, hh, ite_true] at hrun
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr, hht']
      refine wp_shellPass (g := hc) (hF.frame hfr |>.frame (xs := [sparse.id.«si»]) (by frm)) hD hM' hxI' hh
        (Nat.le_refl _) h2 hcn (by omega) (by tget; exact hht') (by tget; exact hhc') (by tget) ?_
      intro le2 m2 hfr2 hM2 hxI2
      refine ⟨rfl, rfl, h, g, _, hh, h2, by omega, rfl, hrun, ?_, hM2, hxI2, ?_⟩
      · rw [hfr2 _ (by decide)]; tget; exact hht'
      · intro z hz
        rw [hfr2 z (fun h => hz (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h | h <;> simp [h]))]
        rw [temps_gso (h := fun e => hz (by subst e; simp))]
        exact hfr z hz
    · simp only [show ¬ (0 : Int) < h by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have : Sparse.RefineSg.shellPasses hc g h x = x := by
        cases g <;> simp [Sparse.RefineSg.shellPasses, hh]
      rw [this] at hrun
      subst hrun
      exact hQ _ _ hfr hM'
  · rintro w t e' le' m' ⟨rfl, rfl, h, g, x, hh, h2, hg, hw, hrun, hht', hM', hxI', hfr⟩
    subst w
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hht', typeof, Exec.div_ii]
    rw [show Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 3)) Lib.Integers.Int.zero = false
      from by decide,
      show Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 3)) Lib.Integers.Int.mone = false
      from by decide, Bool.and_false, Bool.false_or]
    simp only [Bool.false_eq_true, ite_false]
    rw [show (Lib.Integers.Int.repr (zOfInt 3)) = ir ((3 : Nat) : Int) from rfl,
      Sparse.Sort.ir_divs (by omega) (by decide) (by decide)]
    exact ⟨h / 3, by omega, by simp, rfl, h / 3, g, x, by omega, hg, rfl, hrun, temps_gss _ _ _, hM', hxI',
      Frame.set' hfr (by simp) _⟩

theorem wp_shell {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    {K : statement} (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {hc : Nat}
    (hhc : PTree.get sparse.id.«hitcells» le = some (.Vint (ir hc))) (hcn : hc ≤ C.P.n)
    (hclI : ∀ i, InInt (s.hcl i))
    (hK : ∀ le' m', Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le' →
      MemOk C m' { s with hcl := Sparse.RefineSg.shellsort s.hcl hc } →
      Wp xi sge f K Q empty_env le' m') :
    Wp xi sge f (.Ssequence shellS (.Ssequence shellStartLoop (.Ssequence shellPassesLoop K)))
      Q empty_env le m := by
  apply wp_seq; simp only [seqPost, Post.after]
  adv
  apply wp_set_eval
  simp only [Exec.evalExpr]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_shellStart (g := hc) hD hcn (h := 1) (Nat.le_refl _) (by omega) (by omega)
    (by tget; rfl) (by tget; exact hhc) ?_
  intro le1 hfr1 hht1
  simp only [E0_append]
  have hS : Sparse.RefineSg.shellStart hc hc 1 ≤ max 1 hc := by
    suffices ∀ g h, 1 ≤ h → h ≤ max 1 hc → Sparse.RefineSg.shellStart hc g h ≤ max 1 hc from
      this _ _ (Nat.le_refl _) (by omega)
    intro g
    induction g with
    | zero => intro h _ h2; exact h2
    | succ g ih =>
      intro h h1 h2
      simp only [Sparse.RefineSg.shellStart]
      split
      · exact ih _ (by omega) (by omega)
      · exact h2
  apply wp_seq; simp only [seqPost, Post.after]
  have hfr1' : Frame [sparse.id.«h», sparse.id.«si», sparse.id.«sj», sparse.id.«sv», idOf 715] le le1 :=
    fun z hz => (hfr1 z (fun h => hz (by simp at h; simp [h]))).trans
      (temps_gso (h := fun e => hz (by subst e; simp)) _ _)
  refine wp_shellPasses (s := s) (x := s.hcl) (g := hc + 1) (hF.frame hfr1') hD hM hclI hcn (by omega)
    (by omega) hht1 ((hfr1' _ (by decide)).trans hhc) ?_
  intro le2 m2 hfr2 hM2
  exact hK le2 m2 (fun z hz => (hfr2 z hz).trans (hfr1' z hz)) hM2

end NautyVerified.Proofs.RefineSg
