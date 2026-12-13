import NautyVerified.Proofs.Sparse.RefineSg.C.NtLoops

/-!
# `sortindirect`'s pieces

`wp_insShift`/`wp_insSort` (the insertion sort, `insShift`/`insSort`), `wp_med3`
(`NV_SGMED3`), `wp_scanL`/`wp_scanR`/`wp_partLoop` (the partition), `wp_swapRun` (the two
exchange loops).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame Frame.refl Frame.set' fofs base)

variable {xi : ExternalCalls}

theorem Fix.st {C : Ctx} {le : temp_env} (h : Fix C le) {x : ident} {v : val}
    (hx : ∀ z ∈ fixIds, z ∉ [x] := by decide) : Fix C (PTree.set x v le) :=
  h.frame (xs := [x]) (fun z hz => by rw [temps_gso (h := fun h => hz (by subst h; simp))]) hx

theorem nmem_sub {xs ys : List ident} {z : ident} (h : ∀ w ∈ xs, w ∈ ys) (hz : z ∉ ys) : z ∉ xs :=
  fun hx => hz (h z hx)

theorem eval_addvv {e : env} {le : temp_env} {m : mem} {x y : ident} {c d : Int}
    (h1 : PTree.get x le = some (.Vint (ir c))) (h2 : PTree.get y le = some (.Vint (ir d))) :
    Exec.evalExpr sge e le m (.Ebinop .Oadd (tv x) (tv y) tint) = some (.Vint (ir (c + d))) := by
  simp only [Exec.evalExpr, h1, h2, typeof, cop, ir_add]

/-- `x0 + sj - 1`. -/
theorem eval_xsj1 {e : env} {le : temp_env} {m : mem} {x0 j : Nat} (hj : 1 ≤ j)
    (h1 : PTree.get sparse.id.«x0» le = some (.Vint (ir (x0 : Int))))
    (h2 : PTree.get sparse.id.«sj» le = some (.Vint (ir (j : Int)))) :
    Exec.evalExpr sge e le m (.Ebinop .Osub (.Ebinop .Oadd (tv sparse.id.«x0») (tv sparse.id.«sj») tint) (ci 1 tint) tint) =
      some (.Vint (ir ((x0 + j - 1 : Nat) : Int))) := by
  simp only [Exec.evalExpr, h1, h2, typeof, cop, ir_add, ir_sub]
  rw [show (x0 : Int) + j - 1 = ((x0 + j - 1 : Nat) : Int) by omega]

/-- The insertion sort's inner loop. -/
theorem wp_insShift {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : ∀ i, InInt (s.hits i)) {x0 j0 : Nat} {t : Int}
    (hl : LabOK C.P.n s.lab) (hj0 : 1 ≤ j0) (hs : x0 + j0 < C.P.n) (ht : InInt t)
    (hx0 : PTree.get sparse.id.«x0» le = some (.Vint (ir (x0 : Int))))
    (hsj : PTree.get sparse.id.«sj» le = some (.Vint (ir (j0 : Int))))
    (ht2 : PTree.get sparse.id.«t2» le = some (.Vint (ir t)))
    (hQ : ∀ le' m', Frame [sparse.id.«sj», idOf 733] le le' →
      PTree.get sparse.id.«sj» le' = some (.Vint (ir ((Sparse.RefineSg.insShift s.hits x0 t j0 j0 s.lab).1 : Int))) →
      MemOk C m' { s with lab := (Sparse.RefineSg.insShift s.hits x0 t j0 j0 s.lab).2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f insShiftLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.insShift s.hits x0 t j0 j0 s.lab = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (jj g : Nat) (L : Nat → Int), 1 ≤ jj ∧ jj ≤ j0 ∧ jj ≤ g ∧ jj = w ∧ LabOK C.P.n L ∧
      Sparse.RefineSg.insShift s.hits x0 t g jj L = R ∧
      PTree.get sparse.id.«sj» le' = some (.Vint (ir (jj : Int))) ∧ MemOk C m' { s with lab := L } ∧
      Frame [sparse.id.«sj», idOf 733] le le')
    (J := fun w le' m' => ∃ (jj g : Nat) (L : Nat → Int), 1 ≤ jj ∧ jj ≤ j0 ∧ jj ≤ g ∧ jj < w ∧ LabOK C.P.n L ∧
      Sparse.RefineSg.insShift s.hits x0 t g jj L = R ∧
      PTree.get sparse.id.«sj» le' = some (.Vint (ir (jj : Int))) ∧ MemOk C m' { s with lab := L } ∧
      Frame [sparse.id.«sj», idOf 733] le le')
    ?_ ?_ (n := j0) ⟨j0, j0, s.lab, hj0, Nat.le_refl _, Nat.le_refl _, rfl, hl, hR, hsj, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨jj, g, L, h1, h2, hg, rfl, hL, hrun, hsj', hM', hfr⟩
    have hF' := hF.frame hfr
    have g0 : ∀ z, z ∉ [sparse.id.«sj», idOf 733] → PTree.get z le' = PTree.get z le := fun z hz => hfr z hz
    have hx0' : PTree.get sparse.id.«x0» le' = some (.Vint (ir (x0 : Int))) := by rw [g0 _ (by decide)]; exact hx0
    have ht2' : PTree.get sparse.id.«t2» le' = some (.Vint (ir t)) := by rw [g0 _ (by decide)]; exact ht2
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [Sparse.RefineSg.insShift] at hrun
    have hi1 : x0 + jj - 1 < C.P.n := by omega
    have hL1 := hL.1 _ hi1
    adv
    apply wp_if_eval
    rw [Exec.evalExpr, eval_hitsLab (s := { s with lab := L }) hF' hM' hD hi1 hL1 (eval_xsj1 h1 hx0' hsj') rfl,
      eval_tv ht2']
    simp only [typeof, cop]
    rw [ir_lt ht (hI _)]
    by_cases hgt : t < s.hits (L (x0 + jj - 1)).toNat
    · simp only [hgt, decide_true, ite_true]
      rw [if_pos hgt] at hrun
      apply wp_skip
      adv
      refine wp_labStore (s := { s with lab := L }) hF' hM' hD (c := x0 + jj) (by omega)
        (eval_addv hx0' hsj') rfl (eval_labI hF' hM' hD hi1 (eval_xsj1 h1 hx0' hsj') rfl) rfl ?_
      intro m2 hM2
      have hL2 : LabOK C.P.n (Sparse.RefineSg.upd L (x0 + jj) (L (x0 + jj - 1))) := hL.mv hn _ hi1
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr, hsj', typeof, cop, ir_sub, cast_int_self]
      rw [show (jj : Int) - 1 = ((jj - 1 : Nat) : Int) by omega]
      adv
      refine wp_setv (v := .Vint (ir ((jj - 1 : Nat) : Int))) (by tget) ?_
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gso, temps_gss, typeof, cop]
      rw [show PTree.get (idOf 733) (PTree.set sparse.id.«sj» (.Vint (ir ((jj - 1 : Nat) : Int)))
          (PTree.set (idOf 733) (.Vint (ir ((jj - 1 : Nat) : Int))) le')) = some (.Vint (ir ((jj - 1 : Nat) : Int)))
          by tget]
      simp only [typeof, cop]
      rw [ir_eq (a := ((jj - 1 : Nat) : Int)) (b := 0) ⟨by omega, by omega⟩ (by decide)]
      try simp only [bool_val_of_bool]
      have hfr2 : ∀ v1 v2, Frame [sparse.id.«sj», idOf 733] le
          (PTree.set sparse.id.«sj» v1 (PTree.set (idOf 733) v2 le')) :=
        fun v1 v2 => Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
      by_cases hz : jj - 1 = 0
      · simp only [show ((jj - 1 : Nat) : Int) = 0 by omega, decide_true, ite_true]
        rw [if_pos hz] at hrun
        apply wp_break
        subst hrun
        refine ⟨by tr, by tr, hQ _ _ (hfr2 _ _) ?_ hM2⟩
        tget; rfl
      · simp only [show ((jj - 1 : Nat) : Int) ≠ 0 by omega, decide_false, Bool.false_eq_true, ite_false]
        rw [if_neg hz] at hrun
        apply wp_skip
        exact ⟨by tr, by tr, jj - 1, g, _, by omega, by omega, by omega, by omega, hL2, hrun, by tget, hM2, hfr2 _ _⟩
    · simp only [hgt, decide_false, Bool.false_eq_true, ite_false]
      rw [if_neg hgt] at hrun
      apply wp_break
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr hsj' hM'⟩
  · rintro w le' m' ⟨jj, g, L, h1, h2, hg, hw, hL, hrun, hsj', hM', hfr⟩
    apply wp_skip
    exact ⟨by tr, by tr, jj, hw, jj, g, L, h1, h2, hg, rfl, hL, hrun, hsj', hM', hfr⟩

abbrev isIds : List ident := [sparse.id.«si», sparse.id.«t1», sparse.id.«t2», sparse.id.«sj», idOf 733]

/-- The insertion sort of `lab[x0..x0+nn-1]`, from `si = i0`. -/
theorem wp_insSort {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn i0 g0 : Nat}
    (hl : LabOK C.P.n s.lab) (hs : x0 + nn ≤ C.P.n) (hi0 : 1 ≤ i0) (hi0' : i0 < 1073741824) (hg0 : nn - i0 ≤ g0)
    (hx0 : PTree.get sparse.id.«x0» le = some (.Vint (ir (x0 : Int))))
    (hnn : PTree.get sparse.id.«nn» le = some (.Vint (ir (nn : Int))))
    (hsi : PTree.get sparse.id.«si» le = some (.Vint (ir (i0 : Int))))
    (hQ : ∀ le' m', Frame isIds le le' →
      MemOk C m' { s with lab := Sparse.RefineSg.insSort s.hits x0 nn g0 i0 s.lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f insSortLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.insSort s.hits x0 nn g0 i0 s.lab = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (i g : Nat) (L : Nat → Int), 1 ≤ i ∧ i ≤ max nn i0 ∧ nn - i ≤ g ∧ w = nn - i ∧
      LabOK C.P.n L ∧ Sparse.RefineSg.insSort s.hits x0 nn g i L = R ∧
      PTree.get sparse.id.«si» le' = some (.Vint (ir (i : Int))) ∧ MemOk C m' { s with lab := L } ∧
      Frame isIds le le')
    (J := fun w le' m' => ∃ (i g : Nat) (L : Nat → Int), 1 ≤ i ∧ i < nn ∧ nn - i ≤ g + 1 ∧ w = nn - i ∧
      LabOK C.P.n L ∧ Sparse.RefineSg.insSort s.hits x0 nn g (i + 1) L = R ∧
      PTree.get sparse.id.«si» le' = some (.Vint (ir (i : Int))) ∧ MemOk C m' { s with lab := L } ∧
      Frame isIds le le')
    ?_ ?_ (n := nn - i0) ⟨i0, g0, s.lab, hi0, by omega, hg0, rfl, hl, hR, hsi, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨i, g, L, h1, hi1, hg, rfl, hL, hrun, hsi', hM', hfr⟩
    have hF' := hF.frame hfr
    have g0 : ∀ z, z ∉ isIds → PTree.get z le' = PTree.get z le := fun z hz => hfr z hz
    have hx0' : PTree.get sparse.id.«x0» le' = some (.Vint (ir (x0 : Int))) := by rw [g0 _ (by decide)]; exact hx0
    have hnn' : PTree.get sparse.id.«nn» le' = some (.Vint (ir (nn : Int))) := by rw [g0 _ (by decide)]; exact hnn
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hsi', hnn', typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hi : i < nn
    · simp only [show (i : Int) < nn by omega, decide_true, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.insSort, if_pos hi] at hrun
      apply wp_skip
      have hxi : x0 + i < C.P.n := by omega
      have hLi := hL.1 _ hxi
      adv
      apply wp_set_eval
      rw [eval_labI (s := { s with lab := L }) hF' hM' hD hxi (eval_addv hx0' hsi') rfl]
      try dsimp only
      have ht1v : PTree.get sparse.id.«t1» (PTree.set sparse.id.«t1» (.Vint (ir (L (x0 + i)))) le') =
          some (.Vint (ir (((L (x0 + i)).toNat : Nat) : Int))) := by tget; rw [Int.toNat_of_nonneg hLi.1]
      adv
      apply wp_set_eval
      rw [eval_hitsI (s := { s with lab := L }) (c := (L (x0 + i)).toNat)
        (hF'.st (x := sparse.id.«t1») (v := .Vint (ir (L (x0 + i))))) hM' hD (by omega) (eval_tv ht1v) rfl]
      try dsimp only
      adv
      refine wp_setv (by tget; exact hsi') ?_
      refine wp_insShift (s := { s with lab := L }) hF'.st.st.st hM' hD hI.hits (x0 := x0) (j0 := i)
        (t := s.hits (L (x0 + i)).toNat) hL (by omega) (by omega) (hI.hits _)
        (by tget; exact hx0') (by tget) (by tget) ?_
      intro le2 m2 hfr2 hsj2 hM2
      dsimp only at hsj2 hM2
      have hsh := insShift_ok hn s.hits x0 (s.hits (L (x0 + i)).toNat) i i L hL hxi
      generalize hsr : Sparse.RefineSg.insShift s.hits x0 (s.hits (L (x0 + i)).toNat) i i L = sr at hrun hsj2 hM2 hsh
      obtain ⟨j2, L2⟩ := sr
      dsimp only at hrun hsj2 hM2 hsh
      have hfrA : Frame isIds le le2 := fun z hz => by
        rw [hfr2 z (nmem_sub (by decide) hz)]
        repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
        exact hfr z hz
      have hF3 := hF.frame hfrA
      have g3 : ∀ z, z ∉ [sparse.id.«sj», idOf 733, sparse.id.«t2», sparse.id.«t1»] →
          PTree.get z le2 = PTree.get z le' := by
        intro z hz
        rw [hfr2 z (nmem_sub (by decide) hz)]
        repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]
      have ht1 : PTree.get sparse.id.«t1» le2 = some (.Vint (ir (L (x0 + i)))) := by
        rw [hfr2 _ (by decide)]; tget
      adv
      refine wp_labStore (s := { s with lab := L2 }) hF3 hM2 hD (c := x0 + j2) (by omega)
        (eval_addv (by rw [g3 _ (by decide)]; exact hx0') hsj2) rfl (eval_tv ht1) rfl ?_
      intro m3 hM3
      refine ⟨by tr, by tr, i, g, _, h1, hi, by omega, rfl, hsh.1.upd hn _ hLi.1 hLi.2, hrun,
        by rw [g3 _ (by decide)]; exact hsi', hM3, hfrA⟩
    · simp only [show ¬ (i : Int) < nn by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      have e : Sparse.RefineSg.insSort s.hits x0 nn g i L = L := by
        cases g <;> simp [Sparse.RefineSg.insSort, hi]
      rw [e] at hrun
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr hM'⟩
  · rintro w le' m' ⟨i, g, L, h1, hi, hg, rfl, hL, hrun, hsi', hM', hfr⟩
    refine wp_incr hsi' ⟨by tr, by tr, nn - (i + 1), by omega, i + 1, g, L, by omega, by omega, by omega, rfl, hL, hrun,
      ?_, hM', Frame.set' hfr (by simp) _⟩
    rw [temps_gss]; push_cast; rfl

/-! ## The partition's scans -/

/-- The partition's cursors in the temporaries, as absolute indices. -/
structure PartT (le : temp_env) (x0 : Nat) (p : Sparse.RefineSg.Part) : Prop where
  xa : PTree.get sparse.id.«xa» le = some (.Vint (ir ((x0 : Int) + p.xa)))
  xb : PTree.get sparse.id.«xb» le = some (.Vint (ir ((x0 : Int) + p.xb)))
  xc : PTree.get sparse.id.«xc» le = some (.Vint (ir ((x0 : Int) + p.xc)))
  xd : PTree.get sparse.id.«xd» le = some (.Vint (ir ((x0 : Int) + p.xd)))

theorem ir_congr {a b : Int} (h : a = b) : (some (.Vint (ir a)) : Option val) = some (.Vint (ir b)) := h ▸ rfl

/-- A temporary's value, up to an `omega` equation. -/
macro "gq" : tactic => `(tactic| (tget <;> first | rfl | exact ir_congr (by (try dsimp only); omega)))

theorem eval_subI1 {e : env} {le : temp_env} {m : mem} {x : ident} {c : Int}
    (h : PTree.get x le = some (.Vint (ir c))) :
    Exec.evalExpr sge e le m (.Ebinop .Osub (tv x) (ci 1 tint) tint) = some (.Vint (ir (c - 1))) := by
  simp only [Exec.evalExpr, h, typeof, cop, ir_sub]

theorem absI {x0 : Nat} {o : Int} (h : 0 ≤ o) : (x0 : Int) + o = ((x0 + o.toNat : Nat) : Int) := by omega

abbrev slIds : List ident := [idOf 741, sparse.id.«xa», sparse.id.«xb», sparse.id.«t1»]

/-- `while (xb <= xc && y[*xb] <= v) { if (y[*xb] == v) { swap(*xa, *xb); ++xa; } ++xb; }` -/
theorem wp_scanL {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn g0 : Nat} {v : Int} {p : Sparse.RefineSg.Part}
    (hM : MemOk C m { s with lab := p.lab }) (hp : PartOK C.P.n x0 nn p) (hg0 : p.xc + 1 - p.xb ≤ g0)
    (hT : PartT le x0 p) (hv : InInt v) (hpv : PTree.get sparse.id.«pv» le = some (.Vint (ir v)))
    (hQ : ∀ le' m', Frame slIds le le' → PartT le' x0 (Sparse.RefineSg.scanL s.hits x0 v g0 p) →
      MemOk C m' { s with lab := (Sparse.RefineSg.scanL s.hits x0 v g0 p).lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f scanLLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.scanL s.hits x0 v g0 p = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ q.xc + 1 - q.xb ≤ g ∧
      w = (q.xc + 1 - q.xb).toNat ∧ q.xc = p.xc ∧ q.xd = p.xd ∧
      Sparse.RefineSg.scanL s.hits x0 v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame slIds le le')
    (J := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ q.xc + 1 - q.xb ≤ g ∧
      (q.xc + 1 - q.xb).toNat < w ∧ q.xc = p.xc ∧ q.xd = p.xd ∧
      Sparse.RefineSg.scanL s.hits x0 v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame slIds le le')
    ?_ ?_ (n := (p.xc + 1 - p.xb).toNat) ⟨p, g0, hp, hg0, rfl, rfl, rfl, hR, hT, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨q, g, hq, hg, rfl, hqc, hqd, hrun, hT', hM', hfr⟩
    have hF' := hF.frame hfr
    have := hq.a0; have := hq.ab; have := hq.bc; have := hq.cd; have := hq.dn; have := hq.seg
    have hpv' : PTree.get sparse.id.«pv» le' = some (.Vint (ir v)) := by rw [hfr _ (by decide)]; exact hpv
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hT'.xb, hT'.xc, typeof, cop]
    rw [ir_lt (a := (x0 : Int) + q.xc) (b := (x0 : Int) + q.xb) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfr1 : ∀ v1, Frame slIds le (PTree.set (idOf 741) v1 le') := fun v1 => Frame.set' hfr (by simp) _
    by_cases hbc : q.xb ≤ q.xc
    · simp only [show ¬ ((x0 : Int) + q.xc < (x0 : Int) + q.xb) by omega, decide_false, Bool.not_false, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.scanL, if_pos hbc] at hrun
      have hb : x0 + q.xb.toNat < C.P.n := by omega
      have hxb : PTree.get sparse.id.«xb» le' = some (.Vint (ir ((x0 + q.xb.toNat : Nat) : Int))) := by
        rw [hT'.xb, absI (by omega)]
      have hxa : PTree.get sparse.id.«xa» le' = some (.Vint (ir ((x0 + q.xa.toNat : Nat) : Int))) := by
        rw [hT'.xa, absI (by omega)]
      have hkb := hI.hits (q.lab (x0 + q.xb.toNat)).toNat
      adv
      apply wp_set_eval
      rw [Exec.evalExpr, Exec.evalExpr, eval_hitsLab (s := { s with lab := q.lab }) hF' hM' hD hb (hq.lab.1 _ hb) (eval_tv hxb) rfl,
        eval_tv hpv']
      simp only [typeof, cop]
      rw [ir_lt hv hkb, cast_bool]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
      by_cases hkv : s.hits (q.lab (x0 + q.xb.toNat)).toNat ≤ v
      · simp only [show ¬ (v < s.hits (q.lab (x0 + q.xb.toNat)).toNat) by omega, decide_false, Bool.not_false,
          ite_true]
        rw [if_pos hkv] at hrun
        apply wp_skip
        have hF1 : Fix C (PTree.set (idOf 741) (Val.of_bool true) le') := hF'.st
        have hxb1 : PTree.get sparse.id.«xb» (PTree.set (idOf 741) (Val.of_bool true) le') =
            some (.Vint (ir ((x0 + q.xb.toNat : Nat) : Int))) := by tget; exact hxb
        have hxa1 : PTree.get sparse.id.«xa» (PTree.set (idOf 741) (Val.of_bool true) le') =
            some (.Vint (ir ((x0 + q.xa.toNat : Nat) : Int))) := by tget; exact hxa
        adv
        apply wp_if_eval
        rw [Exec.evalExpr, eval_hitsLab (s := { s with lab := q.lab }) hF1 hM' hD hb (hq.lab.1 _ hb) (eval_tv hxb1) rfl,
          eval_tv (by tget; exact hpv')]
        simp only [typeof, cop]
        rw [ir_eq hkb hv]
        try simp only [bool_val_of_bool]
        have fin : ∀ (q' : Sparse.RefineSg.Part) le2 m2, Sparse.RefineSg.scanL s.hits x0 v g q' = R →
            PartOK C.P.n x0 nn q' → q'.xc = q.xc → q'.xd = q.xd → q'.xb = q.xb + 1 →
            PartT le2 x0 q' → MemOk C m2 { s with lab := q'.lab } →
            Frame slIds le le2 →
            ∃ (q2 : Sparse.RefineSg.Part) (g' : Nat), PartOK C.P.n x0 nn q2 ∧ q2.xc + 1 - q2.xb ≤ g' ∧
              (q2.xc + 1 - q2.xb).toNat < (q.xc + 1 - q.xb).toNat ∧ q2.xc = p.xc ∧ q2.xd = p.xd ∧
              Sparse.RefineSg.scanL s.hits x0 v g' q2 = R ∧ PartT le2 x0 q2 ∧
              MemOk C m2 { s with lab := q2.lab } ∧ Frame slIds le le2 := by
          intro q' le2 m2 hr hok e1 e2 e3 hT2 hM2 hf2
          exact ⟨q', g, hok, by omega, by omega, e1.trans hqc, e2.trans hqd, hr, hT2, hM2, hf2⟩
        by_cases he : s.hits (q.lab (x0 + q.xb.toNat)).toNat = v
        · simp only [he, decide_true, ite_true]
          rw [if_pos he] at hrun
          have ha : x0 + q.xa.toNat < C.P.n := by omega
          adv
          apply wp_set_eval
          rw [eval_labI (s := { s with lab := q.lab }) hF1 hM' hD ha (eval_tv hxa1) rfl]
          try dsimp only
          have hF2 := hF1.st (x := sparse.id.«t1») (v := .Vint (ir (q.lab (x0 + q.xa.toNat))))
          adv
          refine wp_labStore (s := { s with lab := q.lab }) hF2 hM' hD ha (eval_tv (by tget; first | exact hxa | exact hxa1)) rfl
            (eval_labI (s := { s with lab := q.lab }) hF2 hM' hD hb (eval_tv (by tget; first | exact hxb | exact hxb1)) rfl) rfl ?_
          intro m2 hM2
          adv
          refine wp_labStore (s := { s with lab := Sparse.RefineSg.upd q.lab (x0 + q.xa.toNat) (q.lab (x0 + q.xb.toNat)) })
            hF2 hM2 hD hb (eval_tv (by tget; first | exact hxb | exact hxb1)) rfl
            (x := q.lab (x0 + q.xa.toNat)) (eval_tv (v := .Vint (ir (q.lab (x0 + q.xa.toNat)))) (by tget <;> rfl)) rfl ?_
          intro m3 hM3
          adv
          refine wp_inc (c := ((x0 + q.xa.toNat : Nat) : Int)) ?_ ?_
          · tget; first | exact hxa | exact hxa1
          adv
          refine wp_inc (c := ((x0 + q.xb.toNat : Nat) : Int)) ?_ ?_
          · tget; first | exact hxb | exact hxb1
          refine ⟨by tr, by tr, fin _ _ m3 hrun ⟨hq.lab.swap hn ha hb, hq.seg, by (try dsimp only); omega, by (try dsimp only); omega,
            by (try dsimp only); omega, hq.cd, hq.dn⟩ rfl rfl rfl ⟨by gq, by gq, by tget; exact hT'.xc, by tget; exact hT'.xd⟩ hM3 ?_⟩
          exact Frame.set' (Frame.set' (Frame.set' (hfr1 _) (by simp) _) (by simp) _) (by simp) _
        · simp only [he, decide_false, Bool.false_eq_true, ite_false]
          rw [if_neg he] at hrun
          apply wp_skip
          adv
          refine wp_inc (c := ((x0 + q.xb.toNat : Nat) : Int)) ?_ ?_
          · tget; first | exact hxb | exact hxb1
          refine ⟨by tr, by tr, fin _ _ m' hrun ⟨hq.lab, hq.seg, hq.a0, by (try dsimp only); omega,
            by (try dsimp only); omega, hq.cd, hq.dn⟩ rfl rfl rfl ⟨by tget; exact hT'.xa, by gq, by tget; exact hT'.xc, by tget; exact hT'.xd⟩ hM' ?_⟩
          exact Frame.set' (hfr1 _) (by simp) _
      · simp only [show v < s.hits (q.lab (x0 + q.xb.toNat)).toNat by omega, decide_true, Bool.not_true,
          Bool.false_eq_true, ite_false]
        rw [if_neg hkv] at hrun
        apply wp_break
        subst hrun
        exact ⟨by tr, by tr, hQ _ _ (hfr1 _) ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by tget; exact hT'.xc,
          by tget; exact hT'.xd⟩ hM'⟩
    · simp only [show (x0 : Int) + q.xc < (x0 : Int) + q.xb by omega, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      have e : Sparse.RefineSg.scanL s.hits x0 v g q = q := by
        cases g <;> simp [Sparse.RefineSg.scanL, hbc]
      rw [e] at hrun
      subst hrun
      apply wp_break
      exact ⟨by tr, by tr, hQ _ _ (hfr1 _) ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by tget; exact hT'.xc,
        by tget; exact hT'.xd⟩ hM'⟩
  · rintro w le' m' ⟨q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    apply wp_skip
    exact ⟨by tr, by tr, _, h3, q, g, h1, h2, rfl, h4, h5, h6, h7, h8, h9⟩

abbrev srIds : List ident := [idOf 742, sparse.id.«xc», sparse.id.«xd», sparse.id.«t1»]

/-- `while (xc >= xb && y[*xc] >= v) { if (y[*xc] == v) { swap(*xc, *xd); --xd; } --xc; }` -/
theorem wp_scanR {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn g0 : Nat} {v : Int} {p : Sparse.RefineSg.Part}
    (hM : MemOk C m { s with lab := p.lab }) (hp : PartOK C.P.n x0 nn p) (hg0 : p.xc + 1 - p.xb ≤ g0)
    (hT : PartT le x0 p) (hv : InInt v) (hpv : PTree.get sparse.id.«pv» le = some (.Vint (ir v)))
    (hQ : ∀ le' m', Frame srIds le le' → PartT le' x0 (Sparse.RefineSg.scanR s.hits x0 v g0 p) →
      MemOk C m' { s with lab := (Sparse.RefineSg.scanR s.hits x0 v g0 p).lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f scanRLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.scanR s.hits x0 v g0 p = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ q.xc + 1 - q.xb ≤ g ∧
      w = (q.xc + 1 - q.xb).toNat ∧ q.xa = p.xa ∧ q.xb = p.xb ∧
      Sparse.RefineSg.scanR s.hits x0 v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame srIds le le')
    (J := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ q.xc + 1 - q.xb ≤ g ∧
      (q.xc + 1 - q.xb).toNat < w ∧ q.xa = p.xa ∧ q.xb = p.xb ∧
      Sparse.RefineSg.scanR s.hits x0 v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame srIds le le')
    ?_ ?_ (n := (p.xc + 1 - p.xb).toNat) ⟨p, g0, hp, hg0, rfl, rfl, rfl, hR, hT, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨q, g, hq, hg, rfl, hqa, hqb, hrun, hT', hM', hfr⟩
    have hF' := hF.frame hfr
    have := hq.a0; have := hq.ab; have := hq.bc; have := hq.cd; have := hq.dn; have := hq.seg
    have hpv' : PTree.get sparse.id.«pv» le' = some (.Vint (ir v)) := by rw [hfr _ (by decide)]; exact hpv
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hT'.xb, hT'.xc, typeof, cop]
    rw [ir_lt (a := (x0 : Int) + q.xc) (b := (x0 : Int) + q.xb) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfr1 : ∀ v1, Frame srIds le (PTree.set (idOf 742) v1 le') := fun v1 => Frame.set' hfr (by simp) _
    by_cases hbc : q.xb ≤ q.xc
    · simp only [show ¬ ((x0 : Int) + q.xc < (x0 : Int) + q.xb) by omega, decide_false, Bool.not_false, ite_true]
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [Sparse.RefineSg.scanR, ge_iff_le, if_pos hbc] at hrun
      have hc : x0 + q.xc.toNat < C.P.n := by omega
      have hd : x0 + q.xd.toNat < C.P.n := by omega
      have hxc : PTree.get sparse.id.«xc» le' = some (.Vint (ir ((x0 + q.xc.toNat : Nat) : Int))) := by
        rw [hT'.xc, absI (by omega)]
      have hxd : PTree.get sparse.id.«xd» le' = some (.Vint (ir ((x0 + q.xd.toNat : Nat) : Int))) := by
        rw [hT'.xd, absI (by omega)]
      have hkc := hI.hits (q.lab (x0 + q.xc.toNat)).toNat
      adv
      apply wp_set_eval
      rw [Exec.evalExpr, Exec.evalExpr, eval_hitsLab (s := { s with lab := q.lab }) hF' hM' hD hc (hq.lab.1 _ hc) (eval_tv hxc) rfl,
        eval_tv hpv']
      simp only [typeof, cop]
      rw [ir_lt hkc hv, cast_bool]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_of_bool]
      by_cases hkv : v ≤ s.hits (q.lab (x0 + q.xc.toNat)).toNat
      · simp only [show ¬ (s.hits (q.lab (x0 + q.xc.toNat)).toNat < v) by omega, decide_false, Bool.not_false,
          ite_true]
        rw [if_pos hkv] at hrun
        apply wp_skip
        have hF1 : Fix C (PTree.set (idOf 742) (Val.of_bool true) le') := hF'.st
        have hxc1 : PTree.get sparse.id.«xc» (PTree.set (idOf 742) (Val.of_bool true) le') =
            some (.Vint (ir ((x0 + q.xc.toNat : Nat) : Int))) := by tget; exact hxc
        have hxd1 : PTree.get sparse.id.«xd» (PTree.set (idOf 742) (Val.of_bool true) le') =
            some (.Vint (ir ((x0 + q.xd.toNat : Nat) : Int))) := by tget; exact hxd
        adv
        apply wp_if_eval
        rw [Exec.evalExpr, eval_hitsLab (s := { s with lab := q.lab }) hF1 hM' hD hc (hq.lab.1 _ hc) (eval_tv hxc1) rfl,
          eval_tv (by tget; exact hpv')]
        simp only [typeof, cop]
        rw [ir_eq hkc hv]
        try simp only [bool_val_of_bool]
        have fin : ∀ (q' : Sparse.RefineSg.Part) le2 m2, Sparse.RefineSg.scanR s.hits x0 v g q' = R →
            PartOK C.P.n x0 nn q' → q'.xa = q.xa → q'.xb = q.xb → q'.xc = q.xc - 1 →
            PartT le2 x0 q' → MemOk C m2 { s with lab := q'.lab } →
            Frame srIds le le2 →
            ∃ (q2 : Sparse.RefineSg.Part) (g' : Nat), PartOK C.P.n x0 nn q2 ∧ q2.xc + 1 - q2.xb ≤ g' ∧
              (q2.xc + 1 - q2.xb).toNat < (q.xc + 1 - q.xb).toNat ∧ q2.xa = p.xa ∧ q2.xb = p.xb ∧
              Sparse.RefineSg.scanR s.hits x0 v g' q2 = R ∧ PartT le2 x0 q2 ∧
              MemOk C m2 { s with lab := q2.lab } ∧ Frame srIds le le2 := by
          intro q' le2 m2 hr hok e1 e2 e3 hT2 hM2 hf2
          exact ⟨q', g, hok, by omega, by omega, e1.trans hqa, e2.trans hqb, hr, hT2, hM2, hf2⟩
        by_cases he : s.hits (q.lab (x0 + q.xc.toNat)).toNat = v
        · simp only [he, decide_true, ite_true]
          rw [if_pos he] at hrun
          adv
          apply wp_set_eval
          rw [eval_labI (s := { s with lab := q.lab }) hF1 hM' hD hc (eval_tv hxc1) rfl]
          try dsimp only
          have hF2 := hF1.st (x := sparse.id.«t1») (v := .Vint (ir (q.lab (x0 + q.xc.toNat))))
          adv
          refine wp_labStore (s := { s with lab := q.lab }) hF2 hM' hD hc (eval_tv (by tget; first | exact hxc | exact hxc1)) rfl
            (eval_labI (s := { s with lab := q.lab }) hF2 hM' hD hd (eval_tv (by tget; first | exact hxd | exact hxd1)) rfl) rfl ?_
          intro m2 hM2
          adv
          refine wp_labStore (s := { s with lab := Sparse.RefineSg.upd q.lab (x0 + q.xc.toNat) (q.lab (x0 + q.xd.toNat)) })
            hF2 hM2 hD hd (eval_tv (by tget; first | exact hxd | exact hxd1)) rfl
            (x := q.lab (x0 + q.xc.toNat)) (eval_tv (v := .Vint (ir (q.lab (x0 + q.xc.toNat)))) (by tget <;> rfl)) rfl ?_
          intro m3 hM3
          adv
          apply wp_set_eval
          rw [eval_subI1 (by tget; exact hT'.xd)]
          adv
          apply wp_set_eval
          rw [eval_subI1 (by tget; exact hT'.xc)]
          refine ⟨by tr, by tr, fin _ _ m3 hrun ⟨hq.lab.swap hn hc hd, hq.seg, hq.a0, hq.ab,
            by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩ rfl rfl rfl
            ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by gq, by gq⟩ hM3 ?_⟩
          exact Frame.set' (Frame.set' (Frame.set' (hfr1 _) (by simp) _) (by simp) _) (by simp) _
        · simp only [he, decide_false, Bool.false_eq_true, ite_false]
          rw [if_neg he] at hrun
          apply wp_skip
          adv
          apply wp_set_eval
          rw [eval_subI1 (by tget; exact hT'.xc)]
          refine ⟨by tr, by tr, fin _ _ m' hrun ⟨hq.lab, hq.seg, hq.a0, hq.ab,
            by (try dsimp only); omega, by (try dsimp only); omega, hq.dn⟩ rfl rfl rfl
            ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by gq, by tget; exact hT'.xd⟩ hM' ?_⟩
          exact Frame.set' (hfr1 _) (by simp) _
      · simp only [show s.hits (q.lab (x0 + q.xc.toNat)).toNat < v by omega, decide_true, Bool.not_true,
          Bool.false_eq_true, ite_false]
        rw [if_neg hkv] at hrun
        apply wp_break
        subst hrun
        exact ⟨by tr, by tr, hQ _ _ (hfr1 _) ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by tget; exact hT'.xc,
          by tget; exact hT'.xd⟩ hM'⟩
    · simp only [show (x0 : Int) + q.xc < (x0 : Int) + q.xb by omega, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false]
      apply wp_set_eval
      simp only [Exec.evalExpr]
      apply wp_if_eval
      simp only [Exec.evalExpr, temps_gss, typeof, bool_val_zero, Bool.false_eq_true, ite_false]
      have e : Sparse.RefineSg.scanR s.hits x0 v g q = q := by
        cases g <;> simp [Sparse.RefineSg.scanR, show ¬ q.xb ≤ q.xc from hbc]
      rw [e] at hrun
      subst hrun
      apply wp_break
      exact ⟨by tr, by tr, hQ _ _ (hfr1 _) ⟨by tget; exact hT'.xa, by tget; exact hT'.xb, by tget; exact hT'.xc,
        by tget; exact hT'.xd⟩ hM'⟩
  · rintro w le' m' ⟨q, g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    apply wp_skip
    exact ⟨by tr, by tr, _, h3, q, g, h1, h2, rfl, h4, h5, h6, h7, h8, h9⟩

abbrev plIds : List ident :=
  [idOf 741, sparse.id.«xa», sparse.id.«xb», sparse.id.«t1», idOf 742, sparse.id.«xc», sparse.id.«xd»]

/-- `for (;;) { scanL; scanR; if (xb > xc) break; swap(*xb, *xc); ++xb; --xc; }` -/
theorem wp_partLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn g0 : Nat} {v : Int} {p : Sparse.RefineSg.Part}
    (hM : MemOk C m { s with lab := p.lab }) (hp : PartOK C.P.n x0 nn p) (hg0 : (nn : Int) + 1 - p.xb ≤ g0)
    (hT : PartT le x0 p) (hv : InInt v) (hpv : PTree.get sparse.id.«pv» le = some (.Vint (ir v)))
    (hQ : ∀ le' m', Frame plIds le le' → PartT le' x0 (Sparse.RefineSg.partLoop s.hits x0 nn v g0 p) →
      MemOk C m' { s with lab := (Sparse.RefineSg.partLoop s.hits x0 nn v g0 p).lab } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f partLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.partLoop s.hits x0 nn v g0 p = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ (nn : Int) + 1 - q.xb ≤ g ∧
      w = ((nn : Int) + 1 - q.xb).toNat ∧
      Sparse.RefineSg.partLoop s.hits x0 nn v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame plIds le le')
    (J := fun w le' m' => ∃ (q : Sparse.RefineSg.Part) (g : Nat), PartOK C.P.n x0 nn q ∧ (nn : Int) + 1 - q.xb ≤ g ∧
      ((nn : Int) + 1 - q.xb).toNat < w ∧
      Sparse.RefineSg.partLoop s.hits x0 nn v g q = R ∧ PartT le' x0 q ∧ MemOk C m' { s with lab := q.lab } ∧
      Frame plIds le le')
    ?_ ?_ (n := ((nn : Int) + 1 - p.xb).toNat) ⟨p, g0, hp, hg0, rfl, hR, hT, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨q, g, hq, hg, rfl, hrun, hT', hM', hfr⟩
    have hF' := hF.frame hfr
    have := hq.a0; have := hq.ab; have := hq.bc; have := hq.cd; have := hq.dn; have := hq.seg
    have hpv' : PTree.get sparse.id.«pv» le' = some (.Vint (ir v)) := by rw [hfr _ (by decide)]; exact hpv
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [partLoop_succ] at hrun
    have hl := scanL_ok hn s.hits x0 nn v nn q hq (by omega)
    obtain ⟨h1, h2, h3⟩ := scans_ok hn s.hits x0 nn v hq
    adv
    have := hl.1.a0; have := hl.1.ab; have := hl.1.bc; have := hl.1.cd; have := hl.1.dn
    refine wp_scanL hF' hD hI hM' hq (g0 := nn) (by omega) hT' hv hpv' ?_
    intro le2 m2 hfr2 hT2 hM2
    have hF2 := hF'.frame hfr2
    adv
    refine wp_scanR hF2 hD hI hM2 hl.1 (g0 := nn) (by omega) hT2 hv (by rw [hfr2 _ (by decide)]; exact hpv') ?_
    intro le3 m3 hfr3 hT3 hM3
    have hF3 := hF2.frame hfr3
    change PartT le3 x0 (scans s.hits x0 nn v q) at hT3
    change MemOk C m3 { s with lab := (scans s.hits x0 nn v q).lab } at hM3
    generalize hP : scans s.hits x0 nn v q = P at hrun hT3 hM3 h1 h2 h3
    have := h1.a0; have := h1.ab; have := h1.bc; have := h1.cd; have := h1.dn
    have hfr3' : Frame plIds le le3 := by
      intro z hz
      rw [hfr3 z (nmem_sub (by decide) hz), hfr2 z (nmem_sub (by decide) hz)]
      exact hfr z hz
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hT3.xb, hT3.xc, typeof, cop]
    rw [ir_lt (a := (x0 : Int) + P.xc) (b := (x0 : Int) + P.xb) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hbc : P.xb > P.xc
    · simp only [show (x0 : Int) + P.xc < (x0 : Int) + P.xb by omega, decide_true, ite_true]
      rw [if_pos hbc] at hrun
      apply wp_break
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr3' hT3 hM3⟩
    · simp only [show ¬ ((x0 : Int) + P.xc < (x0 : Int) + P.xb) by omega, decide_false, Bool.false_eq_true,
        ite_false]
      rw [if_neg hbc] at hrun
      have hlt := h3 (by omega)
      apply wp_skip
      have hb : x0 + P.xb.toNat < C.P.n := by omega
      have hc : x0 + P.xc.toNat < C.P.n := by omega
      have hxb : PTree.get sparse.id.«xb» le3 = some (.Vint (ir ((x0 + P.xb.toNat : Nat) : Int))) := by
        rw [hT3.xb, absI (by omega)]
      have hxc : PTree.get sparse.id.«xc» le3 = some (.Vint (ir ((x0 + P.xc.toNat : Nat) : Int))) := by
        rw [hT3.xc, absI (by omega)]
      adv
      apply wp_set_eval
      rw [eval_labI (s := { s with lab := P.lab }) hF3 hM3 hD hb (eval_tv hxb) rfl]
      try dsimp only
      have hF4 := hF3.st (x := sparse.id.«t1») (v := .Vint (ir (P.lab (x0 + P.xb.toNat))))
      adv
      refine wp_labStore (s := { s with lab := P.lab }) hF4 hM3 hD hb (eval_tv (by tget; exact hxb)) rfl
        (eval_labI (s := { s with lab := P.lab }) hF4 hM3 hD hc (eval_tv (by tget; exact hxc)) rfl) rfl ?_
      intro m4 hM4
      adv
      refine wp_labStore (s := { s with lab := Sparse.RefineSg.upd P.lab (x0 + P.xb.toNat) (P.lab (x0 + P.xc.toNat)) })
        hF4 hM4 hD hc (eval_tv (by tget; exact hxc)) rfl
        (x := P.lab (x0 + P.xb.toNat)) (eval_tv (v := .Vint (ir (P.lab (x0 + P.xb.toNat)))) (by tget <;> rfl)) rfl ?_
      intro m5 hM5
      adv
      refine wp_inc (c := ((x0 + P.xb.toNat : Nat) : Int)) ?_ ?_
      · tget; exact hxb
      adv
      apply wp_set_eval
      rw [eval_subI1 (by tget; exact hT3.xc)]
      refine ⟨by tr, by tr, { P with lab := Sparse.RefineSg.swap P.lab (x0 + P.xb.toNat) (x0 + P.xc.toNat), xb := P.xb + 1, xc := P.xc - 1 }, g, ⟨h1.lab.swap hn hb hc, h1.seg, h1.a0, by (try dsimp only); omega,
        by (try dsimp only); omega, by (try dsimp only); omega, h1.dn⟩, by (try dsimp only); omega, by (try dsimp only); omega, hrun,
        ⟨by tget; exact hT3.xa, by gq, by gq, by tget; exact hT3.xd⟩, hM5, ?_⟩
      exact Frame.set' (Frame.set' (Frame.set' hfr3' (by simp) _) (by simp) _) (by simp) _
  · rintro w le' m' ⟨q, g, h1, h2, h3, h4, h5, h6, h7⟩
    apply wp_skip
    exact ⟨by tr, by tr, _, h3, q, g, h1, h2, rfl, h4, h5, h6, h7⟩

abbrev swIds : List ident := [sparse.id.«t1», sparse.id.«xl», sparse.id.«xh», sparse.id.«s»]

/-- `for (; s > 0; --s) { swap(*xl, *xh); ++xl; ++xh; }` (both exchange loops). -/
theorem wp_swapRun {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hD : Dims C.P) {p q k0 : Nat} {L : Nat → Int}
    (hM : MemOk C m { s with lab := L }) (hL : LabOK C.P.n L) (hp : p + k0 ≤ C.P.n) (hq : q + k0 ≤ C.P.n)
    (hxl : PTree.get sparse.id.«xl» le = some (.Vint (ir (p : Int))))
    (hxh : PTree.get sparse.id.«xh» le = some (.Vint (ir (q : Int))))
    (hs : PTree.get sparse.id.«s» le = some (.Vint (ir (k0 : Int))))
    (hQ : ∀ le' m', Frame swIds le le' →
      MemOk C m' { s with lab := Sparse.RefineSg.swapRun p q k0 0 L } → Q.normal E0 empty_env le' m') :
    Wp xi sge f swapLoop1 Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hR : Sparse.RefineSg.swapRun p q k0 0 L = R at hQ
  refine wp_loopE
    (I := fun w le' m' => ∃ (i : Nat) (L' : Nat → Int), i ≤ k0 ∧ w = k0 - i ∧ LabOK C.P.n L' ∧
      Sparse.RefineSg.swapRun p q (k0 - i) i L' = R ∧
      PTree.get sparse.id.«xl» le' = some (.Vint (ir ((p + i : Nat) : Int))) ∧
      PTree.get sparse.id.«xh» le' = some (.Vint (ir ((q + i : Nat) : Int))) ∧
      PTree.get sparse.id.«s» le' = some (.Vint (ir ((k0 - i : Nat) : Int))) ∧
      MemOk C m' { s with lab := L' } ∧ Frame swIds le le')
    (J := fun w le' m' => ∃ (i : Nat) (L' : Nat → Int), i < k0 ∧ w = k0 - i ∧ LabOK C.P.n L' ∧
      Sparse.RefineSg.swapRun p q (k0 - (i + 1)) (i + 1) L' = R ∧
      PTree.get sparse.id.«xl» le' = some (.Vint (ir ((p + (i + 1) : Nat) : Int))) ∧
      PTree.get sparse.id.«xh» le' = some (.Vint (ir ((q + (i + 1) : Nat) : Int))) ∧
      PTree.get sparse.id.«s» le' = some (.Vint (ir ((k0 - i : Nat) : Int))) ∧
      MemOk C m' { s with lab := L' } ∧ Frame swIds le le')
    ?_ ?_ (n := k0) ⟨0, L, Nat.zero_le _, rfl, hL, by simpa using hR, by simpa using hxl, by simpa using hxh,
      by simpa using hs, hM, Frame.refl _ _⟩
  · rintro w le' m' ⟨i, L', hi, rfl, hL', hrun, hxl', hxh', hs', hM', hfr⟩
    have hF' := hF.frame hfr
    adv
    apply wp_if_eval
    simp only [Exec.evalExpr, hs', typeof, cop]
    rw [ir_lt (a := 0) (b := ((k0 - i : Nat) : Int)) (by decide) ⟨by omega, by omega⟩]
    by_cases hk : i < k0
    · simp only [show (0 : Int) < ((k0 - i : Nat) : Int) by omega, decide_true, ite_true]
      obtain ⟨k, hk'⟩ : ∃ k, k0 - i = k + 1 := ⟨k0 - i - 1, by omega⟩
      rw [hk'] at hrun
      simp only [Sparse.RefineSg.swapRun] at hrun
      apply wp_skip
      have ha : p + i < C.P.n := by omega
      have hb : q + i < C.P.n := by omega
      adv
      apply wp_set_eval
      rw [eval_labI (s := { s with lab := L' }) hF' hM' hD ha (eval_tv hxl') rfl]
      try dsimp only
      have hF4 := hF'.st (x := sparse.id.«t1») (v := .Vint (ir (L' (p + i))))
      adv
      refine wp_labStore (s := { s with lab := L' }) hF4 hM' hD ha (eval_tv (by tget; exact hxl')) rfl
        (eval_labI (s := { s with lab := L' }) hF4 hM' hD hb (eval_tv (by tget; exact hxh')) rfl) rfl ?_
      intro m4 hM4
      adv
      refine wp_labStore (s := { s with lab := Sparse.RefineSg.upd L' (p + i) (L' (q + i)) })
        hF4 hM4 hD hb (eval_tv (by tget; exact hxh')) rfl
        (x := L' (p + i)) (eval_tv (v := .Vint (ir (L' (p + i)))) (by tget <;> rfl)) rfl ?_
      intro m5 hM5
      adv
      refine wp_inc (c := ((p + i : Nat) : Int)) ?_ ?_
      · tget; exact hxl'
      refine wp_incr (c := ((q + i : Nat) : Int)) ?_ ?_
      · tget; exact hxh'
      refine ⟨by tr, by tr, i, _, hk, rfl, hL'.swap hn ha hb, ?_, by gq, by gq, by tget; exact hs', hM5, ?_⟩
      · rw [show k0 - (i + 1) = k by omega]; exact hrun
      · exact Frame.set' (Frame.set' (Frame.set' hfr (by simp) _) (by simp) _) (by simp) _
    · simp only [show ¬ (0 : Int) < ((k0 - i : Nat) : Int) by omega, decide_false, Bool.false_eq_true, ite_false]
      apply wp_break
      rw [show k0 - i = 0 by omega] at hrun
      simp only [Sparse.RefineSg.swapRun] at hrun
      subst hrun
      exact ⟨by tr, by tr, hQ _ _ hfr hM'⟩
  · rintro w le' m' ⟨i, L', hi, rfl, hL', hrun, hxl', hxh', hs', hM', hfr⟩
    adv
    apply wp_set_eval
    rw [eval_sub1 (by omega) hs']
    refine ⟨by tr, by tr, k0 - (i + 1), by omega, i + 1, L', by omega, rfl, hL', hrun, by tget; exact hxl',
      by tget; exact hxh', by tget; rw [show k0 - i - 1 = k0 - (i + 1) by omega], hM', Frame.set' hfr (by simp) _⟩

/-! ## The pivot -/

theorem wp_setE {f : function} {Q : Post} {le : temp_env} {m : mem} {x : ident} {ex : expr} {v : val}
    (h : Exec.evalExpr sge empty_env le m ex = some v) (hQ : Q.normal E0 empty_env (PTree.set x v le) m) :
    Wp xi sge f (.Sset x ex) Q empty_env le m := by
  apply wp_set_eval
  rw [h]
  exact hQ

theorem ir_divs' {a b : Nat} (ha : a < 2147483648) (hb0 : 0 < b) (hb : b < 2147483648) :
    Lib.Integers.Int.divs (ir (a : Int)) (ir (b : Int)) = ir ((a / b : Nat) : Int) := by
  show WordCore.repr 32 (ZArith.BinInt.Z.quot (WordCore.signed _) (WordCore.signed _)) = _
  congr 1
  apply intOfZ_injective
  simp only [ZArith.BinInt.Z.quot, intOfZ_zOfInt]
  rw [intOfZ_signed (by decide), intOfZ_signed (by decide)]
  show Int.tdiv (bv32 (ir a)).toInt (bv32 (ir b)).toInt = _
  rw [toInt_ir ⟨by omega, by omega⟩, toInt_ir ⟨by omega, by omega⟩,
    Int.tdiv_eq_ediv_of_nonneg (by omega)]
  push_cast; rfl

theorem div_ii' (x y : Lib.Integers.int) (m : mem) :
    sem_binary_operation sge.genv_cenv .Odiv (.Vint x) tint (.Vint y) tint m =
      if Lib.Integers.Int.eq y Lib.Integers.Int.zero ||
          (Lib.Integers.Int.eq x (Lib.Integers.Int.repr Lib.Integers.Int.min_signed) &&
            Lib.Integers.Int.eq y Lib.Integers.Int.mone) then none
      else some (.Vint (Lib.Integers.Int.divs x y)) := rfl

theorem eval_div2 {e : env} {le : temp_env} {m : mem} {nn : Nat} (hn : nn < 2147483648)
    (h : PTree.get sparse.id.«nn» le = some (.Vint (ir (nn : Int)))) :
    Exec.evalExpr sge e le m (.Ebinop .Odiv (tv sparse.id.«nn») (ci 2 tint) tint) =
      some (.Vint (ir ((nn / 2 : Nat) : Int))) := by
  simp only [Exec.evalExpr, h, typeof, div_ii']
  have e1 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.zero = false := by decide
  have e2 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.mone = false := by decide
  rw [e1, e2, Bool.and_false, Bool.or_false]
  simp only [Bool.false_eq_true, ite_false]
  exact congrArg (fun z => some (val.Vint z)) (ir_divs' (a := nn) (b := 2) hn (by decide) (by decide))

theorem med3_in {a b c : Int} (ha : InInt a) (hb : InInt b) (hc : InInt c) :
    InInt (Sparse.RefineSg.med3 a b c) := by
  unfold Sparse.RefineSg.med3
  repeat (first | assumption | split)

/-- `t = (int) t;` -/
abbrev castT (t : ident) : statement := .Sset t (.Ecast (tv t) tint)

/-- SimplExpr's lowering of `t = NV_SGMED3(a, b, c)`. -/
abbrev med3T (t a b c : ident) : statement :=
  sk (.Sifthenelse (.Ebinop .Ole (tv a) (tv b) tint)
    (sk (.Sifthenelse (.Ebinop .Ole (tv b) (tv c) tint)
      (.Ssequence (sk (.Sset t (.Ecast (tv b) tint))) (castT t))
      (sk (.Sifthenelse (.Ebinop .Ole (tv c) (tv a) tint)
        (.Ssequence (.Ssequence (sk (.Sset t (.Ecast (tv a) tint))) (castT t)) (castT t))
        (.Ssequence (.Ssequence (sk (.Sset t (.Ecast (tv c) tint))) (castT t)) (castT t))))))
    (sk (.Sifthenelse (.Ebinop .Ole (tv a) (tv c) tint)
      (.Ssequence (sk (.Sset t (.Ecast (tv a) tint))) (castT t))
      (sk (.Sifthenelse (.Ebinop .Ole (tv c) (tv b) tint)
        (.Ssequence (.Ssequence (sk (.Sset t (.Ecast (tv b) tint))) (castT t)) (castT t))
        (.Ssequence (.Ssequence (sk (.Sset t (.Ecast (tv c) tint))) (castT t)) (castT t)))))))

theorem wp_med3T {f : function} {Q : Post} {le : temp_env} {m : mem} (t a b c : ident) {x y z : Int}
    (hx : InInt x) (hy : InInt y) (hz : InInt z)
    (ha : PTree.get a le = some (.Vint (ir x))) (hb : PTree.get b le = some (.Vint (ir y)))
    (hc : PTree.get c le = some (.Vint (ir z)))
    (hQ : ∀ le', Frame [t] le le' → PTree.get t le' = some (.Vint (ir (Sparse.RefineSg.med3 x y z))) →
      Q.normal E0 empty_env le' m) :
    Wp xi sge f (med3T t a b c) Q empty_env le m := by
  have fin1 : ∀ (u : ident) (w : Int), PTree.get u le = some (.Vint (ir w)) → w = Sparse.RefineSg.med3 x y z →
      ∀ (Q' : Post), (∀ le', Frame [t] le le' → PTree.get t le' = some (.Vint (ir (Sparse.RefineSg.med3 x y z))) →
        Q'.normal E0 empty_env le' m) →
      Wp xi sge f (.Ssequence (sk (.Sset t (.Ecast (tv u) tint))) (castT t)) Q' empty_env le m := by
    intro u w hu hw Q' hQ'
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hu, typeof, cast_int_self]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cast_int_self]
    refine hQ' _ (by frm) ?_
    rw [temps_gss, hw]
  have fin2 : ∀ (u : ident) (w : Int), PTree.get u le = some (.Vint (ir w)) → w = Sparse.RefineSg.med3 x y z →
      Wp xi sge f (.Ssequence (.Ssequence (sk (.Sset t (.Ecast (tv u) tint))) (castT t)) (castT t))
        Q empty_env le m := by
    intro u w hu hw
    apply wp_seq
    refine fin1 u w hu hw _ ?_
    intro le' hf ht
    simp only [seqPost, Post.after]
    apply wp_set_eval
    simp only [Exec.evalExpr, ht, typeof, cast_int_self]
    exact hQ _ (Frame.set' hf (by simp) _) (by rw [temps_gss])
  have cmp : ∀ (u v : ident) (wu wv : Int), InInt wu → InInt wv →
      PTree.get u le = some (.Vint (ir wu)) → PTree.get v le = some (.Vint (ir wv)) →
      Exec.evalExpr sge empty_env le m (.Ebinop .Ole (tv u) (tv v) tint) = some (Val.of_bool (decide (wu ≤ wv))) := by
    intro u v wu wv h1 h2 hu hv
    simp only [Exec.evalExpr, hu, hv, typeof, cop, ir_lt h2 h1]
    congr 2
    by_cases h : wu ≤ wv <;> simp [h] <;> omega
  adv
  apply wp_if_eval
  rw [cmp a b x y hx hy ha hb]
  simp only [typeof, bool_val_of_bool]
  by_cases hab : x ≤ y
  · simp only [hab, decide_true, ite_true]
    adv
    apply wp_if_eval
    rw [cmp b c y z hy hz hb hc]
    simp only [typeof, bool_val_of_bool]
    by_cases hbc : y ≤ z
    · simp only [hbc, decide_true, ite_true]
      exact fin1 b y hb (by simp [Sparse.RefineSg.med3, hab, hbc]) Q hQ
    · simp only [hbc, decide_false, Bool.false_eq_true, ite_false]
      adv
      apply wp_if_eval
      rw [cmp c a z x hz hx hc ha]
      simp only [typeof, bool_val_of_bool]
      by_cases hca : z ≤ x
      · simp only [hca, decide_true, ite_true]
        exact fin2 a x ha (by simp [Sparse.RefineSg.med3, hab, hbc, hca])
      · simp only [hca, decide_false, Bool.false_eq_true, ite_false]
        exact fin2 c z hc (by simp [Sparse.RefineSg.med3, hab, hbc, hca])
  · simp only [hab, decide_false, Bool.false_eq_true, ite_false]
    adv
    apply wp_if_eval
    rw [cmp a c x z hx hz ha hc]
    simp only [typeof, bool_val_of_bool]
    by_cases hac : x ≤ z
    · simp only [hac, decide_true, ite_true]
      exact fin1 a x ha (by simp [Sparse.RefineSg.med3, hab, hac]) Q hQ
    · simp only [hac, decide_false, Bool.false_eq_true, ite_false]
      adv
      apply wp_if_eval
      rw [cmp c b z y hz hy hc hb]
      simp only [typeof, bool_val_of_bool]
      by_cases hcb : z ≤ y
      · simp only [hcb, decide_true, ite_true]
        exact fin2 b y hb (by simp [Sparse.RefineSg.med3, hab, hac, hcb])
      · simp only [hcb, decide_false, Bool.false_eq_true, ite_false]
        exact fin2 c z hc (by simp [Sparse.RefineSg.med3, hab, hac, hcb])

/-- `hits[lab[e]]`. -/
abbrev hkx (e : expr) : expr := ix sparse.id.«hits» (ix sparse.id.«lab» e)

abbrev x0e : expr := tv sparse.id.«x0»
abbrev nne : expr := tv sparse.id.«nn»
abbrev half : expr := .Ebinop .Odiv nne (ci 2 tint) tint

/-- The pivot block of `sortindirect`. -/
abbrev pivotS : statement :=
  sk (.Sifthenelse (.Ebinop .Olt nne (ci 320 tint) tint)
    (.Ssequence (sk (.Sset sparse.id.«p1» (hkx x0e)))
      (.Ssequence (sk (.Sset sparse.id.«p2» (hkx (.Ebinop .Oadd x0e half tint))))
        (.Ssequence (sk (.Sset sparse.id.«p3» (hkx (.Ebinop .Osub (.Ebinop .Oadd x0e nne tint) (ci 1 tint) tint))))
          (.Ssequence (med3T (idOf 734) sparse.id.«p1» sparse.id.«p2» sparse.id.«p3») (.Sset sparse.id.«pv» (tv (idOf 734)))))))
    (.Ssequence (sk (.Sset sparse.id.«p1» (hkx x0e)))
      (.Ssequence (sk (.Sset sparse.id.«p2» (hkx (.Ebinop .Oadd x0e (ci 1 tint) tint))))
        (.Ssequence (sk (.Sset sparse.id.«p3» (hkx (.Ebinop .Oadd x0e (ci 2 tint) tint))))
          (.Ssequence
            (.Ssequence (med3T (idOf 735) sparse.id.«p1» sparse.id.«p2» sparse.id.«p3») (.Sset sparse.id.«sa» (tv (idOf 735))))
            (.Ssequence (sk (.Sset sparse.id.«p1» (hkx (.Ebinop .Osub (.Ebinop .Oadd x0e half tint) (ci 1 tint) tint))))
              (.Ssequence (sk (.Sset sparse.id.«p2» (hkx (.Ebinop .Oadd x0e half tint))))
                (.Ssequence (sk (.Sset sparse.id.«p3» (hkx (.Ebinop .Oadd (.Ebinop .Oadd x0e half tint) (ci 1 tint) tint))))
                  (.Ssequence
                    (.Ssequence (med3T (idOf 736) sparse.id.«p1» sparse.id.«p2» sparse.id.«p3») (.Sset sparse.id.«sd» (tv (idOf 736))))
                    (.Ssequence (sk (.Sset sparse.id.«p1» (hkx (.Ebinop .Osub (.Ebinop .Oadd x0e nne tint) (ci 3 tint) tint))))
                      (.Ssequence (sk (.Sset sparse.id.«p2» (hkx (.Ebinop .Osub (.Ebinop .Oadd x0e nne tint) (ci 2 tint) tint))))
                        (.Ssequence (sk (.Sset sparse.id.«p3» (hkx (.Ebinop .Osub (.Ebinop .Oadd x0e nne tint) (ci 1 tint) tint))))
                          (.Ssequence
                            (.Ssequence (med3T (idOf 737) sparse.id.«p1» sparse.id.«p2» sparse.id.«p3») (.Sset sparse.id.«s» (tv (idOf 737))))
                            (.Ssequence (med3T (idOf 738) sparse.id.«sa» sparse.id.«sd» sparse.id.«s»)
                              (.Sset sparse.id.«pv» (tv (idOf 738)))))))))))))))))

abbrev pvIds : List ident :=
  [sparse.id.«p1», sparse.id.«p2», sparse.id.«p3», idOf 734, idOf 735, idOf 736, idOf 737, idOf 738,
   sparse.id.«pv», sparse.id.«sa», sparse.id.«sd», sparse.id.«s»]


theorem wp_pivotS {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {x0 nn : Nat}
    (hl : LabOK C.P.n s.lab) (hs : x0 + nn ≤ C.P.n) (h11 : 11 ≤ nn)
    (hx0 : PTree.get sparse.id.«x0» le = some (.Vint (ir (x0 : Int))))
    (hnn : PTree.get sparse.id.«nn» le = some (.Vint (ir (nn : Int))))
    (hQ : ∀ le', Frame pvIds le le' →
      PTree.get sparse.id.«pv» le' = some (.Vint (ir (Sparse.RefineSg.pivot s.hits s.lab x0 nn))) →
      Q.normal E0 empty_env le' m) :
    Wp xi sge f pivotS Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have ek : ∀ le' (ex : expr) (i : Nat), Frame pvIds le le' → i < nn →
      Exec.evalExpr sge empty_env le' m ex = some (.Vint (ir ((x0 + i : Nat) : Int))) → typeof ex = tint →
      Exec.evalExpr sge empty_env le' m (hkx ex) = some (.Vint (ir (s.hits (s.lab (x0 + i)).toNat))) :=
    fun le' ex i hf hi he ht => eval_hitsLab (hF.frame hf) hM hD (by omega) (hl.1 _ (by omega)) he ht
  have kI : ∀ i, InInt (s.hits (s.lab (x0 + i)).toNat) := fun i => hI.hits _
  have gx : ∀ le', Frame pvIds le le' → PTree.get sparse.id.«x0» le' = some (.Vint (ir (x0 : Int))) :=
    fun le' hf => (hf _ (by decide)).trans hx0
  have gn : ∀ le', Frame pvIds le le' → PTree.get sparse.id.«nn» le' = some (.Vint (ir (nn : Int))) :=
    fun le' hf => (hf _ (by decide)).trans hnn
  -- the index expressions
  have e0 : ∀ le', Frame pvIds le le' → Exec.evalExpr sge empty_env le' m x0e = some (.Vint (ir ((x0 + 0 : Nat) : Int))) :=
    fun le' hf => by simp only [Exec.evalExpr, gx le' hf]; rfl
  have eadd : ∀ le' (c : Int) (i : Nat), Frame pvIds le le' → (i : Int) = c →
      Exec.evalExpr sge empty_env le' m (.Ebinop .Oadd x0e (ci c tint) tint) = some (.Vint (ir ((x0 + i : Nat) : Int))) :=
    fun le' c i hf hc => by simp only [Exec.evalExpr, gx le' hf, typeof, cop, ir_add]; exact ir_congr (by omega)
  have esub : ∀ le' (c : Int) (i : Nat), Frame pvIds le le' → (i : Int) = nn - c →
      Exec.evalExpr sge empty_env le' m (.Ebinop .Osub (.Ebinop .Oadd x0e nne tint) (ci c tint) tint) =
        some (.Vint (ir ((x0 + i : Nat) : Int))) :=
    fun le' c i hf hc => by
      simp only [Exec.evalExpr, gx le' hf, gn le' hf, typeof, cop, ir_add, ir_sub]; exact ir_congr (by omega)
  have eh0 : ∀ le', Frame pvIds le le' →
      Exec.evalExpr sge empty_env le' m (.Ebinop .Oadd x0e half tint) = some (.Vint (ir ((x0 + nn / 2 : Nat) : Int))) :=
    fun le' hf => by
      rw [Exec.evalExpr, Exec.evalExpr, eval_div2 (by omega) (gn le' hf), gx le' hf]
      simp only [typeof, cop, ir_add]; exact ir_congr (by omega)
  have ehm : ∀ le', Frame pvIds le le' →
      Exec.evalExpr sge empty_env le' m (.Ebinop .Osub (.Ebinop .Oadd x0e half tint) (ci 1 tint) tint) =
        some (.Vint (ir ((x0 + (nn / 2 - 1) : Nat) : Int))) :=
    fun le' hf => by
      rw [Exec.evalExpr, eh0 le' hf]
      simp only [Exec.evalExpr, typeof, cop, ir_sub]; exact ir_congr (by omega)
  have ehp : ∀ le', Frame pvIds le le' →
      Exec.evalExpr sge empty_env le' m (.Ebinop .Oadd (.Ebinop .Oadd x0e half tint) (ci 1 tint) tint) =
        some (.Vint (ir ((x0 + (nn / 2 + 1) : Nat) : Int))) :=
    fun le' hf => by
      rw [Exec.evalExpr, eh0 le' hf]
      simp only [Exec.evalExpr, typeof, cop, ir_add]; exact ir_congr (by omega)
  adv
  apply wp_if_eval
  simp only [Exec.evalExpr, hnn, typeof, cop]
  rw [ir_lt (a := (nn : Int)) (b := 320) ⟨by omega, by omega⟩ (by decide)]
  by_cases h320 : nn < 320
  · simp only [show (nn : Int) < 320 by omega, decide_true, ite_true]
    have epv : Sparse.RefineSg.pivot s.hits s.lab x0 nn =
        Sparse.RefineSg.med3 (s.hits (s.lab (x0 + 0)).toNat) (s.hits (s.lab (x0 + nn / 2)).toNat)
          (s.hits (s.lab (x0 + (nn - 1))).toNat) := by
      unfold Sparse.RefineSg.pivot; rw [if_pos h320]
    rw [epv] at hQ
    adv
    refine wp_setE (ek _ _ 0 (Frame.refl _ _) (by omega) (e0 _ (Frame.refl _ _)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn / 2) (by frm) (by omega) (eh0 _ (by frm)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn - 1) (by frm) (by omega) (esub _ 1 (nn - 1) (by frm) (by omega)) rfl) ?_
    seq1
    refine wp_med3T _ _ _ _ (kI 0) (kI (nn / 2)) (kI (nn - 1)) (by tget) (by tget) (by tget) ?_
    intro le2 hf2 ht2
    apply wp_set_eval
    simp only [Exec.evalExpr, ht2]
    refine hQ _ ?_ (by rw [temps_gss])
    refine Frame.set' (fun z hz => ?_) (by simp) _
    rw [hf2 z (nmem_sub (by decide) hz)]
    revert z; frm
  · simp only [show ¬ (nn : Int) < 320 by omega, decide_false, Bool.false_eq_true, ite_false]
    have epv : Sparse.RefineSg.pivot s.hits s.lab x0 nn =
        Sparse.RefineSg.med3
          (Sparse.RefineSg.med3 (s.hits (s.lab (x0 + 0)).toNat) (s.hits (s.lab (x0 + 1)).toNat)
            (s.hits (s.lab (x0 + 2)).toNat))
          (Sparse.RefineSg.med3 (s.hits (s.lab (x0 + (nn / 2 - 1))).toNat) (s.hits (s.lab (x0 + nn / 2)).toNat)
            (s.hits (s.lab (x0 + (nn / 2 + 1))).toNat))
          (Sparse.RefineSg.med3 (s.hits (s.lab (x0 + (nn - 3))).toNat) (s.hits (s.lab (x0 + (nn - 2))).toNat)
            (s.hits (s.lab (x0 + (nn - 1))).toNat)) := by
      unfold Sparse.RefineSg.pivot; rw [if_neg h320]
    rw [epv] at hQ
    adv
    refine wp_setE (ek _ _ 0 (Frame.refl _ _) (by omega) (e0 _ (Frame.refl _ _)) rfl) ?_
    adv
    refine wp_setE (ek _ _ 1 (by frm) (by omega) (eadd _ 1 1 (by frm) (by omega)) rfl) ?_
    adv
    refine wp_setE (ek _ _ 2 (by frm) (by omega) (eadd _ 2 2 (by frm) (by omega)) rfl) ?_
    seq1; seq1
    refine wp_med3T _ _ _ _ (kI 0) (kI 1) (kI 2) (by tget) (by tget) (by tget) ?_
    intro le2 hf2 ht2
    have hF2 : Frame pvIds le le2 := by
      intro z hz
      rw [hf2 z (nmem_sub (by decide) hz)]
      revert z; frm
    apply wp_set_eval
    simp only [Exec.evalExpr, ht2]
    adv
    refine wp_setE (ek _ _ (nn / 2 - 1) (Frame.set' hF2 (by simp) _) (by omega) (ehm _ (Frame.set' hF2 (by simp) _)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn / 2) (Frame.set' (Frame.set' hF2 (by simp) _) (by simp) _) (by omega)
      (eh0 _ (Frame.set' (Frame.set' hF2 (by simp) _) (by simp) _)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn / 2 + 1) (Frame.set' (Frame.set' (Frame.set' hF2 (by simp) _) (by simp) _) (by simp) _) (by omega)
      (ehp _ (Frame.set' (Frame.set' (Frame.set' hF2 (by simp) _) (by simp) _) (by simp) _)) rfl) ?_
    seq1; seq1
    refine wp_med3T _ _ _ _ (kI (nn / 2 - 1)) (kI (nn / 2)) (kI (nn / 2 + 1)) (by tget) (by tget) (by tget) ?_
    intro le3 hf3 ht3
    have hF3 : Frame pvIds le le3 := by
      intro z hz
      rw [hf3 z (nmem_sub (by decide) hz)]
      rw [temps_gso (h := fun e => hz (by subst e; simp)), temps_gso (h := fun e => hz (by subst e; simp)),
        temps_gso (h := fun e => hz (by subst e; simp)), temps_gso (h := fun e => hz (by subst e; simp))]
      exact hF2 z hz
    apply wp_set_eval
    simp only [Exec.evalExpr, ht3]
    adv
    refine wp_setE (ek _ _ (nn - 3) (Frame.set' hF3 (by simp) _) (by omega) (esub _ 3 (nn - 3) (Frame.set' hF3 (by simp) _) (by omega)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn - 2) (Frame.set' (Frame.set' hF3 (by simp) _) (by simp) _) (by omega)
      (esub _ 2 (nn - 2) (Frame.set' (Frame.set' hF3 (by simp) _) (by simp) _) (by omega)) rfl) ?_
    adv
    refine wp_setE (ek _ _ (nn - 1) (Frame.set' (Frame.set' (Frame.set' hF3 (by simp) _) (by simp) _) (by simp) _) (by omega)
      (esub _ 1 (nn - 1) (Frame.set' (Frame.set' (Frame.set' hF3 (by simp) _) (by simp) _) (by simp) _) (by omega)) rfl) ?_
    seq1; seq1
    refine wp_med3T _ _ _ _ (kI (nn - 3)) (kI (nn - 2)) (kI (nn - 1)) (by tget) (by tget) (by tget) ?_
    intro le4 hf4 ht4
    have hF4 : Frame pvIds le le4 := by
      intro z hz
      rw [hf4 z (nmem_sub (by decide) hz)]
      rw [temps_gso (h := fun e => hz (by subst e; simp)), temps_gso (h := fun e => hz (by subst e; simp)),
        temps_gso (h := fun e => hz (by subst e; simp)), temps_gso (h := fun e => hz (by subst e; simp))]
      exact hF3 z hz
    apply wp_set_eval
    simp only [Exec.evalExpr, ht4]
    seq1
    refine wp_med3T _ _ _ _ (med3_in (kI 0) (kI 1) (kI 2)) (med3_in (kI (nn / 2 - 1)) (kI (nn / 2)) (kI (nn / 2 + 1)))
      (med3_in (kI (nn - 3)) (kI (nn - 2)) (kI (nn - 1)))
      ?_ ?_ (by tget) ?_
    · tget; (try rw [hf4 _ (by decide)]); (try tget); (try rw [hf3 _ (by decide)]); (try tget)
      (try rw [hf2 _ (by decide)]); (try tget)
    · tget; (try rw [hf4 _ (by decide)]); (try tget); (try rw [hf3 _ (by decide)]); (try tget)
    intro le5 hf5 ht5
    apply wp_set_eval
    simp only [Exec.evalExpr, ht5]
    refine hQ _ ?_ (by rw [temps_gss])
    refine Frame.set' (fun z hz => ?_) (by simp) _
    rw [hf5 z (nmem_sub (by decide) hz), temps_gso (h := fun e => hz (by subst e; simp))]
    exact hF4 z hz

end NautyVerified.Proofs.RefineSg
