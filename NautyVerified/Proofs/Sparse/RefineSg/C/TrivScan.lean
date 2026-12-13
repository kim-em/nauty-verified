import NautyVerified.Proofs.Sparse.RefineSg.C.Zero

/-!
# The trivial division's scan and write-back

`wp_trivScan`: `do { lj = lab[j]; if (vm2[lj] == mv2) hits[k++] = lj; else lab[v2++] = lj; }
while (ptn[j++] > level);` runs `trivScan`. `wp_trivBack`: `while (--k >= 0) { j = hits[k];
cst[j] = v2; lab[v3++] = j; }` runs `trivBack`.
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

section Cop
variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
  (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
variable (ce : composite_env) (m : mem) (a b : attr) (x y : Lib.Integers.int)

/-- `short == int`. -/
@[simp] theorem eq_si : Cfrontend.Cop.sem_binary_operation ce .Oeq (.Vint x) (Tint .I16 .Signed a)
    (.Vint y) (Tint .I32 .Signed b) m = some (Val.of_bool (Lib.Integers.Int.eq x y)) := rfl

end Cop

/-- Every `lab` entry below `n` is a vertex. -/
def LabR (P : Par) (lab : Nat → Int) : Prop := ∀ i < P.n, 0 ≤ lab i ∧ lab i < P.n

theorem LabR.upd {P : Par} {lab : Nat → Int} (h : LabR P lab) (c : Nat) {x : Int} (h0 : 0 ≤ x)
    (h1 : x < P.n) : LabR P (Sparse.RefineSg.upd lab c x) := fun i hi => by
  simp only [Sparse.RefineSg.upd]; split
  · exact ⟨h0, h1⟩
  · exact h i hi

abbrev tsIds : List ident :=
  [sparse.id.«lj», idOf 719, sparse.id.«k», idOf 720, sparse.id.«v2», idOf 718, sparse.id.«j»]

theorem wp_trivScan {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) (hI : Inv C.P s) {v1 : Nat} (hv1 : v1 < C.P.n)
    (hjt : PTree.get sparse.id.«j» le = some (.Vint (ir v1)))
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir 0)))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir v1)))
    (hmv2 : PTree.get sparse.id.«mv2» le = some (.Vint (ir s.mv2)))
    (hQ : ∀ le' m' (lab hits : Nat → Int) (v2 k j : Nat), Frame tsIds le le' →
      Sparse.RefineSg.trivScan C.P s.ptn s.vm2 s.mv2 (C.P.n - v1) v1 (s.lab, s.hits, v1, 0) =
        ((lab, hits, v2, k), j) →
      v1 ≤ v2 → v2 + k = j → j ≤ C.P.n → LabR C.P lab → (∀ i < k, 0 ≤ hits i ∧ hits i < C.P.n) →
      PTree.get sparse.id.«k» le' = some (.Vint (ir k)) →
      PTree.get sparse.id.«v2» le' = some (.Vint (ir v2)) →
      MemOk C m' { s with lab := lab, hits := hits } → Q.normal E0 empty_env le' m') :
    Wp xi sge f trivScanLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.trivScan C.P s.ptn s.vm2 s.mv2 (C.P.n - v1) v1 (s.lab, s.hits, v1, 0) = R at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (j g v2 k : Nat) (lab hits : Nat → Int), v1 ≤ j ∧ j < C.P.n ∧
      C.P.n - j ≤ g ∧ w = C.P.n - j ∧ v1 ≤ v2 ∧ v2 + k = j ∧
      Sparse.RefineSg.trivScan C.P s.ptn s.vm2 s.mv2 g j (lab, hits, v2, k) = R ∧
      LabR C.P lab ∧ (∀ i < k, 0 ≤ hits i ∧ hits i < C.P.n) ∧
      PTree.get sparse.id.«j» le' = some (.Vint (ir j)) ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir k)) ∧
      PTree.get sparse.id.«v2» le' = some (.Vint (ir v2)) ∧
      MemOk C m' { s with lab := lab, hits := hits } ∧ Frame tsIds le le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (j g v2 k : Nat) (lab hits : Nat → Int), v1 ≤ j ∧ j < C.P.n ∧
      C.P.n - j ≤ g + 1 ∧ w = C.P.n - j ∧ v1 ≤ v2 ∧ v2 + k = j + 1 ∧
      (if s.ptn j > C.P.level then Sparse.RefineSg.trivScan C.P s.ptn s.vm2 s.mv2 g (j + 1) (lab, hits, v2, k)
        else ((lab, hits, v2, k), j + 1)) = R ∧
      LabR C.P lab ∧ (∀ i < k, 0 ≤ hits i ∧ hits i < C.P.n) ∧
      PTree.get sparse.id.«j» le' = some (.Vint (ir j)) ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir k)) ∧
      PTree.get sparse.id.«v2» le' = some (.Vint (ir v2)) ∧
      MemOk C m' { s with lab := lab, hits := hits } ∧ Frame tsIds le le'
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := C.P.n - v1) ⟨rfl, rfl, v1, C.P.n - v1, v1, 0, s.lab, s.hits, Nat.le_refl _, hv1,
      Nat.le_refl _, rfl, Nat.le_refl _, rfl, hr, hI.lab, fun i h => absurd h (by omega), hjt, hkt, hv2t,
      hM, Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, j, g, v2, k, lab, hits, hj1, hj2, hg, rfl, hv12, hvk, hrun, hlab,
      hhits, hjt', hkt', hv2t', hM', hfr⟩
    have hF' := hF.frame hfr
    have hmv2' : PTree.get sparse.id.«mv2» le' = some (.Vint (ir s.mv2)) := by
      rw [hfr _ (by decide), hmv2]
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [Sparse.RefineSg.trivScan] at hrun
    have hl := hlab j hj2
    have hlj : (((lab j).toNat : Nat) : Int) = lab j := Int.toNat_of_nonneg hl.1
    have hljn : (lab j).toNat < C.P.n := by omega
    adv
    apply wp_set_eval
    rw [eval_ix hM'.lab hn hF'.lab (c := j) hj2 (by simp only [Exec.evalExpr]; exact hjt') rfl]
    adv
    apply wp_if_eval
    rw [Exec.evalExpr, eval_sx hM'.vm2 (by tget; exact hF'.vm2) (c := (lab j).toNat)
      (by have := hD.vm2; omega) (by omega) (by tget; simp only [RefineCells.I32]; rw [hlj])]
    rw [show Exec.evalExpr sge empty_env _ m' (tv sparse.id.«mv2») = some (val.Vint (ir s.mv2)) by
      simp only [Exec.evalExpr]; tget; exact hmv2']
    simp only [RefineCells.I32, typeof, eq_si, cop]
    have hv2r := hI.vm2 (lab j).toNat
    have hm2 := hI.mv2
    rw [ir_eq ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hfrc : ∀ le2 : temp_env, (∀ z, z ∉ tsIds → PTree.get z le2 = PTree.get z le') →
        Frame tsIds le le2 := fun le2 h z hz => (h z hz).trans (hfr z hz)
    by_cases hvm : s.vm2 (lab j).toNat = s.mv2
    · rw [if_pos (by simp [hvm])]
      simp only [hvm, ite_true] at hrun
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«k» _ = some (.Vint (ir k)) by tget; exact hkt']
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
      refine wp_storeI hM'.hits hn (by tget; exact hF'.hits) (c := k) (by omega)
        (by simp only [Exec.evalExpr]; tget) rfl (x := lab j)
        (by simp only [Exec.evalExpr]; tget) rfl ?_
      intro m2 hst2 harr2
      have hM2 := hM'.setHits (by omega) hst2 harr2
      exact ⟨by simp, rfl, j, g, v2, k + 1, lab, Sparse.RefineSg.upd hits k (lab j), hj1, hj2, hg, rfl,
        hv12, by omega, hrun, hlab, fun i hi => by
          simp only [Sparse.RefineSg.upd]; split
          · exact ⟨hl.1, by omega⟩
          · exact hhits i (by omega),
        by tget; exact hjt', by tget; rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega],
        by tget; exact hv2t', hM2,
        hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
    · rw [if_neg (by simp [hvm])]
      simp only [hvm, ite_false] at hrun
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«v2» _ = some (.Vint (ir v2)) by tget; exact hv2t']
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
      refine wp_storeI hM'.lab hn (by tget; exact hF'.lab) (c := v2) (by omega)
        (by simp only [Exec.evalExpr]; tget) rfl (x := lab j)
        (by simp only [Exec.evalExpr]; tget) rfl ?_
      intro m2 hst2 harr2
      have hM2 := hM'.setLab (by omega) hst2 harr2
      exact ⟨by simp, rfl, j, g, v2 + 1, k, Sparse.RefineSg.upd lab v2 (lab j), hits, hj1, hj2, hg, rfl,
        by omega, by omega, hrun, hlab.upd v2 hl.1 hl.2, hhits,
        by tget; exact hjt', by tget; exact hkt',
        by tget; rw [show ((v2 + 1 : Nat) : Int) = (v2 : Int) + 1 by omega], hM2,
        hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
  · rintro w t e' le' m' ⟨rfl, rfl, j, g, v2, k, lab, hits, hj1, hj2, hg, rfl, hv12, hvk, hrun, hlab,
      hhits, hjt', hkt', hv2t', hM2, hfr⟩
    have hF' := hF.frame hfr
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hjt', E0_append]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add, E0_append]
    apply wp_if_eval
    have hpe := eval_ix (ge := sge) (e := empty_env)
      (le := PTree.set sparse.id.«j» (.Vint (ir ((j : Int) + 1))) (PTree.set (idOf 718) (.Vint (ir j)) le'))
      hM2.ptn hn (by rw [temps_gso (i := sparse.id.«ptn») (j := sparse.id.«j»),
        temps_gso (i := sparse.id.«ptn») (j := idOf 718)]; exact hF'.ptn)
      (a := tv (idOf 718)) (c := j) hj2
      (by simp only [Exec.evalExpr]; rw [temps_gso, temps_gss]) rfl
    rw [Exec.evalExpr, hpe]
    simp only [Exec.evalExpr]
    rw [temps_gso (i := sparse.id.«level») (j := sparse.id.«j»),
      temps_gso (i := sparse.id.«level») (j := idOf 718), hF'.level]
    simp only [RefineCells.I32, typeof, cop]
    rw [ir_lt hD.lev (hI.ptn j)]
    have hfr2 : Frame tsIds le
        (PTree.set sparse.id.«j» (.Vint (ir ((j : Int) + 1))) (PTree.set (idOf 718) (.Vint (ir j)) le')) :=
      Frame.set' (Frame.set' hfr (by simp) _) (by simp) _
    by_cases hgt : C.P.level < s.ptn j
    · rw [ite_eq_left (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_true] at hrun
      have hj3 : j + 1 < C.P.n := by
        have := hI.last
        rcases Nat.lt_or_ge (j + 1) C.P.n with h | h
        · exact h
        · have : j = C.P.n - 1 := by omega
          subst this; omega
      apply wp_skip
      refine ⟨C.P.n - (j + 1), by omega, by simp, rfl, j + 1, g, v2, k, lab, hits, by omega, hj3, by omega,
        rfl, hv12, hvk, hrun, hlab, hhits, ?_, by tget; exact hkt', by tget; exact hv2t', hM2, hfr2⟩
      rw [temps_gss, show ((j + 1 : Nat) : Int) = (j : Int) + 1 by omega]
    · rw [ite_eq_right (by simpa using hgt)]
      simp only [gt_iff_lt, hgt, ite_false] at hrun
      apply wp_break
      subst hrun
      exact hQ _ _ lab hits v2 k (j + 1) hfr2 rfl hv12 hvk (by omega) hlab hhits
        (by tget; exact hkt') (by tget; exact hv2t') hM2

abbrev tbIds : List ident := [idOf 721, sparse.id.«k», sparse.id.«j», idOf 722, sparse.id.«v3»]

theorem wp_trivBack {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P) {k0 v2 : Nat}
    (hh : ∀ i < k0, 0 ≤ s.hits i ∧ s.hits i < C.P.n) (hend : v2 + k0 ≤ C.P.n)
    (hlab : LabR C.P s.lab)
    (hkt : PTree.get sparse.id.«k» le = some (.Vint (ir k0)))
    (hv2t : PTree.get sparse.id.«v2» le = some (.Vint (ir v2)))
    (hv3t : PTree.get sparse.id.«v3» le = some (.Vint (ir v2)))
    (hQ : ∀ le' m', Frame tbIds le le' →
      LabR C.P (Sparse.RefineSg.trivBack s.hits v2 k0 v2 (s.lab, s.cst)).1 →
      PTree.get sparse.id.«v3» le' = some (.Vint (ir ((v2 + k0 : Nat) : Int))) →
      MemOk C m' { s with lab := (Sparse.RefineSg.trivBack s.hits v2 k0 v2 (s.lab, s.cst)).1, cst := (Sparse.RefineSg.trivBack s.hits v2 k0 v2 (s.lab, s.cst)).2 } →
      Q.normal E0 empty_env le' m') :
    Wp xi sge f trivBackLoop Q empty_env le m := by
  have hn : C.P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  generalize hr : Sparse.RefineSg.trivBack s.hits v2 k0 v2 (s.lab, s.cst) = R at hQ
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ (k v3 : Nat) (lab cst : Nat → Int), w = k ∧ k ≤ k0 ∧ v3 + k = v2 + k0 ∧
      Sparse.RefineSg.trivBack s.hits v2 k v3 (lab, cst) = R ∧ LabR C.P lab ∧
      PTree.get sparse.id.«k» le' = some (.Vint (ir k)) ∧
      PTree.get sparse.id.«v3» le' = some (.Vint (ir v3)) ∧
      MemOk C m' { s with lab := lab, cst := cst } ∧ Frame tbIds le le'
  refine wp_loop (I := I) (J := fun w t e' le' m' => ∃ w' < w, I w' t e' le' m') ?_ ?_
    (n := k0) ⟨rfl, rfl, k0, v2, s.lab, s.cst, rfl, Nat.le_refl _, rfl, hr, hlab, hkt, hv3t, hM,
      Frame.refl _ _⟩
  · rintro w t e' le' m' ⟨rfl, rfl, k, v3, lab, cst, hw, hk0, hv3, hrun, hlab', hkt', hv3t', hM', hfr⟩
    subst w
    have hF' := hF.frame hfr
    have hv2t' : PTree.get sparse.id.«v2» le' = some (.Vint (ir v2)) := by
      rw [hfr _ (by decide), hv2t]
    have hfrc : ∀ le2 : temp_env, (∀ z, z ∉ tbIds → PTree.get z le2 = PTree.get z le') →
        Frame tbIds le le2 := fun le2 h z hz => (h z hz).trans (hfr z hz)
    adv
    apply wp_set_eval
    simp only [Exec.evalExpr, hkt', typeof, cop, ir_sub, cast_int_self]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_if_eval
    simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss, typeof, cop]
    rw [ir_lt (a := (k : Int) - 1) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hk : 0 < k
    · simp only [show ¬ ((k : Int) - 1 < 0) by omega, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Sparse.RefineSg.trivBack] at hrun
      have hhk := hh k (by omega)
      have hj : (((s.hits k).toNat : Nat) : Int) = s.hits k := Int.toNat_of_nonneg hhk.1
      have hjn : (s.hits k).toNat < C.P.n := by omega
      have hkk : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
      adv
      apply wp_set_eval
      rw [eval_ix hM'.hits hn (by tget; exact hF'.hits) (c := k) (by omega)
        (by simp only [Exec.evalExpr]; tget; rw [hkk]) rfl]
      adv
      refine wp_storeI hM'.cst hn (by tget; exact hF'.cst) (c := (s.hits k).toNat) hjn
        (by simp only [Exec.evalExpr]; tget; simp only [RefineCells.I32]; rw [hj]) rfl (x := v2)
        (by simp only [Exec.evalExpr]; tget; exact hv2t') rfl ?_
      intro m2 hst2 harr2
      have hM2 := hM'.setCst hjn hst2 harr2
      adv
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get sparse.id.«v3» _ = some (.Vint (ir v3)) by tget; exact hv3t']
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
      refine wp_storeI hM2.lab hn (by tget; exact hF'.lab) (c := v3) (by omega)
        (by simp only [Exec.evalExpr]; tget) rfl (x := s.hits k)
        (by simp only [Exec.evalExpr]; tget) rfl ?_
      intro m3 hst3 harr3
      have hM3 := hM2.setLab (by omega) hst3 harr3
      exact ⟨k, by omega, by simp, rfl, k, v3 + 1, Sparse.RefineSg.upd lab v3 (s.hits k),
        Sparse.RefineSg.upd cst (s.hits k).toNat v2, rfl, by omega, by omega, hrun,
        hlab'.upd v3 hhk.1 hhk.2, by tget; rw [hkk], by tget; rw [show ((v3 + 1 : Nat) : Int) = (v3 : Int) + 1 by omega],
        hM3, hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))])⟩
    · simp only [show ((k : Int) - 1 < 0) by omega, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      apply wp_break
      obtain rfl : k = 0 := by omega
      simp only [Sparse.RefineSg.trivBack] at hrun
      subst hrun
      exact hQ _ _ (hfrc _ (fun z hz => by repeat rw [temps_gso (h := fun e => hz (by subst e; simp))]))
        hlab' (by tget; rw [show v2 + k0 = v3 by omega]; exact hv3t') hM'
  · rintro w t e' le' m' ⟨w', hw, hI'⟩
    apply wp_skip
    exact ⟨w', hw, by simpa using hI'⟩

end NautyVerified.Proofs.RefineSg
