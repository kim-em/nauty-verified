import NautyVerified.Program.Env
import NautyVerified.Proofs.Cheapautom.Syntax
import NautyVerified.Logic.Ints
import NautyVerified.Spec.Fmptn
import NautyVerified.Program.Dense

/-!
# The loops of `cheapautom`

`wp_skip`: `while (ptn[++i] > level) {}` from the start `c` of a nontrivial
cell ends at its end, `cellEnd ptn level (c + 1)`. `wp_loop`: the loop over
cells computes HexGraphIso's `cheapautom.go`.
-/

namespace NautyVerified.Proofs.Cheapautom

variable {ge : CompCert4Lean.Cfrontend.Clight.genv} [E : NautyVerified.Program.NautyEnv ge]
set_option linter.unusedSectionVars false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Spec
open Hex.GraphIso.Nauty (cellEnd)

variable {xi : ExternalCalls}

/-- `cheapautom` reads `ptn` (in block `bp`), `level` and `n`. -/
structure Frame (m : mem) (le : temp_env) (bp : block) (pofs : ptrofs) (ptn : Array Nat)
    (level n : Nat) : Prop where
  hptn : PTree.get id.ptn le = some (.Vptr bp pofs)
  hlev : PTree.get id.level le = some (.Vint (ir level))
  hn : PTree.get id.n le = some (.Vint (ir n))
  arr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  size : ptn.size = n
  small : ∀ x < n, ptn[x]! < 2147483648
  last : ptn[n - 1]! ≤ level
  nlt : n < 2147483648
  levlt : level < 2147483648

theorem Frame.temps {m : mem} {le le' : temp_env} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {level n : Nat} (h : Frame m le bp pofs ptn level n)
    (hle : ∀ x, x ≠ id.i → x ≠ id.k → x ≠ id.nnt → x ≠ id.t1 → x ≠ id.t2 →
      PTree.get x le' = PTree.get x le) : Frame m le' bp pofs ptn level n :=
  { h with
    hptn := by rw [hle _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.hptn
    hlev := by rw [hle _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.hlev
    hn := by rw [hle _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.hn }

/-- `ptn[e] > level` for `e` holding `c < n`. -/
theorem eval_gt {e : env} {le : temp_env} {m : mem} {bp : block} {pofs : ptrofs}
    {ptn : Array Nat} {level n : Nat} (h : Frame m le bp pofs ptn level n) (a : expr) (c : Nat)
    (hc : c < n) (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (.Ebinop .Ogt (ptnAt a) (tv id.level) tint) =
      some (Val.of_bool (decide (level < ptn[c]!))) := by
  have hpe := eval_at (ge := ge) (e := e) h.arr h.nlt id.ptn h.hptn a c hc ha hty
  have := h.small c hc
  have := h.levlt
  rw [Exec.evalExpr, hpe, show Exec.evalExpr ge e le m (tv id.level) = _ from h.hlev]
  simp only [ints, typeof, cop]
  rw [ir_lt (a := (level : Int)) (b := (ptn[c]! : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  congr 2
  apply decide_eq_decide.2; omega

theorem wp_skipCell {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bp : block}
    {pofs : ptrofs} {ptn : Array Nat} {level n c : Nat} (h : Frame m le bp pofs ptn level n)
    (hc : c < n) (hgt : level < ptn[c]!) (hi : PTree.get id.i le = some (.Vint (ir c)))
    (hQ : ∀ le', PTree.get id.i le' = some (.Vint (ir (cellEnd ptn level (c + 1) : Nat))) →
      (∀ x, x ≠ id.i → x ≠ id.t1 → PTree.get x le' = PTree.get x le) → Q.normal E0 e le' m) :
    Wp xi ge f skip Q e le m := by
  have hc1 : c + 1 < n := by
    rcases Nat.lt_or_ge (c + 1) n with h1 | h1
    · exact h1
    · have hcn : c = n - 1 := by omega
      rw [hcn] at hgt; have := h.last; omega
  obtain ⟨ce, hce⟩ : ∃ ce, ce = cellEnd ptn level (c + 1) := ⟨_, rfl⟩
  have hsp := cellEnd_spec h.size hc1 h.last
  rw [← hce] at hsp
  have hnlt := h.nlt
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e = e' ∧
    m = m' ∧ ∃ j, c ≤ j ∧ j < ce ∧ v = ce - j ∧ PTree.get id.i le' = some (.Vint (ir j)) ∧
      ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e = e' ∧
    m = m' ∧ ∃ j, c ≤ j ∧ j < ce ∧ v = ce - j ∧ PTree.get id.i le' = some (.Vint (ir ((j + 1 : Nat) : Int))) ∧
      ∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := J) ?_ ?_
    (n := ce - c) ⟨rfl, rfl, rfl, c, Nat.le_refl _, by omega, rfl, hi, fun _ _ => rfl⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hij, ho⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hij, typeof, cop, ir_add]
    refine ⟨by simp, rfl, rfl, j, hj1, hj2, rfl, by rw [temps_gss] <;> first | rfl | (push_cast; rfl) | push_cast, fun x hx => ?_⟩
    rw [temps_gso _ _ hx, ho x hx]
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hij, ho⟩
    have hf := h.temps fun x h1 _ _ _ _ => ho x h1
    have hj1n : j + 1 < n := by have := hsp.2.1; omega
    wp_step; wp_step
    apply wp_if_eval
    rw [eval_gt hf (tv id.i) (j + 1) hj1n hij rfl]
    simp only [typeof, cop]
    by_cases hend : j + 1 = ce
    · have hle := hsp.2.2.1
      rw [ite_eq_right (by simp; rw [show j + 1 = ce from hend]; omega)]
      apply wp_break
      simp only [E0_append]
      apply hQ le' (by rw [hij, ← hce, ← hend])
      intro x h1 _
      exact ho x h1
    · have hgt' := hsp.2.2.2 (j + 1) (by omega) (by omega)
      rw [ite_eq_left (by simpa using hgt')]
      apply wp_skip
      exact ⟨ce - (j + 1), by omega, by simp, rfl, rfl, j + 1, by omega, by omega, rfl, hij, ho⟩

theorem cast_bool (b : Bool) (m : mem) {a a' : Cfrontend.Ctypes.attr} :
    Cfrontend.Cop.sem_cast (Val.of_bool b) (.Tint .I32 .Signed a) (.Tint .IBool .Signed a') m =
      some (Val.of_bool b) := by
  cases b <;> rfl

/-- `gap` once `i`, `k` and `n` hold `a`, `b` and `c`. -/
theorem eval_gap {e : env} {le : temp_env} {m : mem} {a b c : Nat}
    (hi : PTree.get id.i le = some (.Vint (ir a))) (hk : PTree.get id.k le = some (.Vint (ir b)))
    (hn : PTree.get id.n le = some (.Vint (ir c))) :
    Exec.evalExpr ge e le m gap = some (.Vint (ir ((a : Int) + 1 + b - c))) := by
  simp only [Exec.evalExpr, hi, hk, hn, typeof, cop, ir_add, ir_sub]

/-- The early exit `if (gap > nnt + 1 && gap > 4) return FALSE;`, with `D` the gap. -/
theorem wp_exit {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {a b c nn : Nat}
    (hi : PTree.get id.i le = some (.Vint (ir a))) (hk : PTree.get id.k le = some (.Vint (ir b)))
    (hn : PTree.get id.n le = some (.Vint (ir c)))
    (hnn : PTree.get id.nnt le = some (.Vint (ir nn)))
    (hc : c ≤ a + 1 + b) (hsmall : a + 1 + b < 2147483648) (hnn' : nn < 2147483647)
    (hret : nn + 1 < a + 1 + b - c ∧ 4 < a + 1 + b - c → ∀ le',
      Wp xi ge f (.Sreturn (some (ci 0 tint))) { normal := fun _ _ _ _ => False, ret := Q.ret }
        e le' m)
    (hnorm : ¬ (nn + 1 < a + 1 + b - c ∧ 4 < a + 1 + b - c) → ∀ le',
      (∀ x, x ≠ id.t1 → PTree.get x le' = PTree.get x le) → Q.normal E0 e le' m) :
    Wp xi ge f exit Q e le m := by
  have hg := eval_gap (ge := ge) (e := e) (m := m) hi hk hn
  obtain ⟨D, hD⟩ : ∃ D, D = a + 1 + b - c := ⟨_, rfl⟩
  rw [show ((a : Int) + 1 + b - c) = ((D : Nat) : Int) by omega] at hg
  rw [← hD] at hret hnorm
  have hDs : D < 2147483648 := by omega
  have hgt : ∀ x : Int, 0 ≤ x → x < 2147483648 → Cfrontend.Cop.sem_binary_operation ge.genv_cenv
      .Ogt (.Vint (ir (D : Int))) tint (.Vint (ir x)) tint m =
        some (Val.of_bool (decide (x < D))) := by
    intro x hx0 hx
    simp only [cop]
    rw [ir_lt (a := x) (b := (D : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hnn1 : Exec.evalExpr ge e le m (.Ebinop .Oadd (tv id.nnt) (ci 1 tint) tint) =
      some (.Vint (ir ((nn : Int) + 1))) := by
    simp only [Exec.evalExpr, hnn, typeof, cop, ir_add]
  have hg4 : Exec.evalExpr ge e le m (.Ebinop .Ogt gap (ci 4 tint) tint) =
      some (Val.of_bool (decide ((4 : Int) < D))) := by
    rw [Exec.evalExpr, hg]
    exact hgt 4 (by decide) (by decide)
  have hg1 : Exec.evalExpr ge e le m
      (.Ebinop .Ogt gap (.Ebinop .Oadd (tv id.nnt) (ci 1 tint) tint) tint) =
      some (Val.of_bool (decide (((nn : Int) + 1) < D))) := by
    rw [Exec.evalExpr, hg, hnn1]
    exact hgt _ (by omega) (by omega)
  wp_step; wp_step; wp_step
  apply wp_if_eval
  rw [hg1]
  simp only [typeof, cop]
  by_cases h1 : nn + 1 < D
  · rw [show decide (((nn : Int) + 1) < (D : Int)) = true by simp; omega]
    rw [ite_eq_left rfl]
    wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, hg4]
    simp only [typeof, cop, cast_bool, E0_append]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    by_cases h2 : 4 < D
    · rw [show decide ((4 : Int) < (D : Int)) = true by simp; omega]
      rw [ite_eq_left rfl]
      wp_step; wp_step
      refine wp_conseq ?_ ?_ ?_ ?_ (hret ⟨h1, h2⟩ _)
      all_goals first
        | (intro _ _ _ _ h; exact h.elim)
        | (intro t v m h; simpa [seqPost, Post.after] using h)
    · rw [show decide ((4 : Int) < (D : Int)) = false by simp; omega]
      rw [ite_eq_right (by decide)]
      apply wp_skip
      first
        | exact hnorm (by omega) _ fun x hx => temps_gso _ _ hx
        | simpa [Post.after] using hnorm (by omega) _ fun x hx => temps_gso _ _ hx
  · rw [show decide (((nn : Int) + 1) < (D : Int)) = false by simp; omega]
    rw [ite_eq_right (by decide)]
    apply wp_set_eval
    simp only [Exec.evalExpr, E0_append]
    apply wp_if_eval
    simp only [Exec.evalExpr, temps_gss, typeof, cop]
    rw [ite_eq_right (by decide)]
    apply wp_skip
    first
      | exact hnorm (by omega) _ fun x hx => temps_gso _ _ hx
      | simpa [Post.after] using hnorm (by omega) _ fun x hx => temps_gso _ _ hx

theorem go_succ_lt (ptn : Array Nat) (level F c k nnt : Nat) (hc : c < ptn.size) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level (F + 1) c k nnt =
      if ptn[c]! > level then
        Hex.GraphIso.Nauty.cheapautom.go ptn level F (cellEnd ptn level (c + 1) + 1) (k - 1) (nnt + 1)
      else Hex.GraphIso.Nauty.cheapautom.go ptn level F (c + 1) (k - 1) nnt := by
  rw [Hex.GraphIso.Nauty.cheapautom.go, ite_eq_left hc]

theorem go_ge (ptn : Array Nat) (level F c k nnt : Nat) (hc : ¬ c < ptn.size) :
    Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt = (k, nnt) := by
  cases F <;> simp [Hex.GraphIso.Nauty.cheapautom.go, hc]

theorem go_bound (ptn : Array Nat) (level : Nat) :
    ∀ F c k nnt, (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).1 ≤ k ∧
      (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).2 ≤ nnt + F
  | 0, _, _, _ => by simp [Hex.GraphIso.Nauty.cheapautom.go]
  | F + 1, c, k, nnt => by
    rw [Hex.GraphIso.Nauty.cheapautom.go]
    split
    · dsimp only
      split
      · have := go_bound ptn level F (cellEnd ptn level (c + 1) + 1) (k - 1) (nnt + 1); omega
      · have := go_bound ptn level F (c + 1) (k - 1) nnt; omega
    · simp

/-- From position `c` with count `k` and `nnt` nontrivial cells, the final count is at least
`k + c - size`, and exceeds the final number of nontrivial cells by at least that minus `nnt`. -/
theorem go_gap (ptn : Array Nat) (level : Nat) (hlast : ptn[ptn.size - 1]! ≤ level) :
    ∀ F c k nnt, c ≤ ptn.size → ptn.size ≤ k + c →
      k + c - ptn.size ≤ (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).1 ∧
      k + c - ptn.size + (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).2 ≤
        (Hex.GraphIso.Nauty.cheapautom.go ptn level F c k nnt).1 + nnt
  | 0, _, _, _, _, _ => by simp only [Hex.GraphIso.Nauty.cheapautom.go]; omega
  | F + 1, c, k, nnt, hc, hk => by
    rw [Hex.GraphIso.Nauty.cheapautom.go]
    split
    · rename_i hcs
      dsimp only
      split
      · rename_i hgt
        have hc1 : c + 1 < ptn.size := by
          rcases Nat.lt_or_ge (c + 1) ptn.size with h1 | h1
          · exact h1
          · have hcn : c = ptn.size - 1 := by omega
            rw [hcn] at hgt; omega
        have hsp := cellEnd_spec (n := ptn.size) rfl hc1 hlast
        have := go_gap ptn level hlast F (cellEnd ptn level (c + 1) + 1) (k - 1) (nnt + 1)
          (by omega) (by omega)
        omega
      · have := go_gap ptn level hlast F (c + 1) (k - 1) nnt (by omega) (by omega); omega
    · dsimp only; omega

theorem wp_cells {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem} {bp : block}
    {pofs : ptrofs} {ptn : Array Nat} {level n : Nat} (h : Frame m le bp pofs ptn level n)
    (hk : PTree.get id.k le = some (.Vint (ir n))) (hnnt : PTree.get id.nnt le = some (.Vint (ir 0)))
    (hi : PTree.get id.i le = some (.Vint (ir 0))) (hn30 : n < 1073741824)
    (hRet : Hex.GraphIso.Nauty.cheapautom ptn level n = false → ∀ le',
      Wp xi ge f (.Sreturn (some (ci 0 tint))) { normal := fun _ _ _ _ => False, ret := Q.ret }
        e le' m)
    (hQ : ∀ le', PTree.get id.k le' =
        some (.Vint (ir (((Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0).1 : Nat) : Int))) →
      PTree.get id.nnt le' =
        some (.Vint (ir (((Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0).2 : Nat) : Int))) →
      (∀ x, x ≠ id.i → x ≠ id.k → x ≠ id.nnt → x ≠ id.t1 → PTree.get x le' = PTree.get x le) →
      Q.normal E0 e le' m) :
    Wp xi ge f loop Q e le m := by
  let R := Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0
  have hnlt := h.nlt
  have hsz := h.size
  let Oth := fun le' : temp_env =>
    ∀ x, x ≠ id.i → x ≠ id.k → x ≠ id.nnt → x ≠ id.t1 → PTree.get x le' = PTree.get x le
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e = e' ∧
    m = m' ∧ ∃ c kH nn F, c < n ∧ v = n - c ∧ n - c ≤ F ∧
      Hex.GraphIso.Nauty.cheapautom.go ptn level F c kH nn = R ∧ n ≤ kH + c ∧ kH ≤ n ∧ nn ≤ c ∧
      PTree.get id.i le' = some (.Vint (ir c)) ∧ PTree.get id.k le' = some (.Vint (ir kH)) ∧
      PTree.get id.nnt le' = some (.Vint (ir nn)) ∧ Oth le'
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧ e = e' ∧
    m = m' ∧ ∃ c c2 kH nn F, c < c2 ∧ c2 ≤ n ∧ v = n - c ∧ n - c2 ≤ F ∧
      Hex.GraphIso.Nauty.cheapautom.go ptn level F c2 kH nn = R ∧ n ≤ kH + c2 ∧ kH ≤ n ∧
      nn ≤ c2 ∧
      PTree.get id.i le' = some (.Vint (ir c2)) ∧ PTree.get id.k le' = some (.Vint (ir kH)) ∧
      PTree.get id.nnt le' = some (.Vint (ir nn)) ∧ Oth le'
  wp_step; wp_step
  apply wp_if_eval
  rw [Exec.evalExpr, show Exec.evalExpr ge e le m (tv id.n) = _ from h.hn]
  simp only [Exec.evalExpr, typeof, cop]
  rw [ir_lt (a := 0) (b := (n : Int)) ⟨by decide, by decide⟩ ⟨by omega, by omega⟩]
  by_cases hn0 : 0 < n
  rotate_left
  · rw [ite_eq_right (by simpa using hn0)]
    apply wp_skip
    have hn0' : n = 0 := by omega
    subst hn0'
    have hR : Hex.GraphIso.Nauty.cheapautom.go ptn level 0 0 0 0 = (0, 0) := by
      simp [Hex.GraphIso.Nauty.cheapautom.go]
    rw [hR] at hQ
    exact hQ le hk hnnt fun _ _ _ _ _ => rfl
  rw [ite_eq_left (by simpa using hn0)]
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0)
    ⟨rfl, rfl, rfl, 0, n, 0, n, hn0, rfl, by omega, rfl, by omega, Nat.le_refl _,
      Nat.le_refl _, hi, hk, hnnt, fun _ _ _ _ _ => rfl⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, c, kH, nn, F, hc, rfl, hF, hgo, hk1, hk2, hnn, hi, hkv,
      hnv, ho⟩
    have hf := h.temps fun x h1 h2 h3 h4 _ => ho x h1 h2 h3 h4
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [go_succ_lt _ _ _ _ _ _ (by omega)] at hgo
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hkv, typeof, cop, ir_sub]
    let le2 := PTree.set id.k (.Vint (ir ((kH : Int) - 1))) le'
    have hf2 : Frame m le2 bp pofs ptn level n := hf.temps fun x _ h2 _ _ _ => temps_gso _ _ h2
    have hi2 : PTree.get id.i le2 = some (.Vint (ir c)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide)]; exact hi
    have hk2' : PTree.get id.k le2 = some (.Vint (ir ((kH - 1 : Nat) : Int))) := by
      simp only [le2]; rw [temps_gss]; congr 3; omega
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [eval_gt hf2 (tv id.i) c hc hi2 rfl]
    simp only [typeof, cop]
    by_cases hgt : level < ptn[c]!
    · rw [ite_eq_left (by simpa using hgt)]
      rw [ite_eq_left (by simpa using hgt)] at hgo
      have hnn2 : PTree.get id.nnt le2 = some (.Vint (ir nn)) := by
        simp only [le2]; rw [temps_gso _ _ (by decide)]; exact hnv
      wp_step; wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get id.nnt (PTree.set id.k (.Vint (ir ((kH : Int) - 1))) le') =
        some (.Vint (ir nn)) from hnn2]
      simp only [typeof, cop, ir_add]
      let le3 := PTree.set id.nnt (.Vint (ir ((nn : Int) + 1))) le2
      have hf3 : Frame m le3 bp pofs ptn level n := hf2.temps fun x _ _ h3 _ _ => temps_gso _ _ h3
      wp_step
      refine wp_skipCell hf3 hc hgt (by rw [temps_gso _ _ (by decide)]; exact hi2) ?_
      intro le4 hi4 ho4
      have hc1 : c + 1 < n := by
        rcases Nat.lt_or_ge (c + 1) n with h1 | h1
        · exact h1
        · have hcn : c = n - 1 := by omega
          rw [hcn] at hgt; have := h.last; omega
      have hsp := cellEnd_spec h.size hc1 h.last
      have hk4 : PTree.get id.k le4 = some (.Vint (ir ((kH - 1 : Nat) : Int))) := by
        rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hk2'
      have hnn4 : PTree.get id.nnt le4 = some (.Vint (ir ((nn + 1 : Nat) : Int))) := by
        rw [ho4 _ (by decide) (by decide), temps_gss]; push_cast; rfl
      have hn4 : PTree.get id.n le4 = some (.Vint (ir n)) := by
        rw [ho4 _ (by decide) (by decide)]; exact hf3.hn
      refine wp_exit hi4 hk4 hn4 hnn4 (by omega) (by omega) (by omega) ?_ ?_
      · intro hcond le5
        have hlast' : ptn[ptn.size - 1]! ≤ level := by rw [hsz]; exact h.last
        have hg := go_gap ptn level hlast' F (cellEnd ptn level (c + 1) + 1) (kH - 1) (nn + 1)
          (by omega) (by omega)
        rw [hgo] at hg
        obtain ⟨K, NN, hR⟩ : ∃ K NN, Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0 = (K, NN) :=
          ⟨_, _, rfl⟩
        rw [show R = (K, NN) from hR] at hg
        have hfalse : Hex.GraphIso.Nauty.cheapautom ptn level n = false := by
          simp only [Hex.GraphIso.Nauty.cheapautom, hR]
          simp only at hg
          simp only [decide_eq_false_iff_not]; omega
        refine wp_conseq ?_ ?_ ?_ ?_ (hRet hfalse le5)
        all_goals first
          | (intro _ _ _ _ h; exact h.elim)
          | (intro t v m h; simpa [seqPost, Post.after] using h)
      intro _ le5 ho5
      have hi5 : PTree.get id.i le5 = some (.Vint (ir (cellEnd ptn level (c + 1) : Nat))) := by
        rw [ho5 _ (by decide)]; exact hi4
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hi5, typeof, cop, ir_add]
      refine ⟨by simp, rfl, rfl, c, cellEnd ptn level (c + 1) + 1, kH - 1, nn + 1, F, by omega,
        by omega, rfl, by omega, hgo, by omega, by omega, by omega, by rw [temps_gss] <;> first | rfl | (push_cast; rfl) | push_cast,
        ?_, ?_, ?_⟩
      · rw [temps_gso _ _ (by decide), ho5 _ (by decide)]; exact hk4
      · rw [temps_gso _ _ (by decide), ho5 _ (by decide)]; exact hnn4
      · intro x h1 h2 h3 h4
        rw [temps_gso _ _ h1, ho5 x h4, ho4 x h1 h4, temps_gso _ _ h3, temps_gso _ _ h2,
          ho x h1 h2 h3 h4]
    · rw [ite_eq_right (by simpa using hgt)]
      rw [ite_eq_right (by simpa using hgt)] at hgo
      apply wp_skip
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr]
      rw [show PTree.get id.i (PTree.set id.k (.Vint (ir ((kH : Int) - 1))) le') =
        some (.Vint (ir c)) from hi2]
      simp only [typeof, cop, ir_add]
      refine ⟨by simp, rfl, rfl, c, c + 1, kH - 1, nn, F, by omega, by omega, rfl, by omega, hgo,
        by omega, by omega, by omega, by rw [temps_gss] <;> first | rfl | (push_cast; rfl) | push_cast, ?_, ?_, ?_⟩
      · rw [temps_gso _ _ (by decide)]; exact hk2'
      · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hnv
      · intro x h1 h2 h3 h4
        rw [temps_gso _ _ h1, temps_gso _ _ h2, ho x h1 h2 h3 h4]
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, c, c2, kH, nn, F, hcc, hc2, rfl, hF, hgo, hk1, hk2, hnn, hi,
      hkv, hnv, ho⟩
    have hf := h.temps fun x h1 h2 h3 h4 _ => ho x h1 h2 h3 h4
    wp_step; wp_step
    apply wp_if_eval
    rw [Exec.evalExpr, show Exec.evalExpr ge e le' m (tv id.i) = _ from hi,
      show Exec.evalExpr ge e le' m (tv id.n) = _ from hf.hn]
    simp only [typeof, cop]
    rw [ir_lt (a := (c2 : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hc : c2 < n
    · rw [ite_eq_left (by simpa using hc)]
      apply wp_skip
      exact ⟨n - c2, by omega, by simp, rfl, rfl, c2, kH, nn, F, hc, rfl, hF, hgo, hk1, hk2, hnn,
        hi, hkv, hnv, ho⟩
    · rw [ite_eq_right (by simpa using hc)]
      apply wp_break
      have hcn' : c2 = n := by omega
      subst hcn'
      rw [go_ge _ _ _ _ _ _ (by omega)] at hgo
      have hR : Hex.GraphIso.Nauty.cheapautom.go ptn level c2 0 c2 0 = (kH, nn) := hgo.symm
      rw [hR] at hQ
      simpa using hQ le' hkv hnv ho

end NautyVerified.Proofs.Cheapautom
