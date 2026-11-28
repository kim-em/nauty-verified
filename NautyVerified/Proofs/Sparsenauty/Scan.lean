import NautyVerified.Proofs.Sparsenauty.Init
import NautyVerified.Proofs.Sparse.Isautom.Loops
import NautyVerified.Proofs.Sparsenauty.Syntax

/-!
# `sparsenauty`'s loop search

`wp_scanLoop`: the search for a loop,
`for (i = 0; i < n; ++i) { eilim = e + (v[i] + d[i]);
  for (ei = e + v[i]; ei < eilim; ++ei) if (*ei == i) break;
  if (ei < eilim) break; }`,
finds none on a `Hex.SparseGraph` (its rows are loopless) and ends with
`i = n`. The pointers into `e` are `ptrTo base 4 j` for the entry `j`
(`add_l_ptrTo`); comparing two of them compares the entries
(`cmp_ePtr`), the address one past the array's end being weakly valid, and
the start of an empty array valid because the harness allocates one entry.
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse (SparseGraphAt vVals dVals eVals sge)
open Hex.GraphIso.Nauty.Sparse (Graph)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- `p + k` for an `unsigned long` `k`, `p` pointing at the start of an `int` array. -/
theorem add_l_ptrTo (ofs : ptrofs) (k : Nat) (hk : k < 2 ^ 63)
    (hfit : intOfZ (Ptrofs.unsigned ofs) + 4 * k < 2 ^ 64) :
    Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof sge.genv_cenv tint))
      (Ptrofs.of_int64 (lr k))) = ptrTo (intOfZ (Ptrofs.unsigned ofs)) 4 k := by
  have h := Sparse.addr_elem_l ofs (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) .Mint32 rfl rfl hk hfit
  apply bvp_inj.1
  rw [bvp_eq_ofInt, h, bvp_repr]
  rfl

/-- No row of a `Hex.SparseGraph` holds its own vertex. -/
theorem neighbor_ne {n : Nat} (H : Hex.SparseGraph n) {i j : Nat} (hi : i < n)
    (h1 : (Graph.ofGraph H).offsets[i]! ≤ j) (h2 : j < (Graph.ofGraph H).offsets[i + 1]!) :
    (Graph.ofGraph H).neighbor j ≠ i := by
  have hl := Sparse.offsets_last H (i := i + 1) hi
  have hj : j < H.neighbors.size := by omega
  intro heq
  apply H.loopless ⟨i, hi⟩
  have hn : (Graph.ofGraph H).neighbor j = H.neighbors[j].val := by
    simp [Graph.neighbor, Graph.ofGraph, hj]
  have hv : H.neighbors[j] = ⟨i, hi⟩ := Fin.ext (by rw [← hn, heq])
  have hoff : (Graph.ofGraph H).offsets = H.offsets := rfl
  rw [hoff] at h1 h2
  have hmem : H.neighbors[j] ∈ Hex.SparseGraph.row H.offsets H.neighbors i := by
    unfold Hex.SparseGraph.row
    rw [Array.mem_iff_getElem]
    refine ⟨j - H.offsets[i]!, ?_, ?_⟩
    · simp only [Array.size_extract]; omega
    · rw [Array.getElem_extract]; congr 1; omega
  rw [hv] at hmem
  exact hmem

/-- The addresses `ptrTo base 4 k`, `k ≤ N`, into an `int` array of `N`
entries that is readable at its start are weakly valid. -/
theorem weak_ePtr {m : mem} {be : block} {eo : ptrofs} {vals : Nat → val} {N : Nat}
    (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) vals N)
    (hrd : Mem.valid_access m .Mint32 be (Ptrofs.unsigned eo) .Readable) {k : Nat} (hk : k ≤ N) :
    (Mem.valid_pointer m be (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k)) ||
      Mem.valid_pointer m be (ZArith.BinInt.Z.sub
        (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k)) (.Zpos .xH))) = true := by
  have hf := harr.fits
  have hb := harr.base_nonneg
  have h4 : csize .Mint32 = 4 := rfl
  rw [h4] at hf
  have hu : intOfZ (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k)) =
      intOfZ (Ptrofs.unsigned eo) + 4 * k := unsigned_ptrTo (by omega) (by omega)
  have hz : Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k) =
      zOfInt (intOfZ (Ptrofs.unsigned eo) + 4 * k) := by rw [← hu, zOfInt_intOfZ]
  rw [hz]
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    rw [show k = 0 by omega]
    have hp : Mem.valid_pointer m be (zOfInt (intOfZ (Ptrofs.unsigned eo) + 4 * ((0 : Nat) : Int))) =
        true := by
      rw [show intOfZ (Ptrofs.unsigned eo) + 4 * ((0 : Nat) : Int) = intOfZ (Ptrofs.unsigned eo) by
        omega, zOfInt_intOfZ]
      apply (Mem.valid_pointer_nonempty_perm m be _).2
      refine Mem.perm_implies _ _ _ _ _ _ (hrd.1 _ ⟨Int.le_refl _, ?_⟩) (.perm_any_N _)
      change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _)
      rw [intOfZ_add]
      have : intOfZ (Common.Memdata.size_chunk .Mint32) = 4 := rfl
      omega
    rw [hp, Bool.true_or]
  · exact harr.weak_valid hN (by omega) (by rw [h4]; omega)

/-- `p < q` for two pointers into the same `int` array. -/
theorem cmp_ePtr {m : mem} {be : block} {eo : ptrofs} {vals : Nat → val} {N : Nat}
    (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) vals N)
    (hrd : Mem.valid_access m .Mint32 be (Ptrofs.unsigned eo) .Readable) {k K : Nat} (hk : k ≤ N)
    (hK : K ≤ N) :
    Val.cmplu_bool (Mem.valid_pointer m) .Clt (.Vptr be (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k))
      (.Vptr be (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 K)) = some (decide (k < K)) := by
  have hf := harr.fits
  have hb := harr.base_nonneg
  have h4 : csize .Mint32 = 4 := rfl
  rw [h4] at hf
  rw [cmplu_same _ _ _ _ _ (weak_ePtr harr hrd hk) (weak_ePtr harr hrd hK), cmpu_lt]
  congr 1
  have e1 : intOfZ (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k)) =
      intOfZ (Ptrofs.unsigned eo) + 4 * k := unsigned_ptrTo (by omega) (by omega)
  have e2 : intOfZ (Ptrofs.unsigned (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 K)) =
      intOfZ (Ptrofs.unsigned eo) + 4 * K := unsigned_ptrTo (by omega) (by omega)
  rw [intOfZ_Ptrofs_unsigned] at e1 e2
  apply decide_eq_decide.2
  omega

/-- The pointer to entry `k` of the neighbour array. -/
abbrev ePtr (be : block) (eo : ptrofs) (k : Nat) : val := .Vptr be (ptrTo (intOfZ (Ptrofs.unsigned eo)) 4 k)

/-- The row scan `for (ei = ...; ei < eilim; ++ei) if (*ei == i) break;` on row
`i` runs to the row's end. -/
theorem wp_innerLoop {Q : Post} {le : temp_env} {m : mem} {n : Nat} (H : Hex.SparseGraph n)
    {be : block} {eo : ptrofs} {i : Nat} (hi : i < n) (hn : n < 2147483648)
    (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals H) H.neighbors.size)
    (hrd : Mem.valid_access m .Mint32 be (Ptrofs.unsigned eo) .Readable)
    (hei : PTree.get sparse.id.ei le = some (ePtr be eo (Graph.ofGraph H).offsets[i]!))
    (hlim : PTree.get sparse.id.eilim le = some (ePtr be eo (Graph.ofGraph H).offsets[i + 1]!))
    (hii : PTree.get sparse.id.i le = some (.Vint (ir i)))
    (hQ : ∀ le', PTree.get sparse.id.ei le' = some (ePtr be eo (Graph.ofGraph H).offsets[i + 1]!) →
      (∀ x, x ≠ sparse.id.ei → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m) :
    Wp xi sge sparse.fn.sparsenauty innerLoop Q empty_env le m := by
  have hlo := Sparse.offsets_le H (Nat.le_succ i) hi
  have hhi := Sparse.offsets_last H (i := i + 1) hi
  let A := (Graph.ofGraph H).offsets[i]!
  let Z := (Graph.ofGraph H).offsets[i + 1]!
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, A ≤ j ∧ j ≤ Z ∧ v = Z - j ∧
      PTree.get sparse.id.ei le' = some (ePtr be eo j) ∧
      ∀ x, x ≠ sparse.id.ei → PTree.get x le' = PTree.get x le
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, A ≤ j ∧ j < Z ∧ v = Z - j ∧
      PTree.get sparse.id.ei le' = some (ePtr be eo j) ∧
      ∀ x, x ≠ sparse.id.ei → PTree.get x le' = PTree.get x le
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := Z - A)
    ⟨rfl, rfl, rfl, A, Nat.le_refl _, hlo, rfl, hei, fun _ _ => rfl⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hej, ho⟩
    have hlim' : PTree.get sparse.id.eilim le' = some (ePtr be eo Z) := by
      rw [ho _ (by decide)]; exact hlim
    have hi' : PTree.get sparse.id.i le' = some (.Vint (ir i)) := by
      rw [ho _ (by decide)]; exact hii
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hej, hlim', Refine.pi, typeof, cop]
    rw [cmp_ePtr harr hrd (by omega) (by omega)]
    simp only [Option.map, cop]
    by_cases hjz : j < Z
    · rw [ite_eq_left (by simpa using hjz)]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      wp_step; wp_step
      apply wp_if_eval
      have hjN : j < H.neighbors.size := by omega
      have hld : Exec.evalExpr sge empty_env le' m' (.Ederef (Refine.pi sparse.id.ei) tint) =
          some (eVals H j) := by
        simp only [Exec.evalExpr, hej, Refine.pi, typeof, Exec.derefLoc,
          Cfrontend.Ctypes.access_mode]
        apply load_array harr hjN
        have hf := harr.fits
        have hb := harr.base_nonneg
        have h4 : csize .Mint32 = 4 := rfl
        rw [h4] at hf
        apply intOfZ_injective
        rw [unsigned_ptrTo (by omega) (by omega), elemOfs, intOfZ_zOfInt, h4]
      rw [Exec.evalExpr, hld, show Exec.evalExpr sge empty_env le' m' (Refine.tv sparse.id.i) = _ from hi',
        Sparse.Isautom.eVals_eq]
      have hnb := Sparse.neighbor_lt H hjN
      simp only [typeof, cop]
      rw [ir_eq (a := ((Graph.ofGraph H).neighbor j : Int)) (b := (i : Int)) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
      rw [decide_eq_false (by have := neighbor_ne H hi hj1 hjz; omega)]
      simp only [cop, Val.of_bool, Bool.false_eq_true, ite_false]
      apply wp_skip
      exact ⟨rfl, rfl, rfl, j, hj1, hjz, rfl, hej, ho⟩
    · rw [ite_eq_right (by simpa using hjz)]
      apply wp_break
      simp only [E0_append]
      exact hQ le' (by rw [hej, show j = Z by omega]) ho
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj1, hj2, rfl, hej, ho⟩
    wp_step; wp_step
    apply wp_set_eval
    have hadd := add_ptrTo_ptrTo (intOfZ (Ptrofs.unsigned eo)) (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)
      j 1 (by decide)
    have h4 : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := rfl
    rw [h4] at hadd
    have hev : Exec.evalExpr sge empty_env le' m'
        (.Ebinop .Oadd (Refine.pi sparse.id.ei) (ci 1 tint) (tptr tint)) = some (ePtr be eo (j + 1)) := by
      simp only [Exec.evalExpr, hej, Refine.pi, typeof, cop]
      rw [show Lib.Integers.Int.repr (zOfInt 1) = ir ((1 : Nat) : Int) from rfl, hadd]
    rw [hev]
    refine ⟨Z - (j + 1), by omega, ?_⟩
    refine ⟨by simp, rfl, rfl, j + 1, by omega, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]
    · intro x hx; rw [temps_gso _ _ hx, ho x hx]

/-- `e + x` for an `unsigned long` `x` holding an offset into the row array. -/
theorem eval_ePlus {le : temp_env} {m : mem} {x : expr} {be : block} {eo : ptrofs} {k N : Nat}
    {vals : Nat → val} (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) vals N) (hk : k ≤ N)
    (he : PTree.get sparse.id.e le = some (.Vptr be eo))
    (hx : Exec.evalExpr sge empty_env le m x = some (.Vlong (lr k))) (hty : typeof x = tulong) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (Refine.pi sparse.id.e) x (tptr tint)) =
      some (ePtr be eo k) := by
  have hf := harr.fits
  have hb := harr.base_nonneg
  have h4 : csize .Mint32 = 4 := rfl
  rw [h4] at hf
  simp only [Exec.evalExpr, he, hx, Refine.pi]
  rw [hty]
  simp only [typeof, cop]
  rw [add_l_ptrTo eo k (by omega) (by omega)]

/-- `sparsenauty`'s loop search, on a loopless `sparsegraph`, runs to `i = n`. -/
theorem wp_scanLoop {Q : Post} {le : temp_env} {m : mem} {n : Nat} (H : Hex.SparseGraph n)
    {bv : block} {vo : ptrofs} {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs}
    (hn : n < 2147483648)
    (hva : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals H) n)
    (hda : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals H) n)
    (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals H) H.neighbors.size)
    (hrd : Mem.valid_access m .Mint32 be (Ptrofs.unsigned eo) .Readable)
    (hnn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    (hi0 : PTree.get sparse.id.i le = some (.Vint (ir 0)))
    (hv : PTree.get sparse.id.v le = some (.Vptr bv vo))
    (hd : PTree.get sparse.id.d le = some (.Vptr bd dofs))
    (he : PTree.get sparse.id.e le = some (.Vptr be eo))
    (hQ : ∀ le', PTree.get sparse.id.i le' = some (.Vint (ir n)) →
      (∀ x, x ≠ sparse.id.i → x ≠ sparse.id.ei → x ≠ sparse.id.eilim →
        PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m) :
    Wp xi sge sparse.fn.sparsenauty scanLoop Q empty_env le m := by
  have hN := harr.size_lt
  let Fr := fun (le' : temp_env) => ∀ x, x ≠ sparse.id.i → x ≠ sparse.id.ei → x ≠ sparse.id.eilim →
    PTree.get x le' = PTree.get x le
  let I := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ c, c ≤ n ∧ w = n - c ∧
      PTree.get sparse.id.i le' = some (.Vint (ir c)) ∧ Fr le'
  let J := fun (w : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ c, c < n ∧ w = n - c ∧
      PTree.get sparse.id.i le' = some (.Vint (ir c)) ∧ Fr le'
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := n - 0)
    ⟨rfl, rfl, rfl, 0, Nat.zero_le _, rfl, hi0, fun _ _ _ _ => rfl⟩
  · rintro w t e' le' m' ⟨rfl, rfl, rfl, c, hc, rfl, hic, ho⟩
    have hn' : PTree.get sparse.id.n le' = some (.Vint (ir n)) := by
      rw [ho _ (by decide) (by decide) (by decide)]; exact hnn
    have hv' : PTree.get sparse.id.v le' = some (.Vptr bv vo) := by
      rw [ho _ (by decide) (by decide) (by decide)]; exact hv
    have hd' : PTree.get sparse.id.d le' = some (.Vptr bd dofs) := by
      rw [ho _ (by decide) (by decide) (by decide)]; exact hd
    have he' : PTree.get sparse.id.e le' = some (.Vptr be eo) := by
      rw [ho _ (by decide) (by decide) (by decide)]; exact he
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hic, hn', Refine.tv, typeof, cop]
    rw [ir_lt (a := (c : Int)) (b := n) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hcn : c < n
    · rw [ite_eq_left (by simpa using hcn)]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      have hlo : (Graph.ofGraph H).offsets[c]! ≤ (Graph.ofGraph H).offsets[c + 1]! :=
        Sparse.offsets_le H (Nat.le_succ c) hcn
      have hhi := Sparse.offsets_last H (i := c + 1) hcn
      have hdeg : (Graph.ofGraph H).degree c =
          (Graph.ofGraph H).offsets[c + 1]! - (Graph.ofGraph H).offsets[c]! := rfl
      have hdl := Sparse.degree_lt H hcn
      have hvi : Exec.evalExpr sge empty_env le' m'
          (.Ederef (.Ebinop .Oadd (Set.pv sparse.id.v) (Refine.tv sparse.id.i) (tptr tulong)) tulong) =
          some (.Vlong (lr (Graph.ofGraph H).offsets[c]!)) :=
        Sparse.eval_tidx (ge := sge) hva hn hv' rfl rfl (Refine.tv sparse.id.i) c hcn hic rfl
      have hdi : Exec.evalExpr sge empty_env le' m'
          (.Ederef (.Ebinop .Oadd (Refine.pi sparse.id.d) (Refine.tv sparse.id.i) (tptr tint)) tint) =
          some (.Vint (ir ((Graph.ofGraph H).degree c))) :=
        Sparse.eval_tidx (ge := sge) hda hn hd' rfl rfl (Refine.tv sparse.id.i) c hcn hic rfl
      have hsum : Exec.evalExpr sge empty_env le' m'
          (.Ebinop .Oadd
            (.Ederef (.Ebinop .Oadd (Set.pv sparse.id.v) (Refine.tv sparse.id.i) (tptr tulong)) tulong)
            (.Ederef (.Ebinop .Oadd (Refine.pi sparse.id.d) (Refine.tv sparse.id.i) (tptr tint)) tint)
            tulong) = some (.Vlong (lr (Graph.ofGraph H).offsets[c + 1]!)) := by
        rw [Exec.evalExpr, hvi, hdi]
        simp only [typeof, cop]
        rw [Sparse.Isautom.cast_l_i _ (by omega), Sparse.lr_add]
        congr 4
        omega
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [eval_ePlus harr hhi he' hsum rfl]
      let le1 := PTree.set sparse.id.eilim (ePtr be eo (Graph.ofGraph H).offsets[c + 1]!) le'
      have h1 : ∀ x, x ≠ sparse.id.eilim → PTree.get x le1 = PTree.get x le' := fun x hx =>
        temps_gso _ _ hx
      wp_step; wp_step; wp_step; wp_step
      apply wp_set_eval
      have hvi1 : Exec.evalExpr sge empty_env le1 m'
          (.Ederef (.Ebinop .Oadd (Set.pv sparse.id.v) (Refine.tv sparse.id.i) (tptr tulong)) tulong) =
          some (.Vlong (lr (Graph.ofGraph H).offsets[c]!)) :=
        Sparse.eval_tidx (ge := sge) hva hn (by rw [h1 _ (by decide)]; exact hv') rfl rfl
          (Refine.tv sparse.id.i) c hcn (by rw [Exec.evalExpr, h1 _ (by decide)]; exact hic) rfl
      rw [eval_ePlus harr (by omega) (by rw [h1 _ (by decide)]; exact he') hvi1 rfl]
      refine wp_innerLoop H hcn hn harr hrd (temps_gss _ _ _)
        (by rw [temps_gso _ _ (by decide), temps_gss])
        (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hic) ?_
      intro le2 hei2 ho2
      have hlim2 : PTree.get sparse.id.eilim le2 = some (ePtr be eo (Graph.ofGraph H).offsets[c + 1]!) := by
        rw [ho2 _ (by decide), temps_gso _ _ (by decide), temps_gss]
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hei2, hlim2, Refine.pi, typeof, cop]
      rw [cmp_ePtr harr hrd hhi hhi]
      simp only [Option.map, cop, Nat.lt_irrefl, decide_false]
      apply wp_skip
      refine ⟨by simp, rfl, rfl, c, hcn, rfl, ?_, ?_⟩
      · rw [ho2 _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hic
      · intro x h1 h2 h3
        rw [ho2 _ h2, temps_gso _ _ h2, temps_gso _ _ h3, ho x h1 h2 h3]
    · rw [ite_eq_right (by simpa using hcn)]
      apply wp_break
      simp only [E0_append]
      exact hQ le' (by rw [hic, show c = n by omega]) ho
  · rintro w t e' le' m' ⟨rfl, rfl, rfl, c, hc, rfl, hic, ho⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hic, Refine.tv, typeof, cop, ir_add]
    refine ⟨n - (c + 1), by omega, by simp, rfl, rfl, c + 1, by omega, rfl, ?_, ?_⟩
    · rw [temps_gss]; push_cast; rfl
    · intro x h1 h2 h3; rw [temps_gso _ _ h1, ho x h1 h2 h3]

end NautyVerified.Proofs.Sparsenauty
