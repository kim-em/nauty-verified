import NautyVerified.Proofs.Sparse.Bestcell.Scan

/-!
# `bestcell_sg`'s counts

`wp_jloop`: `for (j = 0; j < di; ++j) body` with `size_t j`, as
`wp_forLoop`. `wp_zero`: `HITS[i] = COUNT[i] = 0` for the `nnt` cells.
`wp_hits`: the first pass over a row, as `hitL` folds over it (the hits,
and the cells hit listed in `stack`). `wp_list`: the second pass over the
listed cells, as `listStep` folds over them. `wp_joins`: the loop over the
cells leaves `COUNT[i]` holding `countAt i` (`list_joins`: the two passes
end where `joins` does, and the hits are all zero between cells,
`joins_zero`). `HITS` changes only in its first `n` entries, each to a
natural below `2^31` (`Kept`).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat cast_l_i)
open NautyVerified.Proofs.Sparse.Testcanlab (jloop)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

theorem wp_jloop {Q : Logic.Post} {e : env} {le : temp_env} {m : mem} (body : statement) (D : Nat)
    (hD : D < 2147483648) (Inv Mid : Nat → temp_env → mem → Prop)
    (hinv : ∀ k le m, Inv k le m → k ≤ D ∧ PTree.get id.j le = some (.Vlong (lr k)) ∧
      PTree.get id.di le = some (.Vint (ir D)))
    (hinit : Inv 0 (PTree.set id.j (.Vlong (lr 0)) le) m)
    (hbody : ∀ k le m, k < D → Inv k le m → Wp xi sge F body
      { normal := fun t _ le' m' => t = E0 ∧ Mid k le' m' } e le m)
    (hmid : ∀ k le m, Mid k le m → PTree.get id.j le = some (.Vlong (lr k)) ∧
      Inv (k + 1) (PTree.set id.j (.Vlong (lr (k + 1))) le) m)
    (hexit : ∀ le m, Inv D le m → Q.normal E0 e le m) :
    Wp xi sge F (jloop body) Q e le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, typeof, cop, cast_int_long_ir (a := 0) ⟨by decide, by decide⟩, seqPost,
    Post.after, E0_append]
  refine wp_loop (I := fun v t e' le' m' => t = E0 ∧ e = e' ∧ Inv (D - v) le' m' ∧ v ≤ D)
    (J := fun v t e' le' m' => t = E0 ∧ e = e' ∧ ∃ k, k < D ∧ v = D - k ∧ Mid k le' m') ?_ ?_
    (n := D) ⟨rfl, rfl, by simpa using hinit, Nat.le_refl _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, hI, hv⟩
    obtain ⟨hk, hj, hdi⟩ := hinv _ _ _ hI
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [Exec.evalExpr, show Exec.evalExpr sge e le' m' (tl id.j) = _ from hj,
      show Exec.evalExpr sge e le' m' (tv id.di) = _ from hdi]
    simp only [typeof, cop, cast_l_i D hD, Alloc.ltu_lr (a := D - v) (b := D) (by omega) (by omega)]
    by_cases hlt : D - v < D
    · rw [ite_eq_left (by simpa using hlt)]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      refine wp_conseq ?_ ?_ ?_ ?_ (wp_env (hbody _ _ _ hlt hI))
      · rintro t e'' le'' m'' ⟨rfl, rfl, hm⟩
        exact ⟨by simp, rfl, D - v, hlt, by omega, hm⟩
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ _ h; exact h.elim
      · intro _ _ _ h; exact h.elim
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_break
      simp only [E0_append]
      apply hexit
      rw [show D = D - v by omega]
      exact hI
  · rintro v t e' le' m' ⟨rfl, rfl, k, hk, rfl, hM⟩
    obtain ⟨hj, hI⟩ := hmid _ _ _ hM
    wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, show Exec.evalExpr sge e le' m' (tl id.j) = _ from hj]
    simp only [Exec.evalExpr, typeof, cop, Alloc.add_lr_one]
    refine ⟨D - (k + 1), by omega, by simp, trivial, ?_, by omega⟩
    rw [show D - (D - (k + 1)) = k + 1 by omega]
    simpa using hI

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
  {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
  {w : Fin 4 → block} {o1b : ptrofs}

/-- `m'` is `m` changed in `HITS` only inside its first `K` entries. -/
abbrev HOut (m m' : mem) (b : block) (K : Nat) : Prop := Outside m m' b 0 (0 + csize .Mint32 * K)

/-- `for (i = 0; i < nnt; ++i) HITS[i] = COUNT[i] = 0;` -/
theorem wp_zero {Q : Logic.Post} {W3 W4 : Nat → val} {K : Nat}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hw4 : ArrayAt m .Mint32 (w 3) 0 W4 n)
    (hK : PTree.get id.nnt le = some (.Vint (ir K))) (hKn : K ≤ n)
    (hQ : ∀ le' m' W3' W4', ArrayAt m' .Mint32 (w 2) 0 W3' n → ArrayAt m' .Mint32 (w 3) 0 W4' n →
      (∀ k < K, W3' k = .Vint (ir 0) ∧ W4' k = .Vint (ir 0)) →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) → HOut m m' (w 2) K → Keep m m' (w 2) →
      Keep m m' (w 3) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, x ≠ id.i → x ≠ id.tz → PTree.get x le' = PTree.get x le) →
      Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop zero) Q empty_env le m := by
  have hnlt := h.nlt
  let A := fun (k : Nat) (le' : temp_env) (m' : mem) => ∃ W3' W4',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ ArrayAt m' .Mint32 (w 3) 0 W4' n ∧
    (∀ j < k, W3' j = .Vint (ir 0) ∧ W4' j = .Vint (ir 0)) ∧
    Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧ HOut m m' (w 2) K ∧ Keep m m' (w 2) ∧ Keep m m' (w 3) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, x ≠ id.i → x ≠ id.tz → PTree.get x le' = PTree.get x le
  refine wp_forLoop id.i id.nnt _ K (by omega)
    (fun k le' m' => k ≤ K ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A k le' m')
    (fun k le' m' => PTree.get id.i le' = some (.Vint (ir k)) ∧ k < K ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A (k + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, hn', -⟩
    exact ⟨hk, hi, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hK, W3, W4, hw3, hw4,
      fun _ h => absurd h (Nat.not_lt_zero _), Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _,
      Keep.refl _ _,
      fun _ h => h, fun x hx _ => temps_gso _ _ hx⟩
  · rintro k le' m' hk ⟨-, hi, hn', W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hg, ho⟩
    have hf := (h.unch (hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps (le' := le') fun x hx => ho x
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    have hi1 : PTree.get id.i (PTree.set id.tz (.Vint (ir 0)) le') = some (.Vint (ir k)) := by
      rw [temps_gso _ _ (by decide)]; exact hi
    refine wp_idx_store (pe := .Evar id.work4 (tptr tint)) (ofs := Ptrofs.zero) hw4' (by omega)
      (eval_gvar (k := 3) find_work4 (hf.wptr 3)) rfl rfl rfl (tv id.i) k (by omega)
      (by simp only [Exec.evalExpr]; exact hi1) rfl (tv id.tz) tint rfl (.Vint (ir 0)) (.Vint (ir 0))
      (by simp only [Exec.evalExpr, temps_gss]) rfl rfl ?_
    intro m1 hw4a hu1 hk1 hg1
    have hf1 := hf.unch (m' := m1) (hu1.mono fun _ hz => ⟨3, hz⟩)
    refine wp_idx_store_at (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero)
      (hw3'.unch hu1 (hf.wdist 2 3 (by decide))) (by omega)
      (eval_gvar (k := 2) find_work3 (hf1.wptr 2)) rfl rfl rfl (tv id.i) k (by omega)
      (zero_lo k) (zero_hi hk) (by simp only [Exec.evalExpr]; exact hi1) rfl (tv id.tz) tint rfl (.Vint (ir 0)) (.Vint (ir 0))
      (by simp only [Exec.evalExpr, temps_gss]) rfl rfl ?_
    intro m2 hw3a hout2 hu2 hk2' hg2
    refine ⟨by simp, hi1, hk, by rw [temps_gso _ _ (by decide)]; exact hn', _, _, hw3a,
      hw4a.unch hu2 (hf.wdist 3 2 (by decide)), fun j hj => ?_,
      (hu.trans (hu1.mono fun _ hz => .inr hz)).trans (hu2.mono fun _ hz => .inl hz),
      (hout.trans (Outside.of_unch hu1 (hf.wdist 2 3 (by decide)) _ _)).trans hout2,
      (hk2.trans (Keep.unch hu1 (hf.wdist 2 3 (by decide)))).trans hk2',
      (hk3.trans hk1).trans (Keep.unch hu2 (hf.wdist 3 2 (by decide))),
      fun z hz => hg2 _ (hg1 _ (hg _ hz)), fun x a b => by rw [temps_gso _ _ b, ho x a b]⟩
    by_cases hjk : j = k
    · subst hjk; exact ⟨upd_same _ _ _, upd_same _ _ _⟩
    · rw [upd_ne _ _ hjk, upd_ne _ _ hjk]; exact hz j (by omega)
  · rintro k le' m' ⟨hi, hk, hn', W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hg, ho⟩
    exact ⟨hi, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', W4', hw3',
      hw4', hz, hu, hout, hk2, hk3, hg, fun x a b => by rw [temps_gso _ _ a, ho x a b]⟩
  · rintro le' m' ⟨-, -, -, W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hg, ho⟩
    exact hQ le' m' W3' W4' hw3' hw4' hz hu hout hk2 hk3 hg ho

/-- `NNTCELL[e[vi+j]]`. -/
theorem eval_nnt (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    {W2 : Nat → val} (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) {VI p : Nat}
    (hvi : PTree.get id.vi le = some (.Vlong (lr VI))) (hj : PTree.get id.j le = some (.Vlong (lr p)))
    (hp : VI + p < G.neighbors.size) :
    Exec.evalExpr sge empty_env le m nntAt = some (W2 ((Graph.ofGraph G).neighbor (VI + p))) := by
  have hnd := Isautom.nde_lt h.earr
  have hnlt := h.nlt
  refine eval_idx (pe := .Evar id.work2 (tptr tint)) (ofs := Ptrofs.zero) hw2 (by omega)
    (eval_gvar (k := 1) find_work2 (h.wptr 1)) rfl rfl rfl _ _ (neighbor_lt G hp) ?_ rfl
  refine eval_idx_l (pe := .Etempvar id.e (tptr tint)) h.earr (by omega)
    (by simp only [Exec.evalExpr]; exact h.he) rfl rfl rfl _ (VI + p) hp ?_ rfl
  simp only [Exec.evalExpr, hvi, hj, typeof, cop, lr_add]

/-- The temporaries the row loops set. -/
def RowLocal (x : ident) : Prop :=
  x = id.j ∨ x = id.k ∨ x = id.th ∨ x = id.hitcells ∨ x = id.h

instance (x : ident) : Decidable (RowLocal x) := by unfold RowLocal; infer_instance

theorem args_not_row : ∀ x, Args x → ¬ RowLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

/-- An `int` holding a natural below `2^31`. -/
def Nat31 (v : val) : Prop := ∃ t : Nat, t < 2147483648 ∧ v = .Vint (ir (t : Int))

/-- Each entry of `W'` below `N` is `W`'s or a natural below `2^31`. -/
def Kept (W W' : Nat → val) (N : Nat) : Prop := ∀ k < N, W' k = W k ∨ Nat31 (W' k)

theorem Kept.refl (W : Nat → val) (N : Nat) : Kept W W N := fun _ _ => .inl rfl

theorem Kept.trans {W W' W'' : Nat → val} {N : Nat} (h1 : Kept W W' N) (h2 : Kept W' W'' N) :
    Kept W W'' N := fun k hk => by
  rcases h2 k hk with e | e
  · rw [e]; exact h1 k hk
  · exact .inr e

theorem Kept.upd {W W' : Nat → val} {N : Nat} (h : Kept W W' N) (j t : Nat) (ht : t < 2147483648) :
    Kept W (upd W' j (.Vint (ir (t : Int)))) N := fun k hk => by
  by_cases hkj : k = j
  · subst hkj; exact .inr ⟨t, ht, upd_same _ _ _⟩
  · rw [upd_ne _ _ hkj]; exact h k hk

theorem outside_mono {m m' : mem} {b : block} {lo hi lo' hi' : Int} (h : Outside m m' b lo hi)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : Outside m m' b lo' hi' :=
  ⟨fun c o ho => h.load c o (by omega), h.access⟩

theorem get_concat (l : List Nat) (x t : Nat) :
    (l ++ [x])[t]! = if t < l.length then l[t]! else if t = l.length then x else 0 := by
  by_cases h1 : t < l.length
  · rw [ite_eq_left h1, getElem!_pos (l ++ [x]) t (by simp; omega), getElem!_pos l t h1,
      List.getElem_append_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : t = l.length
    · subst h2; rw [ite_eq_left rfl, getElem!_pos (l ++ [x]) _ (by simp)]; simp
    · rw [ite_eq_right h2, getElem!_neg (l ++ [x]) t (by simp; omega)]; rfl

theorem list_fold (sizes : Array Nat) : ∀ (L : List Nat) (A : Array Nat) (c : Nat),
    (L.foldl (listStep sizes) (A, c)).1.size = A.size ∧
    (∀ k : Nat, (L.foldl (listStep sizes) (A, c)).1[k]! ≤ A[k]!) ∧
    (L.foldl (listStep sizes) (A, c)).2 ≤ c + L.length
  | [], A, c => ⟨rfl, fun _ => Nat.le_refl _, by simp⟩
  | x :: L, A, c => by
    rw [List.foldl_cons, List.length_cons]
    have e : listStep sizes (A, c) x = (A.set! x 0, if A[x]! < sizes[x]! then c + 1 else c) := rfl
    rw [e]
    have hc' : (if A[x]! < sizes[x]! then c + 1 else c) ≤ c + 1 := by split <;> omega
    generalize (if A[x]! < sizes[x]! then c + 1 else c) = c' at hc' ⊢
    obtain ⟨h1, h2, h3⟩ := list_fold sizes L (A.set! x 0) c'
    refine ⟨by rw [h1, size_set], fun k => ?_, by omega⟩
    have := h2 k; rw [get_set] at this; split at this <;> omega

theorem rowCells_lt {c : Cells} (hgood : Good n lab c) {VI p : Nat} (hp : VI + p ≤ G.neighbors.size) :
    ∀ k ∈ rowCells (Graph.ofGraph G) c.nntcell (List.range' VI p), k < c.starts.size := by
  intro k hk
  simp only [rowCells, List.mem_filter, List.mem_map, List.mem_range'_1, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨j, hj, rfl⟩, hkn⟩ := hk
  rcases hgood.idx _ (neighbor_lt G (show j < G.neighbors.size by omega)) with h1 | h1
  · exact absurd h1 hkn
  · exact h1

/-- Storing `p[a]` where `p` points `off` elements into an array of `N`, recording that
the block changed only inside the array. -/
theorem wp_store_off_at {f : function} {Q : Logic.Post} {e : env} {le : temp_env} {m : mem}
    {pe : expr} {bo : block} {ofs : ptrofs} {vals : Nat → val} {N off : Nat} {base : Int}
    (harr : ArrayAt m .Mint32 bo base vals N) (hN : N < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr bo ofs)) (hpty : typeof pe = tptr tint)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = base + csize .Mint32 * (off : Int))
    (a : expr) (c : Nat) (hc : off + c < N)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v wv : val)
    (hrhs : Exec.evalExpr sge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty tint m = some wv)
    (hw : Val.load_result .Mint32 wv = wv)
    (hQ : ∀ m', ArrayAt m' .Mint32 bo base (upd vals (off + c) wv) N →
      Outside m m' bo base (base + csize .Mint32 * N) →
      Unch m m' (· = bo) → Alloc.Keep m m' bo → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc wv hw
  have hf := harr.fits
  have hb := harr.base_nonneg
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 base (off + c) := by
    rw [← elemOfs_slice]
    apply addr_elem ofs _ .Mint32 rfl hofs (by omega)
    simp only [show csize .Mint32 = 4 from rfl] at hf ⊢
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' harr' (Outside.store harr hc hst (Int.le_refl _) (Int.le_refl _)) (Unch.store hst rfl)
    (Alloc.Keep.store hst (by
      simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]
      omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)

/-- The first pass over a row from all-zero hits: `k = NNTCELL[e[vi+j]]; if (k != n)
{ if (HITS[k] == 0) stack[hitcells++] = k; ++HITS[k]; }`, as `hitL` folds over it. -/
theorem wp_hits {Q : Logic.Post} {c : Cells} {W2 W3 : Nat → val} {H : Array Nat} {VI D : Nat}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hvi : PTree.get id.vi le = some (.Vlong (lr VI))) (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hVD : VI + D ≤ G.neighbors.size) (hDn : D ≤ n)
    (hH : H.size = c.starts.size) (hHz : ∀ k : Nat, H[k]! = 0)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir 0)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
    (hQ : ∀ le' m' W3', ArrayAt m' .Mint32 (w 2) 0 W3' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir
        (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).1[k]! : Int))) →
      (∀ t < ((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length,
        W3' (n / 2 + t) = .Vint (ir
          (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2[t]! : Int))) →
      PTree.get id.hitcells le' = some (.Vint (ir
        (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length : Int))) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ RowLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F (jloop hitBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let S := fun p => (List.range' VI p).foldl (hitL g c.nntcell) (H, [])
  have hSs : ∀ p, S (p + 1) = hitL g c.nntcell (S p) (VI + p) := fun p => by
    simp only [S, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hS1 : ∀ p, (S p).1 = (List.range' VI p).foldl (hitStep g c.nntcell) H := fun p =>
    hitL_fst g c.nntcell _ (H, [])
  have hSb : ∀ p, ∀ k : Nat, (S p).1[k]! ≤ p := fun p k => by
    have h1 := (hit_fold g c.nntcell (List.range' VI p) H).2.1 k
    have h2 := hHz k
    rw [List.length_range'] at h1
    rw [hS1]; omega
  have hSz : ∀ p, (S p).1.size = K := fun p => by
    show _ = c.starts.size
    rw [hS1, ← hH]; exact (hit_fold g c.nntcell (List.range' VI p) H).1
  have hSL : ∀ p, VI + p ≤ G.neighbors.size → (∀ x ∈ (S p).2, x < K) ∧ (S p).2.length ≤ K :=
    fun p hp => by
      obtain ⟨a, -, b⟩ := list_bound g c.nntcell hHz (List.range' VI p)
        (fun k hk => by rw [hH]; exact rowCells_lt hgood hp k hk)
      rw [hH] at a b
      exact ⟨a, b⟩
  let A := fun (p : Nat) (le' : temp_env) (m' : mem) => ∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
    (∀ k < K, W3' k = .Vint (ir ((S p).1[k]! : Int))) ∧
    (∀ t < (S p).2.length, W3' (n / 2 + t) = .Vint (ir ((S p).2[t]! : Int))) ∧
    PTree.get id.hitcells le' = some (.Vint (ir ((S p).2.length : Int))) ∧
    Kept W3 W3' n ∧ Unch m m' (· = w 2) ∧ HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ RowLocal x → PTree.get x le' = PTree.get x le
  refine wp_jloop _ D (by omega)
    (fun p le' m' => p ≤ D ∧ PTree.get id.j le' = some (.Vlong (lr p)) ∧
      PTree.get id.di le' = some (.Vint (ir D)) ∧ A p le' m')
    (fun p le' m' => PTree.get id.j le' = some (.Vlong (lr p)) ∧ p < D ∧
      PTree.get id.di le' = some (.Vint (ir D)) ∧ A (p + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro p le' m' ⟨hp, hj, hd, -⟩
    exact ⟨hp, hj, hd⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hdi, W3, hw3, hW3,
      fun t ht => absurd ht (by simp [S]), by rw [temps_gso _ _ (by decide)]; exact hhc, Kept.refl _ _,
      Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, fun _ h => h,
      fun x hx => temps_gso _ _ fun e => hx (.inl e)⟩
  · rintro p le' m' hp ⟨-, hj, hd, W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩
    have hf := (h.unch (hu.mono fun _ hz => ⟨2, hz⟩)).temps (le' := le') fun x hx =>
      ho x (args_not_row x hx)
    have hvi' : PTree.get id.vi le' = some (.Vlong (lr VI)) := by rw [ho _ (by decide)]; exact hvi
    have hw2' := hw2.unch hu (hf.wdist 1 2 (by decide))
    have hpn : VI + p < G.neighbors.size := by omega
    have hnb := neighbor_lt G hpn
    obtain ⟨x, hx⟩ : ∃ x, x = c.nntcell[g.neighbor (VI + p)]! := ⟨_, rfl⟩
    have hxi := hgood.idx _ hnb
    rw [← hx] at hxi
    obtain ⟨-, hL2⟩ := hSL (p + 1) (by omega)
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_nnt hf hw2' hvi' hj hpn, hW2 _ hnb, ← hx]
    let le1 := PTree.set id.k (.Vint (ir (x : Int))) le'
    have hk1 : PTree.get id.k le1 = some (.Vint (ir (x : Int))) := temps_gss _ _ _
    have hf1 := hf.temps (le' := le1) fun z hz => temps_gso _ _ (by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hhc1 : PTree.get id.hitcells le1 = some (.Vint (ir ((S p).2.length : Int))) := by
      rw [temps_gso _ _ (by decide)]; exact hhc'
    show Wp xi sge F _ _ empty_env le1 m'
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hk1, hf1.hn, typeof, cop]
    rw [ir_eq (a := (x : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hS1' := hSs p
    by_cases hxn : x = n
    · rw [ite_eq_right (by simp [hxn])]
      apply wp_skip
      have : S (p + 1) = S p := by
        rw [hS1']; unfold hitL; rw [← hx, ite_eq_right (by simp [hxn])]
      refine ⟨by simp, by rw [temps_gso _ _ (by decide)]; exact hj, hp,
        by rw [temps_gso _ _ (by decide)]; exact hd, W3', hw3', by rw [this]; exact hW3',
        by rw [this]; exact hSt', by rw [this]; exact hhc1, hkp, hu, hout, hk, hg, fun z hz => by
          rw [temps_gso _ _ (fun e => hz (.inr (.inl e))), ho z hz]⟩
    · rw [ite_eq_left (by simp; omega)]
      have hxK : x < K := by omega
      have hb := hSb p x
      have hS' : S (p + 1) = ((S p).1.set! x ((S p).1[x]! + 1),
          if (S p).1[x]! = 0 then (S p).2 ++ [x] else (S p).2) := by
        rw [hS1']; unfold hitL; rw [← hx, ite_eq_left (by simp [hxn])]
      -- the tail `++HITS[k];`, from any stack
      have tail : ∀ le2 m2 W3'', ArrayAt m2 .Mint32 (w 2) 0 W3'' n → (∀ k < K, W3'' k = W3' k) →
          (∀ t < (S (p + 1)).2.length, W3'' (n / 2 + t) = .Vint (ir ((S (p + 1)).2[t]! : Int))) →
          PTree.get id.hitcells le2 = some (.Vint (ir ((S (p + 1)).2.length : Int))) →
          Kept W3 W3'' n → Unch m m2 (· = w 2) → HOut m m2 (w 2) n → Keep m m2 (w 2) →
          (∀ z, Mem.valid_block m z → Mem.valid_block m2 z) →
          (∀ z, ¬ RowLocal z → PTree.get z le2 = PTree.get z le) →
          PTree.get id.k le2 = some (.Vint (ir (x : Int))) →
          PTree.get id.j le2 = some (.Vlong (lr p)) → PTree.get id.di le2 = some (.Vint (ir D)) →
          Wp xi sge F (sk (.Sassign (gat id.work3 (tv id.k))
            (.Ebinop .Oadd (gat id.work3 (tv id.k)) (ci 1 tint) tint)))
            { normal := fun t _ le' m' => t = E0 ∧ PTree.get id.j le' = some (.Vlong (lr p)) ∧ p < D ∧
                PTree.get id.di le' = some (.Vint (ir D)) ∧ A (p + 1) le' m' } empty_env le2 m2 := by
        intro le2 m2 W3'' hw3a hW3a hSta hhc2 hkp2 hu2 hout2 hk2 hg2 ho2 hk2' hj2 hd2
        have hf2 := (h.unch (hu2.mono fun _ hz => ⟨2, hz⟩)).temps (le' := le2) fun x hx =>
          ho2 x (args_not_row x hx)
        have hv := eval_idx (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
          (le := le2) hw3a (by omega) (eval_gvar (k := 2) find_work3 (hf2.wptr 2)) rfl rfl rfl (tv id.k) x
          (by omega) hk2' rfl
        rw [hW3a x hxK, hW3' x hxK] at hv
        wp_step; wp_step
        refine wp_idx_store_at (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero) hw3a (by omega)
          (eval_gvar (k := 2) find_work3 (hf2.wptr 2)) rfl rfl rfl (tv id.k) x (by omega)
          (zero_lo x) (zero_hi (show x < n by omega)) hk2' rfl _ tint rfl
          (.Vint (ir (((S p).1[x]! + 1 : Nat) : Int))) (.Vint (ir (((S p).1[x]! + 1 : Nat) : Int)))
          (by rw [Exec.evalExpr, hv]; simp only [Exec.evalExpr, typeof, cop, ir_add]; push_cast; rfl)
          rfl rfl ?_
        intro m3 hw3b hout3 hu3 hk3 hg3
        refine ⟨by simp, hj2, hp, hd2, _, hw3b, fun k hk' => ?_, fun t ht => ?_, hhc2,
          hkp2.upd x _ (by omega), hu2.trans hu3, hout2.trans hout3, hk2.trans hk3,
          fun z hz => hg3 _ (hg2 _ hz), ho2⟩
        · rw [hS', get_set]
          by_cases hkx : k = x
          · subst hkx; rw [upd_same, ite_eq_left ⟨rfl, by rw [hSz]; exact hxK⟩]
          · rw [upd_ne _ _ hkx, ite_eq_right (fun e => hkx e.1.symm), hW3a k hk']; exact hW3' k hk'
        · have : t < K := by omega
          rw [upd_ne _ _ (by omega)]; exact hSta t ht
      have hv := eval_idx (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le1) hw3' (by omega) (eval_gvar (k := 2) find_work3 (hf1.wptr 2)) rfl rfl rfl (tv id.k) x
        (by omega) hk1 rfl
      rw [hW3' x hxK] at hv
      wp_step; wp_step; wp_step
      apply wp_if_eval
      rw [Exec.evalExpr, hv]
      simp only [Exec.evalExpr, typeof, cop]
      rw [ir_eq (a := ((S p).1[x]! : Int)) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
      by_cases h0 : (S p).1[x]! = 0
      · rw [ite_eq_left (by simp [h0])]
        have hS2 : (S (p + 1)).2 = (S p).2 ++ [x] := by rw [hS', ite_eq_left h0]
        have hlen : (S p).2.length < K := by
          have := hL2; rw [hS2, List.length_append] at this; simp at this; omega
        -- `th = hitcells; hitcells = th + 1;`
        wp_step; wp_step; wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, hhc1]
        apply wp_set_eval
        simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
        let le3 := PTree.set id.hitcells (.Vint (ir (((S p).2.length + 1 : Nat) : Int)))
          (PTree.set id.th (.Vint (ir ((S p).2.length : Int))) le1)
        show Wp xi sge F _ _ empty_env le3 m'
        have ho3 : ∀ z, ¬ RowLocal z → PTree.get z le3 = PTree.get z le := fun z hz => by
          simp only [le3]
          rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
            temps_gso _ _ (fun e => hz (by rw [e]; decide)), ho z hz]
        have hf3 := hf.temps (le' := le3) fun z hz => by
          rw [ho3 z (args_not_row z hz), ho z (args_not_row z hz)]
        -- `stack[th] = k;`
        refine wp_store_off_at (pe := .Etempvar id.stack (tptr tint)) (off := n / 2) hw3' (by omega)
          (by simp only [Exec.evalExpr]; exact hf3.hst) rfl hf3.o1b (tv id.th) (S p).2.length (by omega)
          (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gss]) rfl (tv id.k) tint rfl
          (.Vint (ir (x : Int))) (.Vint (ir (x : Int)))
          (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
          rfl rfl ?_
        intro m1 hw3a hout1 hu1 hk1' hg1
        refine tail le3 m1 _ hw3a (fun k hk' => upd_ne _ _ (by omega)) (fun t ht => ?_)
          (by rw [hS2, List.length_append]; simp only [le3, List.length_singleton]; rw [temps_gss])
          (hkp.upd _ x (by omega)) (hu.trans hu1) (hout.trans hout1) (hk.trans hk1')
          (fun z hz => hg1 _ (hg _ hz)) ho3
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide),
            temps_gso _ _ (by decide)]; exact hj)
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide),
            temps_gso _ _ (by decide)]; exact hd)
        rw [hS2, get_concat]
        rw [hS2, List.length_append, List.length_singleton] at ht
        by_cases htl : t < (S p).2.length
        · rw [ite_eq_left htl, upd_ne _ _ (by omega)]; exact hSt' t htl
        · rw [ite_eq_right htl, ite_eq_left (by omega), show t = (S p).2.length by omega, upd_same]
      · rw [ite_eq_right (by simpa using h0)]
        apply wp_skip
        have hS2 : (S (p + 1)).2 = (S p).2 := by rw [hS', ite_eq_right h0]
        exact tail le1 m' W3' hw3' (fun _ _ => rfl) (by rw [hS2]; exact hSt') (by rw [hS2]; exact hhc1)
          hkp hu hout hk hg (fun z hz => by rw [temps_gso _ _ (fun e => hz (.inr (.inl e))), ho z hz])
          hk1 (by rw [temps_gso _ _ (by decide)]; exact hj) (by rw [temps_gso _ _ (by decide)]; exact hd)
  · rintro p le' m' ⟨hj, hp, hd, W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩
    exact ⟨hj, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hd, W3', hw3', hW3',
      hSt', by rw [temps_gso _ _ (by decide)]; exact hhc', hkp, hu, hout, hk, hg,
      fun x hx => by rw [temps_gso _ _ (fun e => hx (.inl e)), ho x hx]⟩
  · rintro le' m' ⟨-, -, -, W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩
    exact hQ le' m' W3' hw3' hW3' hSt' hhc' hkp hu hout hk hg ho

/-- The second pass, over the listed cells: `k = stack[h]; if (HITS[k] < SIZE[k]) ++COUNT[i];
HITS[k] = 0;`, as `listStep` folds over the list. -/
theorem wp_list {Q : Logic.Post} {c : Cells} {W1 W3 W4 : Nat → val} {A : Array Nat} {Ls : List Nat}
    {I : Nat}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hi : PTree.get id.i le = some (.Vint (ir (I : Int)))) (hI : I < c.starts.size)
    (hLs : ∀ x ∈ Ls, x < c.starts.size) (hLn : Ls.length ≤ c.starts.size)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir (Ls.length : Int))))
    (hA : A.size = c.starts.size) (hAb : ∀ k : Nat, A[k]! ≤ n)
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (A[k]! : Int)))
    (hSt : ∀ t < Ls.length, W3 (n / 2 + t) = .Vint (ir (Ls[t]! : Int)))
    (hw4 : ArrayAt m .Mint32 (w 3) 0 W4 n) (hW4 : W4 I = .Vint (ir 0))
    (hQ : ∀ le' m' W3' W4', ArrayAt m' .Mint32 (w 2) 0 W3' n → ArrayAt m' .Mint32 (w 3) 0 W4' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir ((Ls.foldl (listStep c.sizes) (A, 0)).1[k]! : Int))) →
      W4' I = .Vint (ir ((Ls.foldl (listStep c.sizes) (A, 0)).2 : Int)) →
      (∀ k, k ≠ I → W4' k = W4 k) → Kept W3 W3' n →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) → HOut m m' (w 2) n → Keep m m' (w 2) →
      Keep m m' (w 3) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ RowLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F (hloop listBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let K := c.starts.size
  let N := Ls.length
  let T := fun q => (Ls.take q).foldl (listStep c.sizes) (A, 0)
  have hTs : ∀ q, q < N → T (q + 1) = listStep c.sizes (T q) Ls[q]! := fun q hq => by
    simp only [T]
    rw [List.take_succ_eq_append_getElem hq, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getElem!_pos Ls q hq]
  have hTb : ∀ q, (T q).1.size = K ∧ (∀ k : Nat, (T q).1[k]! ≤ n) ∧ (T q).2 ≤ q := fun q => by
    obtain ⟨a, b, d⟩ := list_fold c.sizes (Ls.take q) A 0
    have := List.length_take_le q Ls
    exact ⟨by simp only [T]; rw [a, hA], fun k => by have := b k; have := hAb k; simp only [T]; omega,
      by simp only [T]; omega⟩
  have hTN : T N = Ls.foldl (listStep c.sizes) (A, 0) := by simp only [T, N, List.take_length]
  have hFr : ∀ {m' : mem} {le' : temp_env}, Unch m m' (fun z => z = w 2 ∨ z = w 3) →
      (∀ x, ¬ RowLocal x → PTree.get x le' = PTree.get x le) →
      Frame m' le' G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b := fun hu ho =>
    (h.unch (hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps fun x hx =>
      ho x (args_not_row x hx)
  have hn23 : ∀ z, z = w 0 ∨ z = w 1 → ¬ (z = w 2 ∨ z = w 3) := by
    rintro z (rfl | rfl) (e | e)
    · exact h.wdist 0 2 (by decide) e
    · exact h.wdist 0 3 (by decide) e
    · exact h.wdist 1 2 (by decide) e
    · exact h.wdist 1 3 (by decide) e
  let B := fun (q : Nat) (le' : temp_env) (m' : mem) => ∃ W3' W4',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ ArrayAt m' .Mint32 (w 3) 0 W4' n ∧
    (∀ k < K, W3' k = .Vint (ir ((T q).1[k]! : Int))) ∧
    (∀ t < N, W3' (n / 2 + t) = .Vint (ir (Ls[t]! : Int))) ∧
    W4' I = .Vint (ir ((T q).2 : Int)) ∧ (∀ k, k ≠ I → W4' k = W4 k) ∧ Kept W3 W3' n ∧
    Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧ HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧
    Keep m m' (w 3) ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ RowLocal x → PTree.get x le' = PTree.get x le
  refine wp_forLoop id.h id.hitcells _ N (by omega)
    (fun q le' m' => q ≤ N ∧ PTree.get id.h le' = some (.Vint (ir q)) ∧
      PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B q le' m')
    (fun q le' m' => PTree.get id.h le' = some (.Vint (ir q)) ∧ q < N ∧
      PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B (q + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro q le' m' ⟨hq, hh, hn', -⟩
    exact ⟨hq, hh, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hhc, W3, W4, hw3, hw4,
      hW3, hSt, hW4, fun _ _ => rfl, Kept.refl _ _, Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _,
      Keep.refl _ _, fun _ h => h, fun x hx => temps_gso _ _ fun e => hx (by rw [e]; decide)⟩
  · rintro q le' m' hq ⟨-, hh, hn', W3', W4', hw3', hw4', hW3', hSt', hW4', hW4o, hkp, hu, hout, hk3, hk4,
      hg, ho⟩
    have hf := hFr hu ho
    have hi' : PTree.get id.i le' = some (.Vint (ir (I : Int))) := by rw [ho _ (by decide)]; exact hi
    have hw1' := hw1.unch hu (hn23 _ (.inl rfl))
    obtain ⟨hTz, hTbd, hTc⟩ := hTb q
    have hxL : Ls[q]! ∈ Ls := by rw [getElem!_pos Ls q hq]; exact List.getElem_mem hq
    obtain ⟨x, hx⟩ : ∃ x, x = Ls[q]! := ⟨_, rfl⟩
    have hxK : x < K := by rw [hx]; exact hLs _ hxL
    have hsz := hgood.sizeLe x hxK
    -- `k = stack[h];`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_off (pe := .Etempvar id.stack (tptr tint)) (e := empty_env) (le := le') (off := n / 2)
      hw3' (by omega) (by simp only [Exec.evalExpr]; exact hf.hst) rfl hf.o1b (tv id.h) q (by omega) hh rfl,
      hSt' q hq, ← hx]
    let le1 := PTree.set id.k (.Vint (ir (x : Int))) le'
    have hk1 : PTree.get id.k le1 = some (.Vint (ir (x : Int))) := temps_gss _ _ _
    have hf1 := hf.temps (le' := le1) fun z hz => temps_gso _ _ (by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hi1 : PTree.get id.i le1 = some (.Vint (ir (I : Int))) := by
      rw [temps_gso _ _ (by decide)]; exact hi'
    show Wp xi sge F _ _ empty_env le1 m'
    have hT' := hTs q hq
    rw [← hx] at hT'
    -- the tail `HITS[k] = 0;`, from any `COUNT`
    have tail : ∀ m2 W4'', ArrayAt m2 .Mint32 (w 3) 0 W4'' n →
        W4'' I = .Vint (ir ((T (q + 1)).2 : Int)) → (∀ k, k ≠ I → W4'' k = W4 k) →
        Unch m' m2 (· = w 3) → Keep m' m2 (w 3) →
        (∀ z, Mem.valid_block m' z → Mem.valid_block m2 z) →
        Wp xi sge F (sk (.Sassign (gat id.work3 (tv id.k)) (ci 0 tint)))
          { normal := fun t _ le' m' => t = E0 ∧ PTree.get id.h le' = some (.Vint (ir q)) ∧ q < N ∧
              PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B (q + 1) le' m' } empty_env le1 m2 := by
      intro m2 W4'' hw4a hW4a hW4b hu2 hk2' hg2
      have hf3 := hf1.unch (m' := m2) (hu2.mono fun _ hz => ⟨3, hz⟩)
      wp_step; wp_step
      refine wp_idx_store_at (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero)
        (hw3'.unch hu2 (h.wdist 2 3 (by decide))) (by omega)
        (eval_gvar (k := 2) find_work3 (hf3.wptr 2)) rfl rfl rfl (tv id.k) x (by omega)
        (zero_lo x) (zero_hi (show x < n by omega)) hk1 rfl
        (ci 0 tint) tint rfl (.Vint (ir 0)) (.Vint (ir 0)) rfl rfl rfl ?_
      intro m3 hw3a hout3 hu3 hk3' hg3
      refine ⟨by simp, by rw [temps_gso _ _ (by decide)]; exact hh, hq,
        by rw [temps_gso _ _ (by decide)]; exact hn', _, W4'', hw3a,
        hw4a.unch hu3 (h.wdist 3 2 (by decide)), fun k hk' => ?_, fun t ht => ?_, hW4a, hW4b,
        hkp.upd x 0 (by omega),
        (hu.trans (hu2.mono fun _ hz => .inr hz)).trans (hu3.mono fun _ hz => .inl hz),
        (hout.trans (Outside.of_unch hu2 (h.wdist 2 3 (by decide)) _ _)).trans hout3,
        (hk3.trans (Keep.unch hu2 (h.wdist 2 3 (by decide)))).trans hk3',
        (hk4.trans hk2').trans (Keep.unch hu3 (h.wdist 3 2 (by decide))),
        fun z hz => hg3 _ (hg2 _ (hg _ hz)), fun z hz => by
          rw [temps_gso _ _ (fun e => hz (.inr (.inl e))), ho z hz]⟩
      · rw [hT']
        simp only [listStep]
        rw [get_set]
        by_cases hkx : k = x
        · subst hkx; rw [upd_same, ite_eq_left ⟨rfl, by rw [hTz]; exact hxK⟩]; rfl
        · rw [upd_ne _ _ hkx, ite_eq_right (fun e => hkx e.1.symm)]; exact hW3' k hk'
      · rw [upd_ne _ _ (by omega)]; exact hSt' t ht
    -- `if (HITS[k] < SIZE[k]) ++COUNT[i];`
    have hv := eval_idx (pe := .Evar id.work3 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
      (le := le1) hw3' (by omega) (eval_gvar (k := 2) find_work3 (hf1.wptr 2)) rfl rfl rfl (tv id.k) x
      (by omega) hk1 rfl
    rw [hW3' x hxK] at hv
    have hs := eval_off (pe := .Etempvar id.work1b (tptr tint)) (e := empty_env) (le := le1) (off := n / 2)
      hw1' (by omega) (by simp only [Exec.evalExpr]; exact hf1.h1b) rfl h.o1b (tv id.k) x (by omega) hk1 rfl
    rw [hW1 x hxK] at hs
    have hb := hTbd x
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [Exec.evalExpr, hv, hs]
    simp only [typeof, cop]
    rw [ir_lt (a := ((T q).1[x]! : Int)) (b := (c.sizes[x]! : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : (T q).1[x]! < c.sizes[x]!
    · rw [ite_eq_left (by simpa using hlt)]
      have hc : (T (q + 1)).2 = (T q).2 + 1 := by rw [hT']; simp only [listStep, ite_eq_left hlt]
      have hv4 := eval_idx (pe := .Evar id.work4 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le1) hw4' (by omega) (eval_gvar (k := 3) find_work4 (hf1.wptr 3)) rfl rfl rfl (tv id.i) I
        (by omega) hi1 rfl
      rw [hW4'] at hv4
      wp_step; wp_step
      refine wp_idx_store (pe := .Evar id.work4 (tptr tint)) (ofs := Ptrofs.zero) hw4' (by omega)
        (eval_gvar (k := 3) find_work4 (hf1.wptr 3)) rfl rfl rfl (tv id.i) I (by omega) hi1 rfl _ tint
        rfl (.Vint (ir (((T q).2 + 1 : Nat) : Int))) (.Vint (ir (((T q).2 + 1 : Nat) : Int)))
        (by rw [Exec.evalExpr, hv4]; simp only [Exec.evalExpr, typeof, cop, ir_add]; push_cast; rfl)
        rfl rfl ?_
      intro m2 hw4a hu2 hk2' hg2
      exact tail m2 _ hw4a (by rw [upd_same, hc]) (fun k hk' => by rw [upd_ne _ _ hk', hW4o k hk'])
        hu2 hk2' hg2
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_skip
      have hc : (T (q + 1)).2 = (T q).2 := by rw [hT']; simp only [listStep, ite_eq_right hlt]
      exact tail m' W4' hw4' (by rw [hc]; exact hW4') hW4o (Unch.refl _ _) (Keep.refl _ _) fun _ h => h
  · rintro q le' m' ⟨hh, hq, hn', W3', W4', hw3', hw4', hW3', hSt', hW4', hW4o, hkp, hu, hout, hk3, hk4,
      hg, ho⟩
    exact ⟨hh, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', W4', hw3',
      hw4', hW3', hSt', hW4', hW4o, hkp, hu, hout, hk3, hk4, hg, fun x hx => by
        rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]⟩
  · rintro le' m' ⟨-, -, -, W3', W4', hw3', hw4', hW3', -, hW4', hW4o, hkp, hu, hout, hk3, hk4, hg, ho⟩
    rw [hTN] at hW3' hW4'
    exact hQ le' m' W3' W4' hw3' hw4' hW3' hW4' hW4o hkp hu hout hk3 hk4 hg ho

/-- The temporaries the loop over the cells sets. -/
def JLocal (x : ident) : Prop := x = id.i ∨ x = id.vi ∨ x = id.di ∨ RowLocal x

instance (x : ident) : Decidable (JLocal x) := by unfold JLocal; infer_instance

theorem args_not_j : ∀ x, Args x → ¬ JLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

/-- `for (i = 0; i < nnt; ++i) { vi = v[lab[START[i]]]; di = d[lab[START[i]]]; … }` -/
theorem wp_joins {Q : Logic.Post} {c : Cells} {W1 W2 W3 W4 : Nat → val}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 k = .Vint (ir (c.starts[k]! : Int)) ∧
      W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hw4 : ArrayAt m .Mint32 (w 3) 0 W4 n)
    (hz : ∀ k < c.starts.size, W3 k = .Vint (ir 0) ∧ W4 k = .Vint (ir 0))
    (hK : PTree.get id.nnt le = some (.Vint (ir (c.starts.size : Int))))
    (hQ : ∀ le' m' W4', ArrayAt m' .Mint32 (w 3) 0 W4' n →
      (∀ k < c.starts.size, W4' k = .Vint (ir (countAt (Graph.ofGraph G) lab c k : Int))) →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) →
      (∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ (∀ k < c.starts.size, W3' k = .Vint (ir 0)) ∧
        Kept W3 W3' n) →
      HOut m m' (w 2) n → Keep m m' (w 2) → Keep m m' (w 3) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ JLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop cellJoins) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let P := fun q => ((List.range q).foldl (pick g lab c) (Array.replicate K 0, 0, 0)).1
  have hP : ∀ q, Zero K (P q) := fun q => zero_pick g lab c _ _ (zero_init K)
  have hn23 : ∀ z, z = w 0 ∨ z = w 1 → ¬ (z = w 2 ∨ z = w 3) := by
    rintro z (rfl | rfl) (e | e)
    · exact h.wdist 0 2 (by decide) e
    · exact h.wdist 0 3 (by decide) e
    · exact h.wdist 1 2 (by decide) e
    · exact h.wdist 1 3 (by decide) e
  have hm23 : ∀ {m' : mem}, Unch m m' (fun z => z = w 2 ∨ z = w 3) → Keep m m' (w 2) →
      Keep m m' (w 3) → Mod m m' w := fun hu hk2 hk3 =>
    ⟨hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩), fun k => by
      match k with
      | 0 => exact Keep.unch hu (hn23 _ (.inl rfl))
      | 1 => exact Keep.unch hu (hn23 _ (.inr rfl))
      | 2 => exact hk2
      | 3 => exact hk3⟩
  let A := fun (q : Nat) (le' : temp_env) (m' : mem) => ∃ W3' W4',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ ArrayAt m' .Mint32 (w 3) 0 W4' n ∧
    (∀ k < K, W3' k = .Vint (ir 0)) ∧ Kept W3 W3' n ∧
    (∀ k < q, W4' k = .Vint (ir (countAt g lab c k : Int))) ∧
    (∀ k, q ≤ k → k < K → W4' k = .Vint (ir 0)) ∧ Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧
    HOut m m' (w 2) n ∧
    Keep m m' (w 2) ∧ Keep m m' (w 3) ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ JLocal x → PTree.get x le' = PTree.get x le
  refine wp_forLoop id.i id.nnt _ K (by omega)
    (fun q le' m' => q ≤ K ∧ PTree.get id.i le' = some (.Vint (ir q)) ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A q le' m')
    (fun q le' m' => PTree.get id.i le' = some (.Vint (ir q)) ∧ q < K ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A (q + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro q le' m' ⟨hq, hi, hn', -⟩
    exact ⟨hq, hi, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hK, W3, W4, hw3, hw4,
      fun k hk => (hz k hk).1, Kept.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun k _ hk => (hz k hk).2,
      Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, Keep.refl _ _, fun _ h => h,
      fun x hx => temps_gso _ _ fun e => hx (.inl e)⟩
  · rintro q le' m' hq ⟨-, hi, hn', W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hg, ho⟩
    have hf := (h.unch (hm23 hu hk2 hk3).1).temps (le' := le') fun x hx => ho x (args_not_j x hx)
    have hw1' := hw1.unch hu (hn23 _ (.inl rfl))
    have hw2' := hw2.unch hu (hn23 _ (.inr rfl))
    have hst := hgood.startLt q hq
    obtain ⟨st, hst'⟩ : ∃ st, st = c.starts[q]! := ⟨_, rfl⟩
    rw [← hst'] at hst
    have hu' := h.lsmall st hst
    obtain ⟨u, hu''⟩ : ∃ u, u = lab[st]! := ⟨_, rfl⟩
    rw [← hu''] at hu'
    have eF : ∀ le'', PTree.get id.i le'' = some (.Vint (ir q)) →
        PTree.get id.lab le'' = some (.Vptr bl lofs) →
        Exec.evalExpr sge empty_env le'' m' firstV = some (.Vint (ir (u : Int))) := fun le'' h1 h2 => by
      have e1 := eval_idx (pe := .Evar id.work1 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le'') hw1' (by omega) (eval_gvar (k := 0) find_work1 (hf.wptr 0)) rfl rfl rfl (tv id.i) q
        (by omega) h1 rfl
      rw [(hW1 q hq).1, ← hst'] at e1
      have e2 := eval_tidx (e := empty_env) (ty := tint) hf.larr (by omega) h2 rfl rfl _ st hst e1 rfl
      rw [hu''] ; exact e2
    have hlast := offsets_last G (show u + 1 ≤ n by omega)
    have hmono := offsets_le G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
    have hDn := degree_lt G hu'
    -- `vi = v[lab[START[i]]]; di = d[lab[START[i]]];`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_tidx (e := empty_env) (ty := tulong) hf.varr (by omega) hf.hv rfl rfl _ u hu' (eF le' hi hf.hlab) rfl]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_tidx (e := empty_env) (ty := tint) hf.darr (by omega)
      (by rw [temps_gso _ _ (by decide)]; exact hf.hd) rfl rfl _ u hu'
      (eF _ (by rw [temps_gso _ _ (by decide)]; exact hi) (by rw [temps_gso _ _ (by decide)]; exact hf.hlab))
      rfl]
    -- `hitcells = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    let le2 := PTree.set id.hitcells (.Vint (ir 0))
      (PTree.set id.di (dVals G u) (PTree.set id.vi (vVals G u) le'))
    show Wp xi sge F _ _ empty_env le2 m'
    have ho2 : ∀ x, ¬ JLocal x → PTree.get x le2 = PTree.get x le := fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)), temps_gso _ _ (fun e => hx (by rw [e]; decide)),
        temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]
    have hf2 := hf.temps (le' := le2) fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hhc2 : PTree.get id.hitcells le2 = some (.Vint (ir 0)) := by simp only [le2]; rw [temps_gss]
    have hvi2 : PTree.get id.vi le2 = some (.Vlong (lr ((g.offsets[u]! : Nat) : Int))) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]; rfl
    have hdi2 : PTree.get id.di le2 = some (.Vint (ir ((g.degree u : Nat) : Int))) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gss]; rfl
    have hi2 : PTree.get id.i le2 = some (.Vint (ir q)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
      exact hi
    have hn2 : PTree.get id.nnt le2 = some (.Vint (ir K)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
      exact hn'
    have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
      show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
        (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
      omega
    have hDn' : g.degree u ≤ n := hDn
    obtain ⟨hPs, hPz⟩ := hP q
    let R := List.range' g.offsets[u]! (g.degree u)
    have hRb : ∀ k ∈ rowCells g c.nntcell R, k < (P q).size := fun k hk => by
      rw [hPs]; exact rowCells_lt hgood hVD k hk
    obtain ⟨hL1, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
    obtain ⟨hLm, -, hLn⟩ := list_bound g c.nntcell hPz R hRb
    obtain ⟨hHs, hHb, -⟩ := hit_fold g c.nntcell R (P q)
    rw [hPs] at hLm hLn
    wp_step
    refine wp_hits (H := P q) hf2 hgood hw2' hW2 hvi2 hdi2 hVD hDn hPs hPz hhc2
      hw3' (fun k hk => by rw [hz3 k hk, hPz k]; rfl) ?_
    intro le3 m3 W3a hw3a hW3a hSta hhc3 hkp3 hu3 hout3 hk3' hg3 ho3
    have hf3 := (hf2.unch (m' := m3) (hu3.mono fun _ hz => ⟨2, hz⟩)).temps (le' := le3) fun x hx =>
      ho3 x (args_not_row x hx)
    have gr : ∀ x, ¬ RowLocal x → PTree.get x le3 = PTree.get x le2 := ho3
    refine wp_list (I := q) hf3 hgood (hw1'.unch hu3 (h.wdist 0 2 (by decide))) (fun k hk => (hW1 k hk).2)
      (by rw [gr _ (by decide)]; exact hi2) hq hLm hLn hhc3 (by rw [hL1, hHs, hPs])
      (fun k => by
        rw [hL1]; have h1 := hHb k; rw [hPz k, List.length_range'] at h1
        exact Nat.le_trans h1 (by omega))
      hw3a hW3a hSta (hw4'.unch hu3 (h.wdist 3 2 (by decide))) (hz4 q (Nat.le_refl _) hq) ?_
    intro le4 m4 W3b W4b hw3b hw4b hW3b hW4b hW4o hkp4 hu4 hout4 hk43 hk44 hg4 ho4
    rw [hL3] at hW3b hW4b
    have hJ := joins_zero g c.nntcell c.sizes (h := P q) hPz u
    have eJ : joins g c.nntcell c.sizes (P q) u = R.foldl (countStep g c.nntcell c.sizes)
        (R.foldl (hitStep g c.nntcell) (P q), 0) := rfl
    have eC : countAt g lab c q = (joins g c.nntcell c.sizes (P q) u).2 := by
      rw [hu'', hst']; rfl
    rw [eJ] at hJ
    refine ⟨by simp, by rw [ho4 _ (by decide), gr _ (by decide)]; exact hi2, hq,
      by rw [ho4 _ (by decide), gr _ (by decide)]; exact hn2, W3b, W4b, hw3b, hw4b,
      fun k hk => by rw [hW3b k hk, hJ.2.1 k]; rfl, hkp.trans (hkp3.trans hkp4), fun k hk => ?_,
      fun k hk1 hk2 => ?_,
      (hu.trans (hu3.mono fun _ hz => .inl hz)).trans hu4, (hout.trans hout3).trans hout4,
      (hk2.trans hk3').trans hk43,
      (hk3.trans (Keep.unch hu3 (h.wdist 3 2 (by decide)))).trans hk44,
      fun z hz => hg4 _ (hg3 _ (hg _ hz)), fun x hx => ?_⟩
    · by_cases hkq : k = q
      · subst hkq; rw [hW4b, eC, eJ]
      · rw [hW4o k hkq]; exact hc4 k (by omega)
    · rw [hW4o k (by omega)]; exact hz4 k (by omega) hk2
    · rw [ho4 x (fun e => hx (.inr (.inr (.inr e)))), gr x (fun e => hx (.inr (.inr (.inr e)))), ho2 x hx]
  · rintro q le' m' ⟨hi, hq, hn', W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hg, ho⟩
    exact ⟨hi, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', W4', hw3',
      hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hg, fun x hx => by
        rw [temps_gso _ _ (fun e => hx (.inl e)), ho x hx]⟩
  · rintro le' m' ⟨-, -, -, W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hg, ho⟩
    exact hQ le' m' W4' hw4' hc4 hu ⟨W3', hw3', hz3, hkp⟩ hout hk2 hk3 hg ho

end

end NautyVerified.Proofs.Sparse.Bestcell
