import NautyVerified.Proofs.Sparse.Bestcell.Scan

/-!
# `bestcell_sg`'s counts

`wp_jloop`: `for (j = 0; j < di; ++j) body` with `size_t j`, as
`wp_forLoop`. `wp_zero`: `HITS[i] = COUNT[i] = 0` for the `nnt` cells.
`Kept`, `HOut` and the store lemmas are what `Count.lean` uses for the two
passes over a row in `bestcell_sg_count`. `HITS` changes only in its first
`n` entries, each to a natural below `2^31` (`Kept`).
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
open NautyVerified.Hybrid.Footprint (AgreesB)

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
      (∀ j < n, W3' j = (if j < K then .Vint (ir 0) else W3 j) ∧
        W4' j = (if j < K then .Vint (ir 0) else W4 j)) →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) → HOut m m' (w 2) K → Keep m m' (w 2) →
      Keep m m' (w 3) → IKeeps m m' w → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, x ≠ id.i → x ≠ id.tz → PTree.get x le' = PTree.get x le) →
      AgreesB m (wrs w n) m' → Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop zero) Q empty_env le m := by
  have hnlt := h.nlt
  let A := fun (k : Nat) (le' : temp_env) (m' : mem) => ∃ W3' W4',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ ArrayAt m' .Mint32 (w 3) 0 W4' n ∧
    (∀ j < n, W3' j = (if j < k then .Vint (ir 0) else W3 j) ∧
      W4' j = (if j < k then .Vint (ir 0) else W4 j)) ∧
    Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧ HOut m m' (w 2) K ∧ Keep m m' (w 2) ∧ Keep m m' (w 3) ∧
    IKeeps m m' w ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    (∀ x, x ≠ id.i → x ≠ id.tz → PTree.get x le' = PTree.get x le) ∧ AgreesB m (wrs w n) m'
  refine wp_forLoop id.i id.nnt _ K (by omega)
    (fun k le' m' => k ≤ K ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A k le' m')
    (fun k le' m' => PTree.get id.i le' = some (.Vint (ir k)) ∧ k < K ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A (k + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, hn', -⟩
    exact ⟨hk, hi, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hK, W3, W4, hw3, hw4,
      fun j _ => ⟨by rw [ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]⟩, Unch.refl _ _,
      Outside.refl _ _ _ _, Keep.refl _ _,
      Keep.refl _ _, IKeeps.refl _ _,
      fun _ h => h, fun x hx _ => temps_gso _ _ hx, Hybrid.Footprint.AgreesB.refl _ _⟩
  · rintro k le' m' hk ⟨-, hi, hn', W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hik, hg, ho, hag⟩
    have hf := (h.unch (hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps (le' := le') fun x hx => ho x
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    have hi1 : PTree.get id.i (PTree.set id.tz (.Vint (ir 0)) le') = some (.Vint (ir k)) := by
      rw [temps_gso _ _ (by decide)]; exact hi
    refine wp_idx_storeA (pe := .Etempvar id.work4 (tptr tint)) hw4' (by omega)
      (eval_wt (by rw [temps_gso _ _ (by decide)]; exact hf.t4)) rfl (tv id.i) k (by omega)
      (by simp only [Exec.evalExpr]; exact hi1) rfl (tv id.tz) tint rfl (ir 0) (.Vint (ir 0))
      (by simp only [Exec.evalExpr, temps_gss]) rfl ?_
    intro m1 hw4a hout1 hu1 hk1 hg1 hag1
    have hf1 := hf.unch (m' := m1) (hu1.mono fun _ hz => ⟨3, hz⟩)
    refine wp_idx_storeA (pe := .Etempvar id.work3 (tptr tint))
      (hw3'.unch hu1 (hf.wdist 2 3 (by decide))) (by omega)
      (eval_wt (by rw [temps_gso _ _ (by decide)]; exact hf1.t3)) rfl (tv id.i) k (by omega)
      (by simp only [Exec.evalExpr]; exact hi1) rfl (tv id.tz) tint rfl (ir 0) (.Vint (ir 0))
      (by simp only [Exec.evalExpr, temps_gss]) rfl ?_
    intro m2 hw3a hout2' hu2 hk2' hg2 hag2
    have hout2 : HOut m1 m2 (w 2) K := ⟨fun c o ho => hout2'.load c o (by
      simp only [show csize .Mint32 = 4 from rfl] at ho ⊢; omega), hout2'.access⟩
    refine ⟨by simp, hi1, hk, by rw [temps_gso _ _ (by decide)]; exact hn', _, _, hw3a,
      hw4a.unch hu2 (hf.wdist 3 2 (by decide)), fun j hj => ?_,
      (hu.trans (hu1.mono fun _ hz => .inr hz)).trans (hu2.mono fun _ hz => .inl hz),
      (hout.trans (Outside.of_unch hu1 (hf.wdist 2 3 (by decide)) _ _)).trans hout2,
      (hk2.trans (Keep.unch hu1 (hf.wdist 2 3 (by decide)))).trans hk2',
      (hk3.trans hk1).trans (Keep.unch hu2 (hf.wdist 3 2 (by decide))),
      (hik.trans (hf.ikeeps 3 hu1 (IKeep.store rfl hw4a (by omega) hout1))).trans (hf1.ikeeps2 hu2),
      fun z hz => hg2 _ (hg1 _ (hg _ hz)), fun x a b => by rw [temps_gso _ _ b, ho x a b],
      (hag.trans hag1).trans hag2⟩
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact ⟨upd_same _ _ _, upd_same _ _ _⟩
    · rw [upd_ne _ _ hjk, upd_ne _ _ hjk]
      obtain ⟨a, b⟩ := hz j hj
      by_cases hjk' : j < k
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [ite_eq_left hjk'] at a b; exact ⟨a, b⟩
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_right hjk'] at a b; exact ⟨a, b⟩
  · rintro k le' m' ⟨hi, hk, hn', W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hik, hg, ho, hag⟩
    exact ⟨hi, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', W4', hw3',
      hw4', hz, hu, hout, hk2, hk3, hik, hg, fun x a b => by rw [temps_gso _ _ a, ho x a b], hag⟩
  · rintro le' m' ⟨-, -, -, W3', W4', hw3', hw4', hz, hu, hout, hk2, hk3, hik, hg, ho, hag⟩
    exact hQ le' m' W3' W4' hw3' hw4' hz hu hout hk2 hk3 hik hg ho hag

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

end

end NautyVerified.Proofs.Sparse.Bestcell
