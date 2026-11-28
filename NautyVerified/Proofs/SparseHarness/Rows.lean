import NautyVerified.Proofs.SparseHarness.Edge

/-!
# The canonical rows

`wp_rowsOut`: `for (i = 0; i < n; ++i) { nv_write(canong.d[i]); for (j = 0;
j < canong.d[i]; ++j) nv_write(canong.e[canong.v[i] + (size_t)j]); }`, with
`canong` holding the rows `R` (`CanonAt`, all `n` rows meaningful), writes
`(List.range n).flatMap (Statement.sparseRow R)`: each row's degree, then
its neighbours in stored order.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Harness (tv pi wr IOEnv wp_wrG forT wp_forT signed_lr)
open NautyVerified.Proofs.Search (Writes)
open NautyVerified.Proofs.Sparse (sgTy fofs eval_idx eval_idx_l lr_add CanonAt CanonRows base cePtr)
open Hex.GraphIso.Nauty.Sparse (Rows)

/-- `canong.d`, `canong.v`, `canong.e`. -/
abbrev cgD : expr := mem_ sparse.id.canong sparse.id.«d» (tptr tint)
abbrev cgV : expr := mem_ sparse.id.canong sparse.id.«v» (tptr tulong)
abbrev cgE : expr := mem_ sparse.id.canong sparse.id.«e» (tptr tint)

/-- The inner body: `nv_write(canong.e[canong.v[i] + (size_t)j])`. -/
abbrev innerBody : statement :=
  sk (wr (.Ederef (.Ebinop .Oadd cgE
    (.Ebinop .Oadd (.Ederef (.Ebinop .Oadd cgV (tv sparse.id.i) (tptr tulong)) tulong)
      (.Ecast (tv sparse.id.j) tulong) tulong) (tptr tint)) tint))

/-- The bound of the inner loop, `canong.d[i]`. -/
abbrev degI : expr := .Ederef (.Ebinop .Oadd cgD (tv sparse.id.i) (tptr tint)) tint

/-- The body of the row loop. -/
abbrev rowBody : statement :=
  .Ssequence (sk (wr degI)) (forT sparse.id.j degI innerBody)

theorem rowOut_eq :
    .Ssequence (sk (.Sset sparse.id.i (ci 0 tint))) rowOut = forT sparse.id.i (tv sparse.id.n) rowBody :=
  rfl

/-- Evaluating a member of a local struct, its load stated at `fofs`. -/
theorem eval_memF {ge : genv} {e : env} {le : temp_env} {m : mem} {x f : ident}
    {ty : Cfrontend.Ctypes.type} {chunk : memory_chunk} {b : block} {k : Int} {v : val}
    (hx : PTree.get x e = some (b, sgTy))
    (hl : Exec.lvalOfField ge sgTy f (.Vptr b Ptrofs.zero) =
      some (b, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt k)), .Full))
    (hmode : access_mode ty = .By_value chunk)
    (hv : Mem.load chunk m b (fofs Ptrofs.zero k) = some v) :
    Exec.evalExpr ge e le m (mem_ x f ty) = some v := by
  simp only [Exec.evalExpr, Exec.lvalOfVar, hx, ite_true]
  simp only [Exec.derefLoc, typeof, show access_mode sgTy = .By_copy from rfl, hl]
  rw [hmode]
  exact hv

/-- An extracted range of an array, entry by entry. -/
theorem extract_toList {a : Array Nat} {s t : Nat} (h : t ≤ a.size) :
    (a.extract s t).toList = (List.range (t - s)).map (fun j => a[s + j]!) := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [Array.getElem_toList, Array.getElem_extract, List.getElem_map, List.getElem_range]
  rw [getElem!_pos a (s + j) (by simp at h1; omega)]

/-- Offsets increase along the stored rows. -/
theorem offs_mono {n : Nat} {R : Rows n} {sr : Nat} {vv dv ev : Nat → val}
    (h : CanonRows R sr vv dv ev) {a b : Nat} (hab : a ≤ b) (hb : b ≤ sr) :
    R.offsets[a]! ≤ R.offsets[b]! := by
  induction b with
  | zero => rw [Nat.le_zero.1 hab]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h' : a = b + 1
    · rw [h']; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (h.mono b (by omega))

set_option maxRecDepth 100000 in
theorem wp_rowsOut {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (io : IOEnv sparseGe) {n : Nat} {R : Rows n} {bc bv bd be : block} {vo dofs eo : ptrofs}
    (hn0 : 0 < n) (hN : n < 2147483648)
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy)) (hw : PTree.get dense.id.nv_write e = none)
    (hC : CanonAt m bc Ptrofs.zero R n bv vo bd dofs be eo)
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    (hQ : ∀ t le', Writes t ((List.range n).flatMap (Statement.sparseRow R)) →
      (∀ x, x ≠ sparse.id.i → x ≠ sparse.id.j → PTree.get x le' = PTree.get x le) → Q.normal t e le' m) :
    Wp Statement.xi sparseGe f (forT sparse.id.i (tv sparse.id.n) rowBody) Q e le m := by
  obtain ⟨vv, dv, ev, hva, hda, hea, hR⟩ := hC.rows
  have hbase : base R n = R.offsets[n]! := by unfold base; rw [ite_eq_right (by omega)]
  have hsz := hR.base_le
  have h62 := hea.size_lt
  have hoff : ∀ i ≤ n, R.offsets[i]! ≤ R.neighbors.size := fun i hi =>
    Nat.le_trans (offs_mono hR (Nat.le_refl _) hi |> fun _ => offs_mono hR hi (Nat.le_refl n))
      (hbase ▸ hsz)
  have hD : ∀ le', Exec.evalExpr sparseGe e le' m cgD = some (.Vptr bd dofs) :=
    fun le' => eval_memF hcg (Sparse.lval_d bc _) rfl hC.d
  have hV : ∀ le', Exec.evalExpr sparseGe e le' m cgV = some (.Vptr bv vo) :=
    fun le' => eval_memF hcg (Sparse.lval_v bc _) rfl hC.v
  have hE : ∀ le', Exec.evalExpr sparseGe e le' m cgE = some (cePtr R.neighbors.size be eo) :=
    fun le' => eval_memF hcg (Sparse.lval_e bc _) rfl hC.e
  let Inv := fun (k : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    k ≤ n ∧ PTree.get sparse.id.i le' = some (.Vint (ir k)) ∧ m = m' ∧
    Writes t ((List.range k).flatMap (Statement.sparseRow R)) ∧
    ∀ x, x ≠ sparse.id.i → x ≠ sparse.id.j → PTree.get x le' = PTree.get x le
  refine wp_forT (Inv := Inv) sparse.id.i (tv sparse.id.n) rowBody n hN ?_ ?_ ?_ ?_
  · rintro k t le' m' ⟨hk, hi, -, -, ho⟩
    refine ⟨hk, hi, ?_, rfl⟩
    show PTree.get _ _ = _
    rw [ho _ (by decide) (by decide)]; exact hn
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, rfl, Writes.nil, fun x h1 _ => temps_gso _ _ h1⟩
  · rintro k t le' m' hk ⟨-, hi, rfl, hwr, ho⟩
    have hdeg : R.degree k = R.offsets[k + 1]! - R.offsets[k]! := rfl
    have hdk := hR.deg k hk
    have hmk := hR.mono k hk
    have hk1 := hoff (k + 1) (by omega)
    have hdk : Exec.evalExpr sparseGe e le' m degI = some (.Vint (ir (R.degree k : Int))) := by
      rw [eval_idx hda hN (hD le') rfl rfl rfl (tv sparse.id.i) k hk hi rfl, hR.d k hk]
    wp_seqs
    refine wp_wrG io (x := lr (R.degree k : Int)) hw ?_ fun t1 w1 => ?_
    · simp only [Exec.evalExprlist, hdk, typeof, cop]
      rw [cast_int_long_ir ⟨by omega, by omega⟩]
    simp only [seqPost, Post.after]
    let Inv' := fun (j : Nat) (t' : trace) (le'' : temp_env) (m'' : mem) =>
      j ≤ R.degree k ∧ PTree.get sparse.id.j le'' = some (.Vint (ir j)) ∧ m = m'' ∧
      Writes t' ((List.range j).map fun j => ((R.neighbors[R.offsets[k]! + j]! : Nat) : Int)) ∧
      ∀ x, x ≠ sparse.id.j → PTree.get x le'' = PTree.get x le'
    refine wp_forT (Inv := Inv') sparse.id.j degI innerBody (R.degree k) (by omega) ?_ ?_ ?_ ?_
    · rintro j t' le'' m'' ⟨hj, hjv, rfl, -, ho'⟩
      refine ⟨hj, hjv, ?_, rfl⟩
      rw [eval_idx hda hN (hD le'') rfl rfl rfl (tv sparse.id.i) k hk
        (by show PTree.get _ _ = _; rw [ho' _ (by decide)]; exact hi) rfl, hR.d k hk]
    · exact ⟨Nat.zero_le _, temps_gss _ _ _, rfl, Writes.nil, fun x h1 => temps_gso _ _ h1⟩
    · rintro j t' le'' m'' hj ⟨-, hjv, rfl, hwr', ho'⟩
      have hi'' : PTree.get sparse.id.i le'' = some (.Vint (ir k)) := by rw [ho' _ (by decide)]; exact hi
      have hpos : 0 < R.neighbors.size := by omega
      have hidx : R.offsets[k]! + j < R.neighbors.size := by omega
      have hlt : R.offsets[k]! + j < base R n := by
        rw [hbase]; have := offs_mono hR (show k + 1 ≤ n by omega) (Nat.le_refl n); omega
      have hsm := hR.small _ hlt
      have hvk : Exec.evalExpr sparseGe e le'' m
          (.Ederef (.Ebinop .Oadd cgV (tv sparse.id.i) (tptr tulong)) tulong) =
          some (.Vlong (lr (R.offsets[k]! : Int))) := by
        rw [eval_idx hva hN (hV le'') rfl rfl rfl (tv sparse.id.i) k hk hi'' rfl, hR.v k hk]
      have hix : Exec.evalExpr sparseGe e le'' m
          (.Ebinop .Oadd (.Ederef (.Ebinop .Oadd cgV (tv sparse.id.i) (tptr tulong)) tulong)
            (.Ecast (tv sparse.id.j) tulong) tulong) = some (.Vlong (lr ((R.offsets[k]! + j : Nat) : Int))) := by
        simp only [Exec.evalExpr] at hvk ⊢
        rw [hvk, hjv]
        simp only [typeof, cop]
        rw [cast_int_long_ir ⟨by omega, by omega⟩, lr_add]
      have hel := eval_idx_l (ty := tint) hea (by omega)
        (by rw [hE le'', Sparse.cePtr_pos hpos]) rfl rfl rfl _ _ hidx hix rfl
      wp_seqs
      refine wp_wrG io (x := lr (R.neighbors[R.offsets[k]! + j]! : Int)) hw ?_ fun t2 w2 => ?_
      · simp only [Exec.evalExprlist, hel, hR.e _ hlt, typeof, cop]
        rw [cast_int_long_ir ⟨by omega, by omega⟩]
      refine ⟨hjv, by omega, temps_gss _ _ _, rfl, ?_, fun x h1 => by rw [temps_gso _ _ h1, ho' x h1]⟩
      rw [List.range_succ, List.map_append]
      have h := hwr'.append w2
      rw [signed_lr (by omega) (by omega)] at h
      exact h
    · rintro t' le'' m'' ⟨-, -, rfl, hwr', ho'⟩
      refine ⟨by rw [ho' _ (by decide)]; exact hi, by omega, temps_gss _ _ _, rfl, ?_,
        fun x h1 h2 => by rw [temps_gso _ _ h1, ho' x h2, ho x h1 h2]⟩
      have h := hwr.append (w1.append hwr')
      rw [signed_lr (by omega) (by omega)] at h
      have hrow : Statement.sparseRow R k = [(R.degree k : Int)] ++
          (List.range (R.degree k)).map fun j => ((R.neighbors[R.offsets[k]! + j]! : Nat) : Int) := by
        simp only [Statement.sparseRow, extract_toList (hoff (k + 1) (by omega)), List.map_map]
        rfl
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hrow]
      exact h
  · rintro t le' m' ⟨-, -, rfl, hwr, ho⟩
    exact hQ t le' hwr ho

end NautyVerified.Proofs.SparseHarness
