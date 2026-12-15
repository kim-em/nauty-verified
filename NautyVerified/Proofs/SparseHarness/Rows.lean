import NautyVerified.Proofs.SparseHarness.IOCalls
import NautyVerified.Proofs.SparseHarness.Fields
import NautyVerified.Proofs.SparseHarness.Syntax
import NautyVerified.Proofs.Harness.Output
import NautyVerified.Proofs.Search.EmitSparse
import NautyVerified.Statement.Sparse

/-!
# The canonical rows

`wp_rowsOut`: `for (i = 0; i < n; ++i) { op = nv_put(op, canong.d[i]);
op = nv_put_ints(op, canong.e + canong.v[i], canong.d[i]); }`, with `canong`
holding the rows `R` (`CanonAt`, all `n` rows meaningful), appends the lines
of `(List.range n).flatMap (Statement.sparseRow R)`: each row's degree, then
its neighbours in stored order. A row of degree 0 goes through
`putIntsNilSpecB`, since `canong.e` is `NULL` when there are no edges.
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
open NautyVerified.Proofs.IO (Appends lineD putMax)
open NautyVerified.Proofs.Harness (OutAt wp_putopG)
open NautyVerified.Proofs.Sparse (sgTy fofs eval_idx eval_idx_l lr_add CanonAt CanonRows base cePtr
  addr_elem_l)
open Hex.GraphIso.Nauty.Sparse (Rows)

/-- `canong.d`, `canong.v`, `canong.e`. -/
abbrev cgD : expr := mem_ sparse.id.canong sparse.id.«d» (tptr tint)
abbrev cgV : expr := mem_ sparse.id.canong sparse.id.«v» (tptr tulong)
abbrev cgE : expr := mem_ sparse.id.canong sparse.id.«e» (tptr tint)

/-- `canong.d[i]`. -/
abbrev degI : expr := .Ederef (.Ebinop .Oadd cgD (tv sparse.id.i) (tptr tint)) tint

/-- `canong.e + canong.v[i]`. -/
abbrev rowP : expr :=
  .Ebinop .Oadd cgE (.Ederef (.Ebinop .Oadd cgV (tv sparse.id.i) (tptr tulong)) tulong) (tptr tint)

/-- The body of the row loop. -/
abbrev rowBody : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Scall (some (idOf 732)) (.Evar sparse.id.nv_put (tfun [tint, tlong] tint))
        [tv sparse.id.op, degI]))
      (.Sset sparse.id.op (tv (idOf 732))))
    (.Ssequence
      (sk (.Scall (some (idOf 733)) (.Evar sparse.id.nv_put_ints (tfun [tint, tptr tint, tlong] tint))
        [tv sparse.id.op, rowP, degI]))
      (.Sset sparse.id.op (tv (idOf 733))))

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

theorem eval_binop {ge : genv} {e : env} {le : temp_env} {m : mem} {op : Cfrontend.Cop.binary_operation}
    {a b : expr} {ty : Cfrontend.Ctypes.type} {va vb : val}
    (ha : Exec.evalExpr ge e le m a = some va) (hb : Exec.evalExpr ge e le m b = some vb) :
    Exec.evalExpr ge e le m (.Ebinop op a b ty) =
      Cfrontend.Cop.sem_binary_operation ge.genv_cenv op va (typeof a) vb (typeof b) m := by
  simp only [Exec.evalExpr, ha, hb]

/-- Row `k`'s neighbours, as `nv_put_ints` reads them. -/
def rowNbrs {n : Nat} (R : Rows n) (k : Nat) : List Int :=
  (List.range (R.degree k)).map fun j => ((R.neighbors[R.offsets[k]! + j]! : Nat) : Int)

theorem sparseRow_eq {n : Nat} (R : Rows n) {k : Nat} (h : R.offsets[k + 1]! ≤ R.neighbors.size) :
    Statement.sparseRow R k = (R.degree k : Int) :: rowNbrs R k := by
  simp only [Statement.sparseRow, extract_toList h, List.map_map, rowNbrs]
  rfl

/-- What the rows before `k` append. -/
abbrev rowsBytes {n : Nat} (R : Rows n) (k : Nat) : List Nat :=
  ((List.range k).flatMap (Statement.sparseRow R)).flatMap lineD

theorem rowsBytes_succ {n : Nat} (R : Rows n) (k : Nat)
    (h : R.offsets[k + 1]! ≤ R.neighbors.size) :
    rowsBytes R (k + 1) = rowsBytes R k ++ lineD (R.degree k : Int) ++ (rowNbrs R k).flatMap lineD := by
  simp only [rowsBytes, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, sparseRow_eq R h, List.append_assoc]

set_option maxRecDepth 100000 in
theorem wp_rowsOut (io : IOFacts) {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    {n : Nat} {R : Rows n} {bc bv bd be : block} {vo dofs eo : ptrofs}
    (hn0 : 0 < n) (hN : n < 2147483648)
    (hcg : PTree.get sparse.id.canong e = some (bc, sgTy))
    (hw : PTree.get sparse.id.nv_put e = none) (hwi : PTree.get sparse.id.nv_put_ints e = none)
    (hC : CanonAt m bc Ptrofs.zero R n bv vo bd dofs be eo)
    (hn : PTree.get sparse.id.n le = some (.Vint (ir n)))
    {t₀ : trace} {bs P : List Nat} (hop : PTree.get sparse.id.op le = some (.Vint (ir P.length)))
    (hO : OutAt obS t₀ bs P)
    (hpis : IO.PisOk m pisS) (hnc : bc ≠ pisS) (hnv : bv ≠ pisS) (hnd : bd ≠ pisS)
    (hne : 0 < R.neighbors.size → be ≠ pisS)
    (hQ : ∀ t le' P' m', OutAt obS (t₀ ++ t) (bs ++ rowsBytes R n) P' →
      PTree.get sparse.id.op le' = some (.Vint (ir P'.length)) →
      (∀ x, x ≠ sparse.id.i → x ≠ sparse.id.op → x ≠ idOf 732 → x ≠ idOf 733 →
        PTree.get x le' = PTree.get x le) →
      Unch m m' (· = pisS) → (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) →
      (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) → IO.PisOk m' pisS →
      Q.normal t e le' m') :
    Wp Statement.xi sparseGe f (forT sparse.id.i (tv sparse.id.n) rowBody) Q e le m := by
  obtain ⟨_, _, _, -, -, -, hR⟩ := hC.rows
  have hbase : base R n = R.offsets[n]! := by unfold base; rw [ite_eq_right (by omega)]
  have hsz := hR.base_le
  have hoff : ∀ i ≤ n, R.offsets[i]! ≤ R.neighbors.size := fun i hi =>
    Nat.le_trans (offs_mono hR hi (Nat.le_refl n)) (hbase ▸ hsz)
  let Inv := fun (k : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    k ≤ n ∧ PTree.get sparse.id.i le' = some (.Vint (ir k)) ∧ Unch m m' (· = pisS) ∧
    (∀ z, Mem.valid_block m z ↔ Mem.valid_block m' z) ∧
    (∀ z o k p, Mem.perm m z o k p ↔ Mem.perm m' z o k p) ∧ IO.PisOk m' pisS ∧
    ∃ Pk : List Nat, PTree.get sparse.id.op le' = some (.Vint (ir Pk.length)) ∧
      OutAt obS (t₀ ++ t) (bs ++ rowsBytes R k) Pk ∧
      ∀ x, x ≠ sparse.id.i → x ≠ sparse.id.op → x ≠ idOf 732 → x ≠ idOf 733 →
        PTree.get x le' = PTree.get x le
  refine wp_forT (Inv := Inv) sparse.id.i (tv sparse.id.n) rowBody n hN ?_ ?_ ?_ ?_
  · rintro k t le' m' ⟨hk, hi, -, -, -, -, Pk, -, -, ho⟩
    refine ⟨hk, hi, ?_, rfl⟩
    show PTree.get _ _ = _
    rw [ho _ (by decide) (by decide) (by decide) (by decide)]; exact hn
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, Unch.refl _ _, fun _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl, hpis, P, by rw [temps_gso _ _ (by decide)]; exact hop, ?_,
      fun x h1 _ _ _ => temps_gso _ _ h1⟩
    simpa [rowsBytes] using hO
  · rintro k t le' mk hk ⟨-, hi, hu, hvk, hpk, hpisk, Pk, hopk, hOk, ho⟩
    have hCk := hC.unch hu hnc hnv hnd hne
    obtain ⟨vv, dv, ev, hva, hda, hea, hR⟩ := hCk.rows
    have hD : ∀ le', Exec.evalExpr sparseGe e le' mk cgD = some (.Vptr bd dofs) :=
      fun le' => eval_memF hcg (Sparse.lval_d bc _) rfl hCk.d
    have hV : ∀ le', Exec.evalExpr sparseGe e le' mk cgV = some (.Vptr bv vo) :=
      fun le' => eval_memF hcg (Sparse.lval_v bc _) rfl hCk.v
    have hE : ∀ le', Exec.evalExpr sparseGe e le' mk cgE = some (cePtr R.neighbors.size be eo) :=
      fun le' => eval_memF hcg (Sparse.lval_e bc _) rfl hCk.e
    have hdk := hR.deg k hk
    have hmk := hR.mono k hk
    have hk1 := hoff (k + 1) (by omega)
    have hdeg : R.degree k = R.offsets[k + 1]! - R.offsets[k]! := rfl
    have hdI : ∀ le'', PTree.get sparse.id.i le'' = some (.Vint (ir k)) →
        Exec.evalExpr sparseGe e le'' mk degI = some (.Vint (ir (R.degree k : Int))) := fun le'' hi'' => by
      rw [eval_idx hda hN (hD le'') rfl rfl rfl (tv sparse.id.i) k hk hi'' rfl, hR.d k hk]
    have hvI : ∀ le'', PTree.get sparse.id.i le'' = some (.Vint (ir k)) →
        Exec.evalExpr sparseGe e le'' mk (.Ederef (.Ebinop .Oadd cgV (tv sparse.id.i) (tptr tulong)) tulong) =
          some (.Vlong (lr (R.offsets[k]! : Int))) := fun le'' hi'' => by
      rw [eval_idx hva hN (hV le'') rfl rfl rfl (tv sparse.id.i) k hk hi'' rfl, hR.v k hk]
    apply wp_seq
    refine wp_putopG Search.putSparse (idOf 732) sparse.id.op (x := (R.degree k : Int)) hw ?_
      (by omega) (by omega) hOk fun t1 P1 hO1 => ?_
    · simp only [Exec.evalExprlist]
      rw [hdI le' hi]
      simp only [Exec.evalExpr, hopk, typeof, cop]
      rw [cast_int_long_ir ⟨by omega, by omega⟩]
    simp only [seqPost, Post.after]
    have hi1 : PTree.get sparse.id.i (PTree.set sparse.id.op (.Vint (ir P1.length))
        (PTree.set (idOf 732) (.Vint (ir P1.length)) le')) = some (.Vint (ir k)) := by
      rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi
    have hfin : ∀ (t2 : trace) (P2 : List Nat) (m2 : mem), P2.length ≤ putMax →
        Appends obS t2 P1 ((rowNbrs R k).flatMap lineD) P2 →
        Unch mk m2 (· = pisS) → (∀ z, Mem.valid_block mk z ↔ Mem.valid_block m2 z) →
        (∀ z o k p, Mem.perm mk z o k p ↔ Mem.perm m2 z o k p) → IO.PisOk m2 pisS →
        PTree.get sparse.id.i (PTree.set sparse.id.op (.Vint (ir P2.length))
          (PTree.set (idOf 733) (.Vint (ir P2.length)) (PTree.set sparse.id.op (.Vint (ir P1.length))
            (PTree.set (idOf 732) (.Vint (ir P1.length)) le')))) = some (.Vint (ir k)) ∧
        Inv (k + 1) (t ++ (t1 ++ t2)) (PTree.set sparse.id.i (.Vint (ir (k + 1 : Nat)))
          (PTree.set sparse.id.op (.Vint (ir P2.length))
          (PTree.set (idOf 733) (.Vint (ir P2.length)) (PTree.set sparse.id.op (.Vint (ir P1.length))
            (PTree.set (idOf 732) (.Vint (ir P1.length)) le'))))) m2 := by
      intro t2 P2 m2 hP2 hap hu2 hv2 hp2 hpis2
      refine ⟨?_, by omega, temps_gss _ _ _, hu.trans hu2, fun z => (hvk z).trans (hv2 z),
        fun z o k p => (hpk z o k p).trans (hp2 z o k p), hpis2, P2, ?_, ?_, ?_⟩
      · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi1
      · rw [temps_gso _ _ (by decide), temps_gss]
      · have h := hO1.step hap hP2 (IO.flatMap_lineD_lt _)
        rw [rowsBytes_succ R k hk1]
        simp only [List.append_assoc, trace_append_assoc] at h ⊢
        exact h
      · intro x h1 h2 h3 h4
        rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h4, temps_gso _ _ h2, temps_gso _ _ h3,
          ho x h1 h2 h3 h4]
    have hlen : (rowNbrs R k).length = R.degree k := by simp [rowNbrs]
    by_cases hd0 : R.degree k = 0
    · -- no neighbours: any pointer
      obtain ⟨vp, hvp, hcast⟩ : ∃ vp, Exec.evalExpr sparseGe e (PTree.set sparse.id.op (.Vint (ir P1.length))
          (PTree.set (idOf 732) (.Vint (ir P1.length)) le')) mk rowP = some vp ∧
          Cfrontend.Cop.sem_cast vp (tptr tint) (tptr tint) mk = some vp := by
        rw [eval_binop (hE _) (hvI _ hi1)]
        unfold cePtr
        split
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
      refine wp_putIntsNilOp io (idOf 733) sparse.id.op (P := P1) (vp := vp) hwi ?_ hO1.2.1 hO1.2.2
        fun t2 P2 hP2 hap => hfin t2 P2 mk hP2 ?_ (Unch.refl _ _) (fun _ => Iff.rfl)
          (fun _ _ _ _ => Iff.rfl) hpisk
      · simp only [Exec.evalExprlist]
        rw [hvp, hdI _ hi1, hd0]
        simp only [Exec.evalExpr, temps_gss, typeof, hcast]
        rfl
      · have : rowNbrs R k = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hd0])
        rw [this]; exact hap
    · -- `canong.e` is a pointer into the neighbours
      have hpos : 0 < R.neighbors.size := by omega
      have hlt : R.offsets[k]! + R.degree k ≤ base R n := by
        rw [hbase]; have := offs_mono hR (show k + 1 ≤ n by omega) (Nat.le_refl n); omega
      have h62 := hea.size_lt
      have hfit := hea.fits
      have hb0 := hea.base_nonneg
      have hptr : Exec.evalExpr sparseGe e (PTree.set sparse.id.op (.Vint (ir P1.length))
          (PTree.set (idOf 732) (.Vint (ir P1.length)) le')) mk rowP =
          some (.Vptr be (Ptrofs.add eo (Ptrofs.mul (Ptrofs.repr (zOfInt 4))
            (Ptrofs.of_int64 (lr (R.offsets[k]! : Int)))))) := by
        rw [eval_binop (hE _) (hvI _ hi1), Sparse.cePtr_pos hpos]
        rfl
      have haddr : intOfZ (Ptrofs.unsigned (Ptrofs.add eo (Ptrofs.mul (Ptrofs.repr (zOfInt 4))
          (Ptrofs.of_int64 (lr (R.offsets[k]! : Int)))))) =
          intOfZ (Ptrofs.unsigned eo) + csize .Mint32 * R.offsets[k]! := by
        rw [addr_elem_l eo (zOfInt 4) .Mint32 rfl rfl (by omega) (by
          have h4 : csize .Mint32 = 4 := rfl
          rw [h4]; rw [h4] at hfit; omega), elemOfs, intOfZ_zOfInt]
      have hwin := ArrayAt.window hea (k := R.offsets[k]!) (L := R.degree k) (by omega)
      rw [← haddr] at hwin
      refine wp_putIntsOp io (idOf 733) sparse.id.op (P := P1) (xs := rowNbrs R k) (b := be)
        (ofs := Ptrofs.add eo (Ptrofs.mul (Ptrofs.repr (zOfInt 4)) (Ptrofs.of_int64 (lr (R.offsets[k]! : Int))))) hwi ?_ hO1.2.1
        (by rw [hlen]; omega) hO1.2.2 ?_ ?_ hpisk (hne hpos) hfin
      · simp only [Exec.evalExprlist]
        rw [hptr, hdI _ hi1, hlen]
        simp only [Exec.evalExpr, temps_gss, typeof, cop]
        rw [cast_int_long_ir ⟨by omega, by omega⟩]
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have := hR.small (R.offsets[k]! + j) (by have := List.mem_range.1 hj; omega)
        omega
      · rw [hlen]
        refine hwin.congr fun j hj => ?_
        rw [hR.e _ (by omega)]
        simp [rowNbrs, List.getElem!_eq_getElem?_getD, hj]
  · rintro t le' m' ⟨-, -, hu, hv, hp, hpis', Pk, hopk, hOk, ho⟩
    exact hQ t le' Pk m' hOk hopk ho hu hv hp hpis'

end NautyVerified.Proofs.SparseHarness
