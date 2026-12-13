import NautyVerified.Proofs.SparseHarness.SgInit

/-!
# The degree loop

`wp_degs`: `for (i = 0; i < n; ++i) { sg.d[i] = (int)nv_read(); sg.v[i] =
nde; nde += (size_t)sg.d[i]; }`, with the reads returning `ds`, leaves `ds`
in `d`, the running sums of `ds` in `v` (`sums ds`) and their total in `nde`.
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
open NautyVerified.Proofs.Harness (tv pi rd IOEnv wp_rdG forT wp_forT prefixArr prefixArr_get
  ints_prefixArr_succ Reads rdTr signed_lr seg_lr)
open NautyVerified.Proofs.Sparse (sgTy eval_idx wp_idx_store lr_add)

/-- `sg.d`, `sg.v`. -/
abbrev sgD : expr := mem_ sparse.id.sg sparse.id.«d» (tptr tint)
abbrev sgV : expr := mem_ sparse.id.sg sparse.id.«v» (tptr tulong)

/-- The body of the degree loop. -/
abbrev degBody : statement :=
  .Ssequence
    (.Ssequence (sk (rd (idOf 721)))
      (.Sassign (.Ederef (.Ebinop .Oadd sgD (tv sparse.id.i) (tptr tint)) tint)
        (.Ecast (.Etempvar (idOf 721) tlong) tint)))
    (.Ssequence
      (sk (.Sassign (.Ederef (.Ebinop .Oadd sgV (tv sparse.id.i) (tptr tulong)) tulong)
        (.Etempvar sparse.id.nde tulong)))
      (sk (.Sset sparse.id.nde
        (.Ebinop .Oadd (.Etempvar sparse.id.nde tulong)
          (.Ecast (.Ederef (.Ebinop .Oadd sgD (tv sparse.id.i) (tptr tint)) tint) tulong) tulong))))

theorem degLoop_eq :
    .Ssequence (sk (.Sset sparse.id.i (ci 0 tint))) degLoop = forT sparse.id.i (tv sparse.id.n) degBody :=
  rfl

/-- The running sums of `ds`, as the `v` array holds them after `k` steps. -/
def sumsArr (ds : List Nat) (k j : Nat) : val :=
  .Vlong (lr ((if j < k then (ds.take j).sum else 0 : Nat) : Int))

theorem sum_take_succ {ds : List Nat} {k : Nat} (hk : k < ds.length) :
    (ds.take (k + 1)).sum = (ds.take k).sum + ds[k]! := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    getElem!_pos ds k hk]
  simp

theorem sum_take_le (ds : List Nat) (k : Nat) : (ds.take k).sum ≤ ds.sum := by
  induction ds generalizing k with
  | nil => simp
  | cons a t ih => cases k with
    | zero => simp
    | succ k => simp only [List.take_succ_cons, List.sum_cons]; have := ih k; omega

set_option maxRecDepth 100000 in
theorem wp_degs {f : function} {Q : Post} {e : env} {le : temp_env} {m : mem}
    (io : IOEnv sparseGe) {bsg bv bd : block} {vals : Nat → Option val} {N : Nat}
    (ds : List Nat) (hlen : ds.length = N) (hN : N < 2147483648)
    (hds : ∀ j < N, ds[j]! < 2147483648) (hsum : ds.sum < 2 ^ 63)
    {W : Nat → List Int} {o : Nat} (hW : IO.SegsFor W o (ds.map (fun c : Nat => (c : Int))))
    (he : PTree.get dense.id.nv_read e = none)
    (hsg : PTree.get sparse.id.sg e = some (bsg, sgTy)) (hS : SgAt m bsg vals)
    (hv1 : vals 1 = some (.Vptr bv Ptrofs.zero)) (hv3 : vals 3 = some (.Vptr bd Ptrofs.zero))
    (hn : PTree.get sparse.id.n le = some (.Vint (ir N)))
    (hnde : PTree.get sparse.id.nde le = some (.Vlong (lr 0)))
    (hd0 : ArrayAt m .Mint32 bd 0 (fun _ => .Vint (ir 0)) N)
    (hv0 : ArrayAt m .Mint64 bv 0 (fun _ => .Vlong (lr 0)) N)
    (hb1 : bv ≠ bd) (hb2 : bsg ≠ bv) (hb3 : bsg ≠ bd)
    (hQ : ∀ t le' m', Reads W o t (ds.map (fun c : Nat => (c : Int))) →
      ArrayAt m' .Mint32 bd 0 (ints (prefixArr ds N N)) N →
      ArrayAt m' .Mint64 bv 0 (sumsArr ds N) N → SgAt m' bsg vals →
      Unch m m' (fun z => z = bv ∨ z = bd) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      PTree.get sparse.id.nde le' = some (.Vlong (lr (ds.sum : Int))) →
      (∀ x, x ≠ sparse.id.i → x ≠ sparse.id.nde → x ≠ idOf 721 → PTree.get x le' = PTree.get x le) →
      Q.normal t e le' m') :
    Wp Statement.xi sparseGe f (forT sparse.id.i (tv sparse.id.n) degBody) Q e le m := by
  let Inv := fun (k : Nat) (t : trace) (le' : temp_env) (m' : mem) =>
    k ≤ N ∧ PTree.get sparse.id.i le' = some (.Vint (ir k)) ∧
    Reads W o t ((ds.take k).map (fun c : Nat => (c : Int))) ∧
    ArrayAt m' .Mint32 bd 0 (ints (prefixArr ds N k)) N ∧
    ArrayAt m' .Mint64 bv 0 (sumsArr ds k) N ∧ SgAt m' bsg vals ∧
    Unch m m' (fun z => z = bv ∨ z = bd) ∧
    PTree.get sparse.id.nde le' = some (.Vlong (lr ((ds.take k).sum : Int))) ∧
    (∀ x, x ≠ sparse.id.i → x ≠ sparse.id.nde → x ≠ idOf 721 → PTree.get x le' = PTree.get x le) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)
  refine wp_forT (Inv := Inv) sparse.id.i (tv sparse.id.n) degBody N hN ?_ ?_ ?_ ?_
  · rintro k t le' m' ⟨hk, hi, -, -, -, -, -, -, ho, -⟩
    refine ⟨hk, hi, ?_, rfl⟩
    show PTree.get _ _ = _
    rw [ho _ (by decide) (by decide) (by decide)]; exact hn
  · refine ⟨Nat.zero_le _, temps_gss _ _ _, Reads.nil,
      hd0.congr fun j hj => by simp [ints, prefixArr_get hj],
      hv0.congr fun j hj => by simp [sumsArr], hS, Unch.refl _ _, ?_,
      fun x h1 _ _ => temps_gso _ _ h1, fun _ h => h⟩
    rw [temps_gso _ _ (by decide)]; simpa using hnde
  · rintro k t le' m' hk ⟨-, hi, hr, had, hav, hS', hu, hnd, ho, hgr⟩
    have hdk := hds k hk
    have hsk : (ds.take k).sum + ds[k]! < 2 ^ 63 := by
      have := sum_take_le ds (k + 1); rw [sum_take_succ (by omega)] at this; omega
    wp_seqs
    have hsk : IO.Seg (intOfZ (Lib.Integers.Int64.signed (lr (ds[k]! : Int)))) (W (o + k)) :=
      seg_lr (by omega) (by omega) (hW.seg_map (by omega))
    refine wp_rdG io (idOf 721) (lr (ds[k]! : Int)) (W (o + k)) hsk he ?_
    let le1 := PTree.set (idOf 721) (.Vlong (lr (ds[k]! : Int))) le'
    have hi1 : PTree.get sparse.id.i le1 = some (.Vint (ir k)) := by
      rw [temps_gso _ _ (by decide)]; exact hi
    have hD : ∀ mm, SgAt mm bsg vals → Exec.evalExpr sparseGe e le1 mm sgD = some (.Vptr bd Ptrofs.zero) :=
      fun mm h => eval_slot (j := 3) (by decide) hsg (Sparse.lval_d bsg _) rfl h hv3
    have hV : ∀ mm, SgAt mm bsg vals → Exec.evalExpr sparseGe e le1 mm sgV = some (.Vptr bv Ptrofs.zero) :=
      fun mm h => eval_slot (j := 1) (by decide) hsg (Sparse.lval_v bsg _) rfl h hv1
    wp_seqs
    refine wp_idx_store (ty := tint) had hN (hD m' hS') rfl rfl rfl (tv sparse.id.i) k hk hi1 rfl _ tint rfl
      (.Vint (ir (ds[k]! : Int))) (.Vint (ir (ds[k]! : Int)))
      (by simp only [Exec.evalExpr, le1, temps_gss, typeof, cop]; rw [Refine.repr_unsigned_lr hdk])
      rfl rfl ?_
    intro m1 ha1 hu1 _ hg1
    have hS1 : SgAt m1 bsg vals := hS'.unch hu1 (fun h => hb3 h)
    have ha1' : ArrayAt m1 .Mint32 bd 0 (ints (prefixArr ds N (k + 1))) N :=
      ha1.congr fun j hj => ints_prefixArr_succ hj
    have hav1 := hav.unch hu1 hb1
    wp_seqs
    refine wp_idx_store (ty := tulong) (chunk := .Mint64) hav1 hN (hV m1 hS1) rfl rfl rfl (tv sparse.id.i) k
      hk hi1 rfl _ tulong rfl _ _ (by rw [Exec.evalExpr, temps_gso _ _ (by decide)]; exact hnd) rfl rfl ?_
    intro m2 hv2 hu2 _ hg2
    have hS2 : SgAt m2 bsg vals := hS1.unch hu2 (fun h => hb2 h)
    have ha2 := ha1'.unch hu2 (Ne.symm hb1)
    wp_seqs
    refine wp_setE (v := .Vlong (lr (((ds.take k).sum + ds[k]! : Nat) : Int))) ?_ ?_
    · rw [Exec.evalExpr, Exec.evalExpr, temps_gso _ _ (by decide), hnd, Exec.evalExpr,
        eval_idx ha2 hN (hD m2 hS2) rfl rfl rfl (tv sparse.id.i) k hk hi1 rfl]
      simp only [ints, prefixArr_get hk, if_pos (Nat.lt_succ_self k), typeof, cop]
      rw [cast_int_long_ir ⟨by omega, by omega⟩, show ((ds[k]! : Nat) : Int) = ((ds[k]! : Nat) : Int) from rfl,
        lr_add]
    wp_seqs
    have hrk : Reads W o (t ++ rdTr (W (o + k)))
        ((ds.take (k + 1)).map (fun c : Nat => (c : Int))) :=
      hr.snoc_map (by omega) hsk (signed_lr (by omega) (by omega))
    refine ⟨by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi, by omega,
      temps_gss _ _ _, ?_, ha2, ?_, hS2, ?_, ?_, ?_, ?_⟩
    · simpa using hrk
    · refine hv2.congr fun j hj => ?_
      simp only [upd, sumsArr]
      split
      · rename_i h; subst h; simp [Val.load_result]
      · rename_i h
        by_cases hjk : j < k
        · simp [hjk, show j < k + 1 by omega]
        · simp [hjk, show ¬ j < k + 1 by omega]
    · exact hu.trans ((hu1.mono fun z hz => .inr hz).trans (hu2.mono fun z hz => .inl hz))
    · rw [temps_gso _ _ (by decide), temps_gss, sum_take_succ (by omega)]
    · intro x h1 h2 h3
      rw [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, ho x h1 h2 h3]
    · exact fun z hz => hg2 _ (hg1 _ (hgr _ hz))
  · rintro t le' m' ⟨-, -, hr, had, hav, hS', hu, hnd, ho, hgr⟩
    rw [List.take_of_length_le (by omega)] at hr hnd
    exact hQ t le' m' hr had hav hS' hu hgr hnd ho

end NautyVerified.Proofs.SparseHarness
