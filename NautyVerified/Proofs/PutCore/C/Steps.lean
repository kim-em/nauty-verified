import NautyVerified.Proofs.PutCore.C.Ops
import NautyVerified.Proofs.PutCore.C.Buf
import NautyVerified.Proofs.RefineCells.Base

/-!
# The steps of `nv_put_core`, in Clight

The evaluation of `nv_put_core`'s expressions on its temporaries. `Tmp I le P ba oa bb ob`:
the parameters `a`, `n`, `j`, `pos`, `buf`. `eval_w`: `(unsigned long)(long)a[j + k]` is
`a[j+k]`; `eval_arith`: the arithmetic leaves the word `cv x` in `v` and `8 * zc x` in `z8`.
-/

namespace NautyVerified.Proofs.PutCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Events CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.PutCore (Par Dom Small)
open NautyVerified.Proofs.RefineCells (base)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls} {ge : genv}

/-! ## Statement helpers -/

theorem after_E0' (Q : Post) : Q.after E0 = Q := by cases Q; rfl

theorem wp_sk {f : function} {s : statement} {Q : Post} {e le m}
    (h : Wp xi ge f s Q e le m) : Wp xi ge f (Set.sk s) Q e le m := by
  apply wp_seq; apply wp_skip; simp only [seqPost, after_E0']; exact h

theorem wp_sset {f : function} {x : ident} {a : expr} {rest : statement} {Q : Post} {e le m}
    {v : val} (hv : Exec.evalExpr ge e le m a = some v)
    (h : Wp xi ge f rest Q e (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (Set.sk (.Sset x a)) rest) Q e le m := by
  apply wp_seq; apply wp_sk; apply wp_set hv; simp only [seqPost, after_E0']; exact h

theorem wp_sset1 {f : function} {x : ident} {a : expr} {Q : Post} {e le m}
    {v : val} (hv : Exec.evalExpr ge e le m a = some v)
    (h : Q.normal E0 e (PTree.set x v le) m) :
    Wp xi ge f (Set.sk (.Sset x a)) Q e le m := by
  apply wp_sk; exact wp_set hv h

/-! ## Values -/

theorem lr_small {x : Int} (h : Small x) : lr x = ln x.toNat := by
  show lr x = lr ((x.toNat : Nat) : Int); rw [Int.toNat_of_nonneg h.1]

theorem ltu_9999 {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    Lib.Integers.Int64.ltu (lr 9999) (lr x) = !decide (Small x) := by
  rw [bv64_ltu, bv64_repr, bv64_repr, intOfZ_zOfInt, intOfZ_zOfInt]
  simp only [BitVec.toNat_ofInt]
  by_cases hs : Small x
  · have hs' := hs
    obtain ⟨a, b⟩ := hs'
    rw [decide_eq_true hs]
    simp only [Bool.not_true, decide_eq_false_iff_not]
    omega
  · rw [decide_eq_false hs]
    have : x < 0 ∨ 9999 < x := by
      unfold Small at hs; omega
    simp only [Bool.not_false, decide_eq_true_eq]
    omega

/-- `o + sz * c` as a pointer offset, when it fits. -/
theorem addr_ln {o : ptrofs} {sz c : Nat} (hs : 0 < sz) (h : base o + sz * c < 2 ^ 64) :
    Ptrofs.unsigned (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr (zOfInt sz)) (Ptrofs.of_int64 (ln c)))) =
      zOfInt (base o + sz * c) := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, intOfZ_zOfInt]
  simp only [bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_ln, intOfZ_zOfInt, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have h0 : ((bvp o).toNat : Int) = base o := by simp [base]
  have hb := (bvp o).isLt
  rw [← h0] at h
  have hc0 : c ≤ sz * c := Nat.le_mul_of_pos_left c hs
  have hsc : sz ≤ sz * c ∨ c = 0 := by
    rcases Nat.eq_zero_or_pos c with h | h
    · exact .inr h
    · exact .inl (Nat.le_mul_of_pos_right sz h)
  have hc : c < 2 ^ 64 := by omega
  have e1 : ((sz : Int) % ((2 ^ 64 : Nat) : Int)).toNat = sz % 2 ^ 64 := by omega
  rw [e1, Nat.mod_eq_of_lt hc]
  rcases hsc with hsc | rfl
  · rw [Nat.mod_eq_of_lt (show sz < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show sz * c < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (bvp o).toNat + sz * c < 2 ^ 64 by omega)]
    push_cast; omega
  · simp; omega

/-- The parameters of `nv_put_core`. -/
structure Tmp (I : Ids) (le : temp_env) (P : Par) (ba : block) (oa : ptrofs) (bb : block)
    (ob : ptrofs) : Prop where
  a : PTree.get id.a le = some (.Vptr ba oa)
  n : PTree.get id.n le = some (.Vlong (ln P.n))
  j : PTree.get id.j le = some (.Vlong (ln P.j))
  pos : PTree.get id.pos le = some (.Vlong (ln P.pos))
  buf : PTree.get I.buf le = some (.Vptr bb ob)

theorem sizeof_tint (ce : composite_env) : sizeof ce tint = zOfInt 4 := rfl
theorem sizeof_tuchar (ce : composite_env) : sizeof ce tuchar = zOfInt 1 := rfl

/-- `(unsigned long)(long)a[j + k]`. -/
theorem eval_w {I : Ids} {le : temp_env} {m : mem} {P : Par} {ba : block} {oa : ptrofs} {bb : block}
    {ob : ptrofs} (T : Tmp I le P ba oa bb ob) {k : Nat} (hk : PTree.get id.k le = some (.Vlong (ln k)))
    (hfit : base oa + 4 * (P.j + k) < 2 ^ 64)
    (hl : Mem.load .Mint32 m ba (zOfInt (base oa + 4 * (P.j + k : Nat))) =
      some (.Vint (ir (P.a (P.j + k)))))
    (hx : InInt (P.a (P.j + k))) :
    Exec.evalExpr ge empty_env le m (.Ecast (.Ecast (.Ederef (.Ebinop .Oadd (.Etempvar id.a (tptr tint))
      (.Ebinop .Oadd (tl id.j) (tl id.k) tlong) (tptr tint)) tint) tlong) tulong) =
      some (.Vlong (lr (P.a (P.j + k)))) := by
  have ha := addr_ln (o := oa) (sz := 4) (c := P.j + k) (by decide) (by push_cast; omega)
  simp only [Int.cast_ofNat_Int] at ha
  simp only [Exec.evalExpr, T.a, T.j, hk, typeof, add_ss, addN, add_ps, sizeof_tint,
    ha, Exec.derefLoc, Cfrontend.Ctypes.access_mode, Mem.loadv, hl,
    Int.cast_ofNat_Int, cast_is, cast_int_long_ir hx, cast_su]

/-! ## Constants -/

theorem shK {c : Nat} (hc : c < 64) :
    Lib.Integers.Int.ltu (ir (c : Int)) Lib.Integers.Int64.iwordsize' = true ∧
      Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir (c : Int))) = ln c := by
  have hu : Lib.Integers.Int.unsigned (ir (c : Int)) = zOfInt c := by
    apply intOfZ_injective
    rw [intOfZ_Int_unsigned, toNat_ir (by omega) (by omega), intOfZ_zOfInt]; simp
  refine ⟨?_, by rw [hu]⟩
  rw [show Lib.Integers.Int64.iwordsize' = ir 64 from rfl]
  rw [bv32_ltu, toNat_ir (by omega) (by omega), toNat_ir (by omega) (by omega)]
  simp; omega

theorem iws : Lib.Integers.Int64.iwordsize = ln 64 := rfl

theorem kL (c : Nat) : Lib.Integers.Int64.repr (zOfInt (c : Int)) = ln c := rfl

theorem k5243 : Lib.Integers.Int64.repr (zOfInt 5243) = ln 5243 := rfl
theorem k6553600 : Lib.Integers.Int64.repr (zOfInt 6553600) = ln 6553600 := rfl
theorem k103 : Lib.Integers.Int64.repr (zOfInt 103) = ln 103 := rfl
theorem k983055 : Lib.Integers.Int64.repr (zOfInt 983055) = ln 983055 := rfl
theorem k2560 : Lib.Integers.Int64.repr (zOfInt 2560) = ln 2560 := rfl
theorem k1000 : Lib.Integers.Int64.repr (zOfInt 1000) = ln 1000 := rfl
theorem k100 : Lib.Integers.Int64.repr (zOfInt 100) = ln 100 := rfl
theorem k10 : Lib.Integers.Int64.repr (zOfInt 10) = ln 10 := rfl
theorem k43758137392 : Lib.Integers.Int64.repr (zOfInt 43758137392) = ln 43758137392 := rfl
theorem k9999 : Lib.Integers.Int64.repr (zOfInt 9999) = ln 9999 := rfl

theorem ofBool_ir (b : Bool) : Val.of_bool b = .Vint (ir (if b then 1 else 0)) := by
  cases b <;> rfl

theorem sh19 : Lib.Integers.Int.ltu (ir 19) Lib.Integers.Int64.iwordsize' = true ∧
    Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 19)) = ln 19 := shK (c := 19) (by decide)
theorem sh16 : Lib.Integers.Int.ltu (ir 16) Lib.Integers.Int64.iwordsize' = true ∧
    Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 16)) = ln 16 := shK (c := 16) (by decide)
theorem sh10 : Lib.Integers.Int.ltu (ir 10) Lib.Integers.Int64.iwordsize' = true ∧
    Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 10)) = ln 10 := shK (c := 10) (by decide)
theorem sh8 : Lib.Integers.Int.ltu (ir 8) Lib.Integers.Int64.iwordsize' = true ∧
    Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 8)) = ln 8 := shK (c := 8) (by decide)
theorem sh32 : Lib.Integers.Int.ltu (ir 32) Lib.Integers.Int64.iwordsize' = true ∧
    Lib.Integers.Int64.repr (Lib.Integers.Int.unsigned (ir 32)) = ln 32 := shK (c := 32) (by decide)

/-- The facts `cv_ok` checks for `x`. -/
theorem ok_facts {X : Nat} (hX : X < 10000) :
    (∀ b < 8, PutCore.cv X / 256 ^ b % 256 = (PutCore.word X).getD b 0) ∧
    (PutCore.text X).length = 5 - PutCore.zc X ∧ (PutCore.word X).length = 8 ∧
    PutCore.chi X * 6553600 ≤ X * 65536 + PutCore.chi X ∧
    PutCore.ct X * 2560 ≤ PutCore.cm X * 256 + PutCore.ct X ∧
    PutCore.cd X + 43758137392 < 2 ^ 40 ∧ X * 65536 + PutCore.chi X < 2 ^ 40 ∧
    PutCore.cm X * 256 + PutCore.ct X < 2 ^ 40 ∧ PutCore.chi X * 6553600 < 2 ^ 40 ∧
    PutCore.ct X * 2560 < 2 ^ 40 ∧ PutCore.cm X * 103 < 2 ^ 40 := by
  have h := PutCore.okAt_of hX
  simp only [PutCore.okAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq, ge_iff_le] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem zc_le (X : Nat) : PutCore.zc X ≤ 3 := by
  unfold PutCore.zc; split <;> split <;> split <;> omega

theorem eval_z8 (X : Nat) : Lib.Integers.Int.mul (ir 8) (Lib.Integers.Int.add (Lib.Integers.Int.add
    (ir (if decide (X < 1000) = true then 1 else 0)) (ir (if decide (X < 100) = true then 1 else 0)))
    (ir (if decide (X < 10) = true then 1 else 0))) = ir ((8 * PutCore.zc X : Nat) : Int) := by
  rw [ir_add, ir_add, ir_mul]
  congr 1
  unfold PutCore.zc
  by_cases a : X < 1000 <;> by_cases b : X < 100 <;> by_cases c : X < 10 <;> simp [a, b, c]

theorem lt64 {a : Nat} (h : a < 2 ^ 40) : a < 2 ^ 64 :=
  Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))

/-- The arithmetic from `w = x` to the word `v = cv x` and `z8 = 8 * zc x`. -/
theorem wp_arith (I : Ids) (hI : I = denseIds ∨ I = sparseIds) {f : function} {Q : Post}
    {le : temp_env} {m : mem} {X : Nat} (hX : X < 10000) (hw : PTree.get id.w le = some (.Vlong (ln X)))
    {rest : statement}
    (h : ∀ le', PTree.get id.v le' = some (.Vlong (ln (PutCore.cv X))) →
      PTree.get I.z8 le' = some (.Vlong (ln (8 * PutCore.zc X))) →
      (∀ x, x ≠ I.hi → x ≠ id.m → x ≠ id.t → x ≠ id.v → x ≠ I.z8 → PTree.get x le' = PTree.get x le) →
      Wp xi ge f rest Q empty_env le' m) :
    Wp xi ge f (arith I rest) Q empty_env le m := by
  have hz := zc_le X
  have b1 : X * 5243 < 2 ^ 64 := by omega
  have b2 : X < 2 ^ 64 := by omega
  have b3 : 8 * PutCore.zc X < 64 := by omega
  have b4 : 8 * PutCore.zc X < 2 ^ 64 := by omega
  obtain ⟨-, -, -, f4, f5, f6, -, -, -, -, f11⟩ := ok_facts hX
  have b5 : PutCore.cm X * 103 / 2 ^ 10 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (lt64 f11)
  rcases hI with rfl | rfl <;> (
  refine wp_sset (v := .Vlong (ln (PutCore.chi X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, hw, typeof, Exec.mul_ll, k5243, mulN,
      Exec.shr_li, sh19.1, sh19.2, ite_true]
    rw [shruN b1 (by decide)]; simp only [PutCore.chi]
  refine wp_sset (v := .Vlong (ln (PutCore.cm X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hw, typeof,
      Exec.mul_ll, Exec.shl_li, sh16.1, sh16.2, ite_true, shlN X 16 (by decide), Exec.add_ll, addN,
      k6553600, mulN, sub_uu, Nat.reducePow]
    rw [subN f4]; rfl
  refine wp_sset (v := .Vlong (ln (PutCore.ct X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, typeof, Exec.mul_ll,
      k103, mulN, Exec.shr_li, sh10.1, sh10.2, ite_true, Exec.and_ll, k983055]
    rw [shruN (lt64 f11) (by decide), andN b5 (by decide)]
    simp only [Nat.reducePow]; rfl
  refine wp_sset (v := .Vlong (ln (PutCore.cd X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, typeof, Exec.mul_ll,
      Exec.shl_li, sh8.1, sh8.2, ite_true, shlN _ 8 (by decide), Exec.add_ll, addN, k2560, mulN, sub_uu,
      Nat.reducePow]
    rw [subN f5]; rfl
  refine wp_sset (v := .Vlong (ln (8 * PutCore.zc X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, hw, typeof, k1000,
      k100, k10, Exec.lt_ll, ltuN b2 (show 1000 < 2 ^ 64 by decide), ltuN b2 (show 100 < 2 ^ 64 by decide),
      ltuN b2 (show 10 < 2 ^ 64 by decide), ofBool_ir, Exec.add_ii, Exec.mul_ii, eval_z8, cast_is]
    rw [castN (by omega)]
  refine wp_sset (v := .Vlong (ln (PutCore.cv X))) ?_ ?_
  · simp (config := {decide := true}) only [Exec.evalExpr, temps_gso, temps_gss, typeof,
      k43758137392, Exec.add_ll, addN, shr_us, iws, ltuN b4 (show 64 < 2 ^ 64 by decide), b3,
      decide_true, ite_true]
    rw [shruN (lt64 f6) b3]; rfl
  refine h _ (by simp only [temps_gss])
    (by simp (config := {decide := true}) only [temps_gss, temps_gso]) ?_
  intro x h1 h2 h3 h4 h5
  simp only [temps_gso _ _ h1, temps_gso _ _ h2, temps_gso _ _ h3, temps_gso _ _ h4, temps_gso _ _ h5])

end NautyVerified.Proofs.PutCore
