import NautyVerified.Proofs.RefineCore.C.Loads
import NautyVerified.Proofs.Refine.Fn
import NautyVerified.Proofs.Alloc.Dyn3We
import NautyVerified.Logic.ForC

/-!
# The wrapper `refine` from `refine_core`'s specification

`refine` (`Refine/Syntax.lean`, `body`) allocates the work arrays with its three `DYNALLOC1`s,
zeroes the 41 scratch words of its local `struct nv_ref nv_ref_arg` from `save` on
(`zeroSave`), stores the twelve fields (`refArgs`), calls `refine_core(&nv_ref_arg)` and
stores the result in `*code` (`coreCall`); the local is freed on return.

`refine_satisfies_of (hC : RefineCoreSat xi) : RefineSat xi`: `refine` meets `refineSpec`
on every location, given that `refine_core` meets `refineCoreSpec`.

The allocation sizes `n`, `m` and `2n+2` give `refine_core`'s capacity bounds `M ≤ capS` and
`2n+2 ≤ capB` (`CorePre.capS`, `CorePre.capB`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.Proofs.Set (sk pv)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-! ## The local `nv_ref_arg` -/

/-- `refine`'s environment: `nv_ref_arg` at block `bR`. -/
abbrev rEnv (bR : block) : env := PTree.set dense.id.«nv_ref_arg» (bR, refTy) empty_env

-- `nv_ref_arg` names no global.
kernel_rfl find_nvRefArg : Genv.find_symbol ge.genv_genv dense.id.«nv_ref_arg» = none

kernel_rfl refine_vars : dense.fn.refine.fn_vars = [(dense.id.«nv_ref_arg», refTy)]

kernel_rfl sizeof_refTy : Cfrontend.Ctypes.sizeof ge.genv_cenv refTy = zOfInt 416

kernel_rfl fieldR_workset : ∀ b o, Exec.lvalOfField ge refTy dense.id.«workset» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 48)), .Full)
kernel_rfl fieldR_bucket : ∀ b o, Exec.lvalOfField ge refTy dense.id.«bucket» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 56)), .Full)
kernel_rfl fieldR_workperm : ∀ b o, Exec.lvalOfField ge refTy dense.id.«workperm» (.Vptr b o) =
  some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 64)), .Full)

theorem noShadow_rEnv {bR : block} : Alloc.NoShadow (rEnv bR) := by
  intro i b hb
  by_cases h : i = dense.id.«nv_ref_arg»
  · subst h; rw [find_nvRefArg] at hb; cases hb
  · exact (PTree.gso _ _ h).trans rfl

theorem eval_refArg {bR : block} {le : temp_env} {m : mem} :
    Exec.evalExpr ge (rEnv bR) le m refArg = some (.Vptr bR Ptrofs.zero) := by
  simp [Exec.evalExpr, Exec.lvalOfVar, rEnv, PTree.gss, Exec.derefLoc,
    show Cfrontend.Ctypes.access_mode refTy = .By_copy from rfl]

theorem lval_refArg {bR : block} {le : temp_env} {m : mem} :
    Exec.evalLvalue ge (rEnv bR) le m refArg = some (bR, Ptrofs.zero, .Full) := by
  simp [Exec.evalLvalue, Exec.lvalOfVar, rEnv, PTree.gss]

/-- `zp = nv_ref_arg.save`'s value. -/
abbrev zpOfs : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))

theorem unsigned_zpOfs : intOfZ (Ptrofs.unsigned zpOfs) = 88 := by decide

kernel_rfl eval_save' : ∀ (bR : block) (le : temp_env) (m : mem),
    Exec.evalExpr ge (rEnv bR) le m (.Efield refArg dense.id.«save» (tarray tlong 16)) =
      some (.Vptr bR zpOfs)

theorem eval_save {bR : block} {le : temp_env} {m : mem} :
    Exec.evalExpr ge (rEnv bR) le m (.Efield refArg dense.id.«save» (tarray tlong 16)) =
      some (.Vptr bR zpOfs) := eval_save' bR le m

/-- A fresh `nv_ref_arg`: all 52 words writable. -/
theorem structOk_alloc {m m' : mem} {bR : block}
    (h : Mem.alloc m (zOfInt 0) (zOfInt 416) = (m', bR)) : StructOk bR Ptrofs.zero 52 m' := by
  intro i hi
  rw [unsigned_zero', Int.zero_add]
  refine ⟨fun o ho => Mem.perm_implies _ _ _ _ _ _ (Mem.perm_alloc_2 _ _ _ _ _ h _ _ ⟨?_, ?_⟩)
    (.perm_F_any _), ⟨zOfInt (i : Int), ?_⟩⟩
  · have := ho.1; change intOfZ _ ≤ intOfZ _ at this ⊢
    simp only [intOfZ_zOfInt] at this ⊢; omega
  · have := ho.2; change intOfZ _ < intOfZ (ZArith.BinInt.Z.add _ _) at this
    change intOfZ _ < intOfZ _
    simp only [intOfZ_add, intOfZ_zOfInt] at this ⊢
    have : intOfZ (size_chunk .Mint64) = 8 := rfl
    omega
  · apply intOfZ_injective
    simp only [intOfZ_mul, intOfZ_zOfInt]
    have : intOfZ (align_chunk .Mint64) = 8 := rfl
    rw [this]; push_cast; omega

/-! ## `for (zi = 0; zi < 41; ++zi) zp[zi] = 0;` -/

/-- The first `k` scratch words hold zero bytes. -/
def ScratchZ (m : mem) (bR : block) (k : Nat) : Prop :=
  ∀ i < k, Mem.loadbytes m bR (zOfInt (88 + 8 * i : Nat)) (zOfInt 8) =
    some (encode_val .Mint64 (.Vlong Int64.zero))

theorem ScratchZ.store {m m' : mem} {bR : block} {k : Nat} {c : memory_chunk} {o : Nat} {v : val}
    (h : ScratchZ m bR k) (hst : Mem.store c m bR (zOfInt o) v = some m')
    (ho : (o : Int) + intOfZ (size_chunk c) ≤ 88) : ScratchZ m' bR k := by
  intro i hi
  rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inr ?_)))]
  · exact h i hi
  · change intOfZ _ ≤ intOfZ _
    simp only [intOfZ_add, intOfZ_zOfInt]
    omega

theorem scratchZero_of {m : mem} {bR : block} (h : ScratchZ m bR 41)
    (hs : StructOk bR Ptrofs.zero 52 m) : ScratchZero m bR := by
  intro i hi
  refine ⟨h i hi, ?_⟩
  have := hs (11 + i) (by omega)
  rw [unsigned_zero', Int.zero_add] at this
  rwa [show ((8 * (11 + i) : Nat) : Int) = ((88 + 8 * i : Nat) : Int) by push_cast; omega] at this

theorem cast_zeroLong {m : mem} :
    Cfrontend.Cop.sem_cast (.Vint (Lib.Integers.Int.repr (zOfInt 0))) tint tlong m =
      some (.Vlong Int64.zero) := rfl

theorem wp_zeroSave {f : function} {Q : Post} {bR : block} {le : temp_env} {m : mem}
    (hzp : PTree.get dense.id.«zp» le = some (.Vptr bR zpOfs))
    (hs : StructOk bR Ptrofs.zero 52 m)
    (hQ : ∀ le' m', ScratchZ m' bR 41 → StructOk bR Ptrofs.zero 52 m' → Unch m m' (· = bR) →
      Alloc.KeepA m m' → (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 (rEnv bR) le' m') :
    Wp xi ge f zeroSave Q (rEnv bR) le m := by
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k ≤ 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZ m' bR k ∧ StructOk bR Ptrofs.zero 52 m' ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m' ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k < 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZ m' bR (k + 1) ∧ StructOk bR Ptrofs.zero 52 m' ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m' ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)
  refine wp_forLoopC (Inv := Inv) (Mid := Mid) dense.id.«zi» _ rfl _ 41 (by decide) ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, -⟩
    refine ⟨hk, hi, ?_⟩
    simp only [Exec.evalExpr, tv, hi, typeof, cop]
    rw [show Lib.Integers.Int.repr (zOfInt 41) = ir ((41 : Nat) : Int) from rfl,
      ir_lt (a := (k : Int)) (b := ((41 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [Int.ofNat_lt]
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      fun i hi => absurd hi (Nat.not_lt_zero _), hs, Unch.refl _ _, Alloc.KeepA.refl _, fun _ h => h⟩
  · rintro k le' m' hk ⟨-, hi, ho, hz, hs', hu, hka, hvv⟩
    have hzp' : PTree.get dense.id.«zp» le' = some (.Vptr bR zpOfs) := by
      rw [ho _ (by decide)]; exact hzp
    have hacc : Mem.valid_access m' .Mint64 bR (zOfInt ((88 + 8 * k : Nat) : Int)) .Writable := by
      have := hs' (11 + k) (by omega)
      rw [unsigned_zero', Int.zero_add] at this
      rwa [show ((8 * (11 + k) : Nat) : Int) = ((88 + 8 * k : Nat) : Int) by push_cast; omega] at this
    obtain ⟨m'', hst⟩ := Mem.valid_access_store m' .Mint64 bR _ (.Vlong Int64.zero) hacc
    have hadr : Ptrofs.unsigned (Ptrofs.add zpOfs (Ptrofs.mul (Ptrofs.repr
        (Cfrontend.Ctypes.sizeof ge.genv_cenv tlong)) (Ptrofs.of_ints (ir k)))) =
        zOfInt ((88 + 8 * k : Nat) : Int) := by
      rw [addr_elem zpOfs (Cfrontend.Ctypes.sizeof ge.genv_cenv tlong) .Mint64 rfl unsigned_zpOfs (i := k) (by omega)
        (by have : csize .Mint64 = 8 := rfl; rw [this]; omega)]
      simp only [elemOfs, show csize .Mint64 = 8 from rfl]
      congr 1
    wp_step; wp_step
    apply wp_assign_eval
    simp only [Exec.evalLvalue, Exec.evalExpr, hzp', tv, hi, typeof, cop, ci, Exec.assignLoc,
      Cfrontend.Ctypes.access_mode, Mem.storev, cast_zeroLong]
    rw [hadr, hst]
    refine ⟨True.intro, hk, hi, ho, fun i hi' => ?_, fun i hi' => Mem.store_valid_access_1 _ _ _ _ _ _ hst _ _ _ _ (hs' i hi'),
      hu.trans (Unch.store hst rfl), hka.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega)),
      fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ (hvv z hz)⟩
    by_cases hik : i < k
    · rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inl ?_)))]
      · exact hz i hik
      · change intOfZ _ ≤ intOfZ _
        simp only [intOfZ_add, intOfZ_zOfInt]
        omega
    · obtain rfl : i = k := by omega
      have := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      exact this
  · rintro k le' m' ⟨hk, hi, ho, rest⟩
    exact ⟨hi, hk, temps_gss _ _ _, fun x hx => by rw [temps_gso _ _ hx, ho x hx], rest⟩
  · rintro le' m' ⟨-, -, ho, hz, hs', hu, hka, hvv⟩
    exact hQ le' m' hz hs' hu hka ho hvv

/-! ## The twelve field stores -/

/-- `nv_ref_arg.fld = rhs;`, then `rest`: a store at offset `k < 88` keeps the zero scratch. -/
theorem wp_setR {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement} {bR : block}
    {fs : List (Nat × memory_chunk × val)} {fld : ident} {ty : Cfrontend.Ctypes.type} {rhs : expr}
    {k : Nat} {c : memory_chunk} {v : val} (i : Nat)
    (hF : FieldsAtB bR Ptrofs.zero m fs) (hZ : ScratchZ m bR 41) (hS : StructOk bR Ptrofs.zero 52 m)
    (hl : ∀ b o, Exec.lvalOfField ge refTy fld (.Vptr b o) =
      some (b, Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat k)), .Full))
    (hmode : Cfrontend.Ctypes.access_mode ty = .By_value c)
    (hv : Exec.evalExpr ge (rEnv bR) le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v (typeof rhs) ty m = some v)
    (hlr : Val.load_result c v = v)
    (hi : i < 11) (hlo : 8 * i ≤ k) (hhi : k + size_chunk_nat c ≤ 8 * i + 8)
    (hal : (intOfZ (align_chunk c)) ∣ (k : Int)) (hd : fs.all (FieldApart k c) = true)
    (hQ : ∀ m', FieldsAtB bR Ptrofs.zero m' ((k, c, v) :: fs) → ScratchZ m' bR 41 →
      StructOk bR Ptrofs.zero 52 m' → Unch m m' (· = bR) → Alloc.KeepA m m' →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Wp xi ge f rest Q (rEnv bR) le m') :
    Wp xi ge f (.Ssequence (sk (.Sassign (.Efield refArg fld ty) rhs)) rest) Q (rEnv bR) le m := by
  have hacc := hS.access (i := i) (k := k) (c := c) (by omega) hlo hhi hal
  obtain ⟨m', hst⟩ := Mem.valid_access_store m c bR _ v hacc
  have e1 : intOfZ (size_chunk c) = (size_chunk_nat c : Int) := by cases c <;> rfl
  have hko : intOfZ (Ptrofs.unsigned Ptrofs.zero) + k < 2 ^ 64 := by have := unsigned_zero'; omega
  have hst0 : Mem.store c m bR (zOfInt (k : Int)) v = some m' := by
    rw [unsigned_zero', Int.zero_add] at hst; exact hst
  wp_step; wp_step; wp_step
  apply wp_assign_eval
  rw [Exec.evalLvalue, eval_refArg]
  have e2 : typeof (expr.Efield refArg fld ty) = ty := rfl
  simp only [show typeof refArg = refTy from rfl, hl, hv]
  rw [e2, hcast]
  simp only [Exec.assignLoc, hmode, Mem.storev, unsigned_addK hko, hst]
  simp only [seqPost, Post.after, E0_append]
  exact hQ m' (hF.store hst hlr hd) (hZ.store hst0 (by omega)) (hS.store hst)
    (Unch.store hst rfl) (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; have := unsigned_zero'; omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)

theorem eval_rG {bR : block} {le : temp_env} {m : mem} {g : ident} {t : Cfrontend.Ctypes.type} {bg b : block}
    (hg : Genv.find_symbol ge.genv_genv g = some bg) (hgn : g ≠ dense.id.«nv_ref_arg»)
    (ht : Cfrontend.Ctypes.access_mode t = .By_value .Mint64)
    (hp : Mem.load .Mint64 m bg (zOfInt 0) = some (.Vptr b Ptrofs.zero)) :
    Exec.evalExpr ge (rEnv bR) le m (.Evar g t) = some (.Vptr b Ptrofs.zero) := by
  have : PTree.get g (rEnv bR) = none := (PTree.gso _ _ hgn).trans rfl
  simp only [Exec.evalExpr, Exec.lvalOfVar, this, hg, Exec.derefLoc, ht,
    Mem.loadv, show Ptrofs.unsigned Ptrofs.zero = zOfInt 0 from rfl, hp]

theorem FieldsAtB.at0 {m : mem} {bR : block} {fs : List (Nat × memory_chunk × val)}
    (h : FieldsAtB bR Ptrofs.zero m fs) {k : Nat} {c : memory_chunk} {v : val} (hx : (k, c, v) ∈ fs) :
    Mem.load c m bR (zOfInt (k : Int)) = some v := by
  have := h _ hx
  rwa [unsigned_zero', Int.zero_add] at this

theorem fieldsR_of {m : mem} {bR : block} {n : Nat} {L : Loc}
    (h : FieldsAtB bR Ptrofs.zero m
      [(80, .Mint32, .Vint (ir n)), (76, .Mint32, .Vint (ir L.M)), (72, .Mint32, .Vint (ir L.level)),
       (64, .Mint64, .Vptr L.bW Ptrofs.zero), (56, .Mint64, .Vptr L.bB Ptrofs.zero),
       (48, .Mint64, .Vptr L.bS Ptrofs.zero), (40, .Mint64, .Vptr L.ba L.aofs),
       (32, .Mint64, .Vptr L.bc L.cofs), (24, .Mint64, .Vptr L.bn L.nofs),
       (16, .Mint64, .Vptr L.bp L.pofs), (8, .Mint64, .Vptr L.bl L.lofs),
       (0, .Mint64, .Vptr L.bg L.gofs)]) : FieldsR m bR L n :=
  ⟨h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true]),
   h.at0 (by simp only [List.mem_cons, true_or, or_true])⟩

/-- `refArgs`: the twelve stores into `nv_ref_arg`. -/
theorem wp_refArgs {f : function} {Q : Post} {le : temp_env} {m : mem} {rest : statement} {bR : block}
    {n : Nat} {L : Loc}
    (hg : PTree.get dense.id.«g» le = some (.Vptr L.bg L.gofs))
    (hlab : PTree.get dense.id.«lab» le = some (.Vptr L.bl L.lofs))
    (hptn : PTree.get dense.id.«ptn» le = some (.Vptr L.bp L.pofs))
    (hnc : PTree.get dense.id.«numcells» le = some (.Vptr L.bn L.nofs))
    (hcnt : PTree.get dense.id.«count» le = some (.Vptr L.bc L.cofs))
    (hact : PTree.get dense.id.«active» le = some (.Vptr L.ba L.aofs))
    (hlv : PTree.get dense.id.«level» le = some (.Vint (ir L.level)))
    (hM : PTree.get dense.id.«m» le = some (.Vint (ir L.M)))
    (hn : PTree.get dense.id.«n» le = some (.Vint (ir n)))
    (hpS : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphWorkset (zOfInt 0) = some (.Vptr L.bS Ptrofs.zero))
    (hpB : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphBucket (zOfInt 0) = some (.Vptr L.bB Ptrofs.zero))
    (hpW : ∀ m', Unch m m' (· = bR) →
      Mem.load .Mint64 m' Block.naugraphWorkperm (zOfInt 0) = some (.Vptr L.bW Ptrofs.zero))
    (hZ : ScratchZ m bR 41) (hS : StructOk bR Ptrofs.zero 52 m)
    (hQ : ∀ m', FieldsR m' bR L n → ScratchZ m' bR 41 → StructOk bR Ptrofs.zero 52 m' →
      Unch m m' (· = bR) → Alloc.KeepA m m' → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Wp xi ge f rest Q (rEnv bR) le m') :
    Wp xi ge f (refArgs rest) Q (rEnv bR) le m := by
  have hm0 : Unch m m (· = bR) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAtB bR Ptrofs.zero m [] := fun _ h => absurd h (List.not_mem_nil)
  refine wp_setR 0 hf0 hZ hS fieldR_g rfl (by simp only [Exec.evalExpr]; exact hg) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m1 hf1 hz1 hs1 hu1 hk1 hv1
  refine wp_setR 1 hf1 hz1 hs1 fieldR_lab rfl (by simp only [Exec.evalExpr, pi]; exact hlab) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m2 hf2 hz2 hs2 hu2 hk2 hv2
  refine wp_setR 2 hf2 hz2 hs2 fieldR_ptn rfl (by simp only [Exec.evalExpr, pi]; exact hptn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m3 hf3 hz3 hs3 hu3 hk3 hv3
  refine wp_setR 3 hf3 hz3 hs3 fieldR_numcells rfl (by simp only [Exec.evalExpr, pi]; exact hnc) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m4 hf4 hz4 hs4 hu4 hk4 hv4
  refine wp_setR 4 hf4 hz4 hs4 fieldR_count rfl (by simp only [Exec.evalExpr, pi]; exact hcnt) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m5 hf5 hz5 hs5 hu5 hk5 hv5
  refine wp_setR 5 hf5 hz5 hs5 fieldR_active rfl (by simp only [Exec.evalExpr, pv]; exact hact) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m6 hf6 hz6 hs6 hu6 hk6 hv6
  have u6 : Unch m m6 (· = bR) := ((((hu1.trans hu2).trans hu3).trans hu4).trans hu5).trans hu6
  refine wp_setR 6 hf6 hz6 hs6 fieldR_workset rfl
    (eval_rG find_naugraphWorkset (by decide) rfl (hpS _ u6)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m7 hf7 hz7 hs7 hu7 hk7 hv7
  refine wp_setR 7 hf7 hz7 hs7 fieldR_bucket rfl
    (eval_rG find_naugraphBucket (by decide) rfl (hpB _ (u6.trans hu7))) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m8 hf8 hz8 hs8 hu8 hk8 hv8
  refine wp_setR 8 hf8 hz8 hs8 fieldR_workperm rfl
    (eval_rG find_naugraphWorkperm (by decide) rfl (hpW _ ((u6.trans hu7).trans hu8))) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m9 hf9 hz9 hs9 hu9 hk9 hv9
  refine wp_setR 9 hf9 hz9 hs9 fieldR_level rfl (by simp only [Exec.evalExpr, tv]; exact hlv) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m10 hf10 hz10 hs10 hu10 hk10 hv10
  refine wp_setR 9 hf10 hz10 hs10 fieldR_m rfl (by simp only [Exec.evalExpr, tv]; exact hM) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m11 hf11 hz11 hs11 hu11 hk11 hv11
  refine wp_setR 10 hf11 hz11 hs11 fieldR_n rfl (by simp only [Exec.evalExpr, tv]; exact hn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_
  intro m12 hf12 hz12 hs12 hu12 hk12 hv12
  exact hQ m12 (fieldsR_of hf12) hz12 hs12
    ((((((u6.trans hu7).trans hu8).trans hu9).trans hu10).trans hu11).trans hu12)
    (((((((((((hk1.trans hk2).trans hk3).trans hk4).trans hk5).trans hk6).trans hk7).trans hk8).trans
      hk9).trans hk10).trans hk11).trans hk12)
    (fun z hz => hv12 _ (hv11 _ (hv10 _ (hv9 _ (hv8 _ (hv7 _ (hv6 _ (hv5 _ (hv4 _ (hv3 _ (hv2 _ (hv1 _ hz))))))))))))

/-! ## The call -/

/-- `*code = refine_core(&nv_ref_arg);`: the one use of `refineCoreSpec`. -/
theorem wp_coreCallR (hC : RefineCoreSat xi) {Q : Post} {le : temp_env} {m : mem} {bR : block}
    {n : Nat} {L : Loc} {ctx : Ctx n} {lab ptn : Array Nat} {active : VSet n} {numcells : Nat}
    {aw : Nat → Lib.Integers.int64} {kv : Nat → val}
    (hcode : PTree.get dense.id.«code» le = some (.Vptr L.bk L.kofs))
    (hpre : CorePre m L bR ctx lab ptn active numcells aw)
    (hk : ArrayAt m .Mint32 L.bk L.kb kv 1) (hkw : ¬ (L.writes L.bk ∨ L.bk = bR))
    (hQ : ∀ m' m'', (refineCoreSpec L bR ctx lab ptn active numcells aw).post [.Vptr bR Ptrofs.zero] m
        E0 (.Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) m' →
      ArrayAt m'' .Mint32 L.bk L.kb
        (fun _ => .Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) 1 →
      Unch m' m'' (· = L.bk) → Alloc.KeepA m' m'' →
      Q.normal E0 (rEnv bR)
        (PTree.set (idOf 709) (.Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) le) m'') :
    Wp xi ge dense.fn.refine coreCall Q (rEnv bR) le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.refineCore Ptrofs.zero) (targs := [tptr refTy])
    (tres := tint) (cc := cc_default) _ (refineCoreSpec L bR ctx lab ptn active numcells aw)
    (hC L bR ctx lab ptn active numcells aw) rfl ?_ ?_ ?_ rfl ⟨rfl, hpre⟩ ?_
  · have : PTree.get dense.id.refine_core (rEnv bR) = none := (PTree.gso _ _ (by decide)).trans rfl
    simp only [Exec.evalExpr, Exec.lvalOfVar, this, find_refineCore, Exec.derefLoc,
      Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_refArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_refineCore]
  rintro t v m' hpost
  have hp2 := hpost
  obtain ⟨rfl, rfl, -, hu, -⟩ := hp2
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  have hk' := hk.unch hu hkw
  obtain ⟨m'', hst, harr', -⟩ := store_array hk' (show 0 < 1 by decide)
    (.Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) rfl
  have hcode' : PTree.get dense.id.code (PTree.set (idOf 709)
      (.Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) le) =
      some (.Vptr L.bk L.kofs) := by rw [temps_gso _ _ (by decide)]; exact hcode
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hcode', temps_gss, typeof, cop, Exec.assignLoc,
    Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [show Ptrofs.unsigned L.kofs = elemOfs .Mint32 L.kb 0 by
    unfold elemOfs
    rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, Loc.kb, zOfInt_intOfZ]]
  simp only [hst]
  exact hQ m' m'' hpost (harr'.congr fun i hi => by simp [upd, show i = 0 by omega]) (Unch.store hst rfl)
    (Alloc.KeepA.storeArr hk' hst)

/-! ## The wrapper -/

theorem dyn3Set_mono {m m' : mem} {cW cS cB : Nat} {bW bS bB z : block}
    (hg : ∀ z, Mem.valid_block m z → Mem.valid_block m' z)
    (h : Alloc.dyn3Set m' cW bW cS bS cB bB z) : Alloc.dyn3Set m cW bW cS bS cB bB z := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr fun hv => h (hg _ hv)))))))))

theorem blocks_rEnv {bR : block} :
    blocks_of_env ge (rEnv bR) = [(bR, zOfInt 0, Cfrontend.Ctypes.sizeof ge.genv_cenv refTy)] := rfl

/-- `refine` meets `refineSpec` on every location, given `refine_core`'s specification. -/
theorem refine_satisfies_of (hC : RefineCoreSat xi) : RefineSat xi := by
  intro n L ctx lab ptn active numcells aw
  refine satisfies_internal (Entry := fun _ m₀ e le m => ∃ bR, e = rEnv bR ∧ le = entryTemps L n ∧
      Mem.alloc m₀ (zOfInt 0) (zOfInt 416) = (m, bR)) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    have hal : Mem.alloc m (zOfInt 0) (zOfInt 416) = ((Mem.alloc m (zOfInt 0) (zOfInt 416)).1,
        (Mem.alloc m (zOfInt 0) (zOfInt 416)).2) := rfl
    refine ⟨rEnv (Mem.alloc m (zOfInt 0) (zOfInt 416)).2, entryTemps L n,
      (Mem.alloc m (zOfInt 0) (zOfInt 416)).1, ⟨?_, ?_, ?_, ?_, rfl⟩, _, rfl, rfl, hal⟩
    · rw [refine_vars]; exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
    · rw [refine_vars]
      exact .cons _ _ _ _ _ _ _ _ _ (by rw [sizeof_refTy]; exact hal) (.nil _ _)
  rintro args m₀ ⟨rfl, hp, hm, ⟨kv, hk⟩, hv, hok0, hps, hnc, hsym, hcells, hIW, hLS, hIB, cv0, hcv0⟩
  rw [triple_iff_wp]
  rintro e le m ⟨bR, rfl, rfl, hal⟩
  rw [dense.fn.refine.fn_body_eq, body_eq]
  simp only [body]
  have d := hp.distinct
  rw [Loc.blocks_eq, List.pairwise_append, List.pairwise_append] at d
  obtain ⟨⟨dA, dN, dAN⟩, dG, dANG⟩ := d
  have dNG : ∀ b ∈ [L.bW, L.bS, L.bB], ∀ g ∈ [Block.naugraphWorkperm, Block.naugraphWorkpermSz,
      Block.naugraphWorkset, Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
      Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg], b ≠ g :=
    fun b hb g hg => dANG b (List.mem_append.2 (.inr hb)) g hg
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at dN dNG
  have hn0 := hp.n0
  have hnl := hp.nlt
  have hMl := hp.Mlt
  have hM1 := hp.M1
  -- the allocation of `nv_ref_arg`
  have hfresh : ¬ Mem.valid_block m₀ bR := Mem.fresh_block_alloc _ _ _ _ _ hal
  have hu0 : Unch m₀ m (· = bR) := Alloc.Unch.alloc hal
  have hg0 : ∀ z, Mem.valid_block m₀ z → Mem.valid_block m z :=
    fun z hz => Mem.valid_block_alloc _ _ _ _ _ hal _ hz
  have hvR : Mem.valid_block m bR := Mem.valid_new_block _ _ _ _ _ hal
  have hne : ∀ z, Mem.valid_block m₀ z → z ≠ bR := fun z hz h => hfresh (h ▸ hz)
  have hS0 : StructOk bR Ptrofs.zero 52 m := structOk_alloc hal
  have hvG : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
      [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
       Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg],
      Mem.valid_block m₀ z := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hv z hz
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Alloc.valid_of_access hm.dW.bpW
      · exact Alloc.valid_of_access hm.dW.bsW
      · exact Alloc.valid_of_access hm.dS.bpW
      · exact Alloc.valid_of_access hm.dS.bsW
      · exact Alloc.valid_of_access hm.dB.bpW
      · exact Alloc.valid_of_access hm.dB.bsW
      · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bit 0 (by decide)))
      · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bytes 0 (by decide)))
      · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.left 0 (by decide)))
      · exact Alloc.valid_of_access (hcells 0 (by decide))
  have hvW0 : 0 < L.capW → Mem.valid_block m₀ L.bW := fun hc => Alloc.Malloced.valid (hm.dW.mal hc)
  have hvS0 : 0 < L.capS → Mem.valid_block m₀ L.bS := fun hc => Alloc.Malloced.valid (hm.dS.mal hc)
  have hvB0 : 0 < L.capB → Mem.valid_block m₀ L.bB := fun hc => Alloc.Malloced.valid (hm.dB.mal hc)
  have hmA : Mem m L ctx (initSt lab ptn active numcells) aw :=
    hm.unch hu0 (fun z hz => hne z (hm.valid_fixed hv z hz)) (fun hc => hne _ (hvW0 hc))
      (fun hc => hne _ (hvS0 hc)) (fun hc => hne _ (hvB0 hc))
  refine Alloc.wp_dyn3We (xn := dense.id.n) (xm := dense.id.m) (n := n) (M := L.M)
    (kB := 2 * n + 2) hmA.dW hmA.dS hmA.dB (hIW.unchPos hu0 fun hc => hne _ (hvW0 hc))
    (hLS.unchPos hu0 fun hc => hne _ (hvS0 hc)) (hIB.unchPos hu0 fun hc => hne _ (hvB0 hc))
    (by simp (config := {decide := true}) only [entryTemps, temps_gss])
    (by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by omega) (by omega)
    (fun le' _ h => by
      simp only [Exec.evalExpr, h, typeof, cop, ir_mul, ir_add]; push_cast; rfl)
    rfl (show 2 * n + 2 < 2147483648 by omega) (by decide) (by decide)
    (fun _ => ⟨dNG.1.2.2.1, dNG.1.2.2.2.1, dNG.1.2.2.2.2.1, dNG.1.2.2.2.2.2.1, fun _ => dN.1.1,
      fun _ => dN.1.2⟩)
    (fun _ => ⟨dNG.2.1.1, dNG.2.1.2.1, dNG.2.1.2.2.2.2.1, dNG.2.1.2.2.2.2.2.1, fun _ => dN.2.1⟩)
    (fun _ => ⟨dNG.2.2.1, dNG.2.2.2.1, dNG.2.2.2.2.1, dNG.2.2.2.2.2.1⟩) ?_ noShadow_rEnv
  intro le3 m3 capW bW capS bS capB bB hW hS hB hcW hcS hcB hbW hbS hbB hg3 ho3 hu3 hWS hWB hSB
    iW3 iS3 iB3
  have hbW0 : (capW = L.capW ∧ bW = L.bW) ∨ ¬ Mem.valid_block m₀ bW :=
    hbW.imp_right fun h h0 => h (hg0 _ h0)
  have hbS0 : (capS = L.capS ∧ bS = L.bS) ∨ ¬ Mem.valid_block m₀ bS :=
    hbS.imp_right fun h h0 => h (hg0 _ h0)
  have hbB0 : (capB = L.capB ∧ bB = L.bB) ∨ ¬ Mem.valid_block m₀ bB :=
    hbB.imp_right fun h h0 => h (hg0 _ h0)
  -- the new work blocks are not `nv_ref_arg`
  have hnewR : ∀ {cap cap' : Nat} {b b' : block}, ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') →
      (0 < cap → Mem.valid_block m₀ b) → 0 < cap' → b' ≠ bR := by
    rintro cap cap' b b' (⟨rfl, rfl⟩ | hnv) hv' hc
    · exact hne _ (hv' hc)
    · exact fun h => hnv (h ▸ hvR)
  have hWR : bW ≠ bR := hnewR hbW hvW0 (by omega)
  have hSR : bS ≠ bR := hnewR hbS hvS0 (by omega)
  have hBR : bB ≠ bR := hnewR hbB hvB0 (by omega)
  have hRn : ¬ Alloc.dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB bR := by
    rintro (h | h | h | h | h | h | ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | h)
    · exact hne Block.naugraphWorkpermSz (hvG _ (by simp)) h.symm
    · exact hne Block.naugraphWorkperm (hvG _ (by simp)) h.symm
    · exact hne Block.naugraphWorksetSz (hvG _ (by simp)) h.symm
    · exact hne Block.naugraphWorkset (hvG _ (by simp)) h.symm
    · exact hne Block.naugraphBucketSz (hvG _ (by simp)) h.symm
    · exact hne Block.naugraphBucket (hvG _ (by simp)) h.symm
    · exact hne _ (hvW0 hc) h.symm
    · exact hne _ (hvS0 hc) h.symm
    · exact hne _ (hvB0 hc) h.symm
    · exact h hvR
  have hu03 : Unch m₀ m3 (Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB) :=
    (hu0.mono fun z hz => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (hz ▸ hfresh)))))))))).trans (hu3.mono fun z hz => dyn3Set_mono hg0 hz)
  have hok : Ok n (L.withWork capW bW capS bS capB bB) :=
    hp.withWork hvG hcW (by omega) (by omega) hbW0 hbS0 hbB0 (hWS (by omega) (by omega))
      (hWB (by omega) (by omega)) (hSB (by omega) (by omega))
  have hm3 := hm.withWork hp hv hu03 hW hS hB
  have hT3 : ∀ k, k ≠ idOf 703 → k ≠ idOf 704 → k ≠ idOf 705 → k ≠ idOf 706 → k ≠ idOf 707 →
      k ≠ idOf 708 → PTree.get k le3 = PTree.get k (entryTemps L n) := ho3
  have hS3 : StructOk bR Ptrofs.zero 52 m3 := hS0.unch hu3 hRn
  have hGR : ∀ g ∈ [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz], g ≠ bR :=
    fun g hg => hne g (hvG g (List.mem_append.2 (.inr (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg ⊢
      rcases hg with h | h | h | h | h | h <;> simp [h]))))
  -- `zp = nv_ref_arg.save`
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_save]
  simp only [seqPost, Post.after, E0_append]
  wp_step
  refine wp_zeroSave (temps_gss _ _ _) hS3 ?_
  intro le5 m5 hz5 hs5 hu5 hk5 ho5 hv5
  have hT5 : ∀ k, k ≠ idOf 703 → k ≠ idOf 704 → k ≠ idOf 705 → k ≠ idOf 706 → k ≠ idOf 707 →
      k ≠ idOf 708 → k ≠ dense.id.«zp» → k ≠ dense.id.«zi» →
      PTree.get k le5 = PTree.get k (entryTemps L n) :=
    fun k h1 h2 h3 h4 h5 h6 h7 h8 => ((ho5 k h8).trans (temps_gso _ _ h7)).trans
      (hT3 k h1 h2 h3 h4 h5 h6)
  simp only [seqPost, Post.after, E0_append]
  refine wp_refArgs (n := n) (L := L.withWork capW bW capS bS capB bB)
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (by rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    (fun m' h' => by
      rw [(hu5.trans h').load _ _ _ (hGR _ (by simp))]; exact hS.ptr (by omega))
    (fun m' h' => by
      rw [(hu5.trans h').load _ _ _ (hGR _ (by simp))]; exact hB.ptr (by omega))
    (fun m' h' => by
      rw [(hu5.trans h').load _ _ _ (hGR _ (by simp))]; exact hW.ptr (by omega))
    hz5 hs5 ?_
  intro m6 hF6 hz6 hs6 hu6 hk6 hv6
  have hu56 : Unch m3 m6 (· = bR) := hu5.trans hu6
  -- the blocks of the post-allocation locations
  have hblk : ∀ z ∈ (L.withWork capW bW capS bS capB bB).blocks,
      z ≠ bR ∧ Mem.valid_block m3 z := by
    intro z hz
    simp only [Loc.blocks, Loc.withWork, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨hWR, Alloc.Malloced.valid (hW.mal (by omega))⟩
      | exact ⟨hSR, Alloc.Malloced.valid (hS.mal (by omega))⟩
      | exact ⟨hBR, Alloc.Malloced.valid (hB.mal (by omega))⟩
      | exact ⟨hne _ (hvG _ (by simp)), hg3 _ (hg0 _ (hvG _ (by simp)))⟩
  have hA : (L.withWork capW bW capS bS capB bB).Apart bR :=
    fun i h => (hblk _ (List.getElem_mem _)).1
  have hnd : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk],
      ¬ Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB z :=
    fun z hz => hp.notDyn (.inl hz) (hv z hz)
  have hcv6 : ArrayAt m6 .Mint32 L.bc L.cb (fun i => .Vint (cv0 i)) n :=
    (hcv0.unch hu03 (hnd _ (by simp))).unch hu56 (hne _ (hv _ (by simp)))
  have hk6' : ArrayAt m6 .Mint32 L.bk L.kb kv 1 :=
    (hk.unch hu03 (hnd _ (by simp))).unch hu56 (hne _ (hv _ (by simp)))
  have hkw : ¬ ((L.withWork capW bW capS bS capB bB).writes L.bk ∨ L.bk = bR) := by
    have := hok.distinct
    rintro ((h | h | h | h | h | h | h | h) | h)
    · exact pw_ne this 1 6 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne this 2 6 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne this 3 6 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne this 4 6 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne this 5 6 (by decide) (by simp [Loc.blocks]) h.symm
    · exact pw_ne this 6 7 (by decide) (by simp [Loc.blocks]) h
    · exact pw_ne this 6 8 (by decide) (by simp [Loc.blocks]) h
    · exact pw_ne this 6 9 (by decide) (by simp [Loc.blocks]) h
    · exact hne _ (hv _ (by simp)) h
  have hpre : CorePre m6 (L.withWork capW bW capS bS capB bB) bR ctx lab ptn active numcells aw :=
    { ok := hok, capS := hcS, capB := hcB
      mem := Mem.unchAt hok hA hm3 hu56
      valid := fun z hz => hv6 _ (hv5 _ (hblk z hz).2)
      apart := fun z hz => (hblk z hz).1
      stOk := hok0, ptnSmall := hps, ncLe := hnc, fields := hF6
      scratch := scratchZero_of hz6 hs6
      words := ⟨⟨cv0, hcv6⟩, iW3.unch hu56 hWR, iS3.unch hu56 hSR, iB3.unch hu56 hBR⟩
      symm := hsym }
  refine wp_coreCallR hC (by
      rw [hT5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Loc.withWork])
    hpre hk6' hkw ?_
  intro m7 m8 hpost harr8 hu8 hk8
  obtain ⟨-, -, ⟨aw7, hm7⟩, hu7, hkA7, -, -, hww7, -⟩ := hpost
  -- free `nv_ref_arg`
  have hkR : Alloc.Keep m m8 bR :=
    (((Alloc.Keep.unch hu3 hRn).trans (hk5 bR)).trans (hk6 bR)).trans ((hkA7 bR).trans (hk8 bR))
  have hfr : Mem.range_perm m8 bR (zOfInt 0) (zOfInt 416) .Cur .Freeable := fun o ho =>
    hkR.perm _ _ (Mem.perm_alloc_2 _ _ _ _ _ hal _ _ ho)
  obtain ⟨mf, hfree⟩ := Mem.range_perm_free _ _ _ _ hfr
  have huf : Unch m8 mf (· = bR) := Alloc.Unch.free hfree
  refine ⟨mf, by rw [blocks_rEnv, sizeof_refTy]; simp only [Mem.free_list, hfree], rfl,
    capW, bW, capS, bS, capB, bB, aw7, ?_, ?_, hcW, by omega, hbW0, hbS0, hbB0,
    hWS (by omega) (by omega), hWB (by omega) (by omega), hSB (by omega) (by omega), ?_, ?_, ?_⟩
  · exact Mem.unchAt hok hA (hm7.unchCode hok hu8) huf
  · exact harr8.unch huf (hne _ (hv _ (by simp [Loc.withWork])))
  · have hR' : ∀ z, z = bR → Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB z := fun z hz =>
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (hz ▸ hfresh)))))))))
    have hnew : ∀ {cap cap' : Nat} {b b' : block}, 0 < cap' →
        ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m₀ b') → ∀ z, z = b' →
        (0 < cap ∧ z = b) ∨ ¬ Mem.valid_block m₀ z := by
      rintro cap cap' b b' hc (⟨rfl, rfl⟩ | hnv) z rfl
      · exact .inl ⟨hc, rfl⟩
      · exact .inr hnv
    have dW' : ∀ z, z = bW → Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew (show 0 < capW by omega) hbW0 z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h'))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    have dS' : ∀ z, z = bS → Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew (show 0 < capS by omega) hbS0 z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h')))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    have dB' : ∀ z, z = bB → Alloc.dyn3Set m₀ L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew (show 0 < capB by omega) hbB0 z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h'))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    refine ((((hu03.mono fun z hz => .inr (.inr (.inl hz))).trans
      (hu56.mono fun z hz => .inr (.inr (.inl (hR' z hz))))).trans
      (hu7.mono fun z hz => ?_)).trans (hu8.mono fun z hz => .inr (.inl hz))).trans
      (huf.mono fun z hz => .inr (.inr (.inl (hR' z hz))))
    rcases hz with (h | h | h | h | h | h | h | h) | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inl (dW' z h)))
    · exact .inr (.inr (.inl (dS' z h)))
    · exact .inr (.inr (.inl (dB' z h)))
    · exact .inr (.inr (.inl (hR' z h)))
  · have hKz : ∀ z, Mem.valid_block m₀ z →
        ¬ Alloc.dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z → Alloc.Keep m₀ mf z :=
      fun z hzv hzd => ((((((Alloc.KeepV.alloc hal z hzv).1.trans (Alloc.Keep.unch hu3 hzd)).trans
        (hk5 z)).trans (hk6 z)).trans (hkA7 z)).trans (hk8 z)).trans
        (Alloc.Keep.unch huf (hne z hzv))
    intro z hz
    have hz' : z ∈ [L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ∨ z = Block.nvCellsArg := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz ⊢
      rcases hz with h | h | h | h | h | h | h
      all_goals first | exact .inr h | exact .inl (by simp [h])
    rcases hz' with hz' | rfl
    · have hzv := hv z (List.mem_cons_of_mem _ hz')
      exact hKz z hzv (hp.notDyn (.inl (List.mem_cons_of_mem _ hz')) (hg0 _ hzv))
    · have vN : Mem.valid_block m₀ Block.nvCellsArg := Alloc.valid_of_access (hcells 0 (by decide))
      refine hKz _ vN ?_
      rintro (h | h | h | h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h)
      all_goals first | exact absurd h (by decide) | exact h (hg0 _ vN) | skip
      · exact dNG.1.2.2.2.2.2.2.2.2.2 h.symm
      · exact dNG.2.1.2.2.2.2.2.2.2.2.2 h.symm
      · exact dNG.2.2.2.2.2.2.2.2.2.2.2 h.symm
  · have D := hok.distinct
    obtain ⟨⟨cI, hcI⟩, ⟨wI, hwI⟩, ⟨sI, hsI⟩, ⟨bI, hbI⟩⟩ := hww7
    have hkW : ¬ (bW = L.bk) := (pw_ne D 6 7 (by decide) (by simp [Loc.blocks])).symm
    have hkS : ¬ (bS = L.bk) := (pw_ne D 6 8 (by decide) (by simp [Loc.blocks])).symm
    have hkB : ¬ (bB = L.bk) := (pw_ne D 6 9 (by decide) (by simp [Loc.blocks])).symm
    have hkC : ¬ (L.bc = L.bk) := pw_ne D 4 6 (by decide) (by simp [Loc.blocks])
    exact ⟨⟨wI, (hwI.unch hu8 hkW).unch huf hWR⟩, ⟨sI, (hsI.unch hu8 hkS).unch huf hSR⟩,
      ⟨bI, (hbI.unch hu8 hkB).unch huf hBR⟩,
      cI, (hcI.unch hu8 hkC).unch huf (hne _ (hv _ (by simp [Loc.withWork])))⟩


/-- `refine_core` meets `refineCoreSpec` for every `xi` (the statement of `refineCore_satisfies`,
to be proved): the one hypothesis the dense program's proofs take for `refine`. Once
`refineCore_satisfies` is proved, an `instance : RefineCoreOk` discharges it everywhere. -/
class RefineCoreOk : Prop where
  sat : ∀ xi, RefineCoreSat xi

/-- `refine` meets `refineSpec`, given `RefineCoreOk`. -/
theorem refine_satisfies [RefineCoreOk] : RefineSat xi :=
  refine_satisfies_of (RefineCoreOk.sat xi)

end NautyVerified.Proofs.Refine
