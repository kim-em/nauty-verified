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

/-- `zp = nv_ref_arg.save`'s value. -/
abbrev zpOfs : ptrofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88))

theorem unsigned_zpOfs : intOfZ (Ptrofs.unsigned zpOfs) = 88 := by decide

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

end NautyVerified.Proofs.Refine
