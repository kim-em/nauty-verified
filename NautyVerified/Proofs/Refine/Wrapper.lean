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
open NautyVerified.Proofs.Set (sk)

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
      Q.normal E0 (rEnv bR) le' m') :
    Wp xi ge f zeroSave Q (rEnv bR) le m := by
  let Inv := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k ≤ 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZ m' bR k ∧ StructOk bR Ptrofs.zero 52 m' ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m'
  let Mid := fun (k : Nat) (le' : temp_env) (m' : mem) =>
    k < 41 ∧ PTree.get dense.id.«zi» le' = some (.Vint (ir k)) ∧
    (∀ x, x ≠ dense.id.«zi» → PTree.get x le' = PTree.get x le) ∧
    ScratchZ m' bR (k + 1) ∧ StructOk bR Ptrofs.zero 52 m' ∧ Unch m m' (· = bR) ∧ Alloc.KeepA m m'
  refine wp_forLoopC (Inv := Inv) (Mid := Mid) dense.id.«zi» _ rfl _ 41 (by decide) ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, -⟩
    refine ⟨hk, hi, ?_⟩
    simp only [Exec.evalExpr, tv, hi, typeof, cop]
    rw [show Lib.Integers.Int.repr (zOfInt 41) = ir ((41 : Nat) : Int) from rfl,
      ir_lt (a := (k : Int)) (b := ((41 : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    simp only [Int.ofNat_lt]
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx,
      fun i hi => absurd hi (Nat.not_lt_zero _), hs, Unch.refl _ _, Alloc.KeepA.refl _⟩
  · rintro k le' m' hk ⟨-, hi, ho, hz, hs', hu, hka⟩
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
      hu.trans (Unch.store hst rfl), hka.trans (Alloc.KeepA.store hst (by rw [intOfZ_zOfInt]; omega))⟩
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
  · rintro le' m' ⟨-, -, ho, hz, hs', hu, hka⟩
    exact hQ le' m' hz hs' hu hka ho

end NautyVerified.Proofs.Refine
