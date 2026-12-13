import NautyVerified.Proofs.Refine.Dialect
import NautyVerified.Proofs.Set.Elem
import NautyVerified.Proofs.Set.Bit
import NautyVerified.Proofs.RefineCells.Base

/-!
# `refine_trivial`'s dialect

`refine_trivial` tests and sets bits by shifts, as `refine_cells` does (`NV_IS`, `NV_ADD`:
`NV_BIT(a)` is `((setword)1 << 63) >> (a & 63)`), instead of reading the `bit` table. `DT`
is `refine`'s dialect `D0` with those two pieces; `DT_sem` proves it against the same
words-level description, so the trivial pass's proofs (`Refine/Trivial.lean`) apply to it.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open NautyVerified.Proofs.Set (longs BitTable addW setWord sk)

/-- `(s[SETWD(a)] & NV_BIT(a)) != 0`. -/
abbrev nvIs (s : Common.AST.ident) (a : expr) : expr :=
  .Ebinop .One (.Ebinop .Oand (setWord s a) (RefineCells.nvBit a) tulong) (ci 0 tint) tint

/-- `s[SETWD(a)] |= NV_BIT(a);` -/
abbrev nvAdd (s : Common.AST.ident) (a : expr) : statement :=
  sk (.Sassign (setWord s a) (.Ebinop .Oor (setWord s a) (RefineCells.nvBit a) tulong))

/-- `refine_trivial`'s dialect. -/
abbrev DT : Dialect where
  isE := nvIs
  addE := nvAdd
  delE := D0.delE
  mE := tv dense.id.m
  okM _ := True
  pos := true

theorem bit_toNat (c : Nat) : (RefineCells.bit c).toNat = 2 ^ (63 - c % 64) := by
  have hb : c % 64 < 64 := Nat.mod_lt _ (by decide)
  simp only [RefineCells.bit, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [show 1 % 2 ^ 64 * 2 ^ 63 % 2 ^ 64 = 2 ^ 63 by decide]
  rw [show (2 : Nat) ^ 63 = 2 ^ (63 - c % 64) * 2 ^ (c % 64) by rw [← Nat.pow_add]; congr 1; omega]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

/-- `NV_BIT(a)`, as the `bit` table's entry. -/
theorem eval_nvBitL {e : env} {le : temp_env} {m : mem} {a : expr} {c : Nat} (hc : c < 2147483648)
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint) :
    Exec.evalExpr ge e le m (RefineCells.nvBit a) =
      some (.Vlong (lr ((2 ^ (63 - c % 64) : Nat) : Int))) := by
  rw [RefineCells.eval_nvBit hc ha hty, RefineCells.w2l, bit_toNat]

theorem eval_nvIs {e : env} {le : temp_env} {m : mem} {s : Common.AST.ident} {a : expr}
    {ba : block} {ofs : ptrofs} {ws : Nat → Lib.Integers.int64} {M c : Nat}
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs ws) M)
    (hM : M < 2147483648) (hs : PTree.get s le = some (.Vptr ba ofs))
    (ha : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < 64 * M) (hc2 : c < 2147483648) :
    Exec.evalExpr ge e le m (nvIs s a) =
      some (Val.of_bool (SetwordsMem (fun w => bv64 (ws w)) c)) := by
  have hw : c / 64 < M := by omega
  have hb : c % 64 < 64 := Nat.mod_lt _ (by decide)
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hshr : Lib.Integers.Int.shr (ir c) (ir 6) = ir ((c / 64 : Nat) : Int) := by
    rw [ir_shr6 ⟨by omega, by omega⟩]; congr 1
  have hl1 := load_array harr hw (Set.addr_word harr hw hM)
  have hnv := eval_nvBitL hc2 ha hty
  simp only [setWord, Set.pv, ↓hnv, Exec.evalExpr, hs, ha, hty]
  simp only [typeof, cop, h6, hshr, ite_true]
  simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  try simp only [cop]
  rw [hl1]
  simp only [longs, cop]
  rw [cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]
  apply congrArg some; apply congrArg Val.of_bool
  have hbv : bv64 (lr ((2 ^ (63 - c % 64) : Nat) : Int)) = Spec.bitAt (c % 64) := by
    simp only [bv64_repr, intOfZ_zOfInt, Spec.bitAt, BitVec.ofInt_natCast]
  rw [bv64_eq, bv64_and, hbv, show bv64 (lr 0) = 0 by simp [intOfZ_zOfInt]]
  simp only [SetwordsMem]
  by_cases h : (bv64 (ws (c / 64))).getMsbD (c % 64) = true
  · rw [h]; simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    exact (Set.and_bitAt_ne_zero _ hb).2 h
  · have : bv64 (ws (c / 64)) &&& Spec.bitAt (c % 64) = 0 :=
      Classical.byContradiction fun h' => h ((Set.and_bitAt_ne_zero _ hb).1 h')
    simp [this, h]

theorem wp_nvAdd {xi : ExternalCalls} {s : Common.AST.ident} {a : expr} {f : function} {Q : Post}
    {e : env} {le : temp_env} {m : mem} {ba : block} {ofs : ptrofs} {ws : Nat → Lib.Integers.int64}
    {M c : Nat}
    (harr : ArrayAt m .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs ws) M)
    (hM : M < 2147483648) (hact : PTree.get s le = some (.Vptr ba ofs))
    (htc : Exec.evalExpr ge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < 64 * M) (hc2 : c < 2147483648)
    (hQ : ∀ m', ArrayAt m' .Mint64 ba (intOfZ (Ptrofs.unsigned ofs)) (longs (addW ws c)) M →
      Unch m m' (· = ba) → Alloc.KeepA m m' →
      Hybrid.Footprint.AgreesB m [⟨ba, ofs, 8 * M, true, true⟩] m' → Q.normal E0 e le m') :
    Wp xi ge f (nvAdd s a) Q e le m := by
  have hw : c / 64 < M := by omega
  have h6 : Lib.Integers.Int.ltu (ir 6) Lib.Integers.Int.iwordsize = true := by decide
  have hshr : Lib.Integers.Int.shr (ir c) (ir 6) = ir ((c / 64 : Nat) : Int) := by
    rw [ir_shr6 ⟨by omega, by omega⟩]; congr 1
  have hnv := eval_nvBitL hc2 htc hty
  obtain ⟨m', hst, harr', -⟩ := store_array harr hw
    (.Vlong (Int64.or (ws (c / 64)) (lr ((2 ^ (63 - c % 64) : Nat) : Int)))) rfl
  simp only [nvAdd, setWord, sk]
  wp_step; wp_step
  apply wp_assign_eval
  simp only [Exec.evalLvalue, ↓hnv, Exec.evalExpr, Set.pv, hact, htc, hty]
  simp only [typeof, cop, h6, hshr, ite_true]
  simp only [Exec.derefLoc, Cfrontend.Ctypes.access_mode, Exec.assignLoc]
  try simp only [cop]
  have hl1 := load_array harr hw (Set.addr_word harr hw hM)
  simp only [hl1, longs, cop, Mem.storev]
  rw [Set.addr_word harr hw hM, hst]
  rw [Set.longs_upd] at harr'
  have hu : Unch m m' (· = ba) := Unch.store hst rfl
  exact hQ m' harr' hu (Alloc.KeepA.of_outside hu (Outside.store harr hw hst (Int.le_refl _)
    (by rw [show csize .Mint64 = 8 from rfl]; exact Int.le_refl _)) harr.base_nonneg)
    (Hybrid.Footprint.agreesB_storeArr harr hw hst true (Hybrid.Footprint.plainV_long _))

theorem DT_sem : DT.Sem where
  isTy _ _ := rfl
  isE := fun _ hM harr hs ha hty hc _ _ =>
    eval_nvIs harr (by omega) hs ha hty hc (by omega)
  addE := fun _ hM harr hs ha hty hc _ _ hQ =>
    wp_nvAdd harr (by omega) hs ha hty hc (by omega) hQ
  delE := D0_sem.delE
  mE := fun _ hm => ⟨hm, rfl⟩

end NautyVerified.Proofs.Refine
