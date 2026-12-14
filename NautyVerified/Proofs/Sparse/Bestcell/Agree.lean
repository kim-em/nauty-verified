import NautyVerified.Proofs.Sparse.Bestcell.Frame
import NautyVerified.Logic.AgreesArr

/-!
# `bestcell_sg_core` writes only plain bytes inside its regions

The walk of `bestcell_sg_core` (and its callee `bestcell_sg_count`) carries
`Footprint.AgreesB m ls m'` from each phase's entry memory, for `ls = wrs w n`: the first
`4 n` bytes of each work array `w k`, the footprint's written regions. Every store is of an
`int` into element `c < n` of some `w k` (`agreesB_w`); the store lemmas `wp_idx_storeA`,
`wp_off_elA` and `wp_off_atA` are `wp_idx_store_at`, `wp_store_off_el` and `wp_store_off_at`
for such arrays, also giving `AgreesB`.

`Rel n W f`: the array values `W` are the `int`s `f` below `n`, the form in which the walk
meets the model's state (`Sparse.BestcellSgCore.St`).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Hybrid.Footprint (Loc AgreesB PlainV agreesB_storeArr inWritten_sub plainV_int)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

/-- The four written regions: the first `4 n` bytes of each work array. -/
def wrs (w : Fin 4 → block) (n : Nat) : List Loc :=
  [⟨w 0, Ptrofs.zero, 4 * n, true, false⟩, ⟨w 1, Ptrofs.zero, 4 * n, true, false⟩,
   ⟨w 2, Ptrofs.zero, 4 * n, true, false⟩, ⟨w 3, Ptrofs.zero, 4 * n, true, false⟩]

theorem wrs_mem (w : Fin 4 → block) (n : Nat) :
    ∀ k : Fin 4, (⟨w k, Ptrofs.zero, 4 * n, true, false⟩ : Loc) ∈ wrs w n
  | ⟨0, _⟩ => by simp [wrs]
  | ⟨1, _⟩ => by simp [wrs]
  | ⟨2, _⟩ => by simp [wrs]
  | ⟨3, _⟩ => by simp [wrs]

/-- The array values `W` are the `int`s `f` below `n`. -/
def Rel (n : Nat) (W : Nat → val) (f : Nat → Int) : Prop := ∀ i < n, W i = .Vint (ir (f i))

theorem Rel.upd {n : Nat} {W : Nat → val} {f : Nat → Int} (h : Rel n W f) (j : Nat) (x : Int) :
    Rel n (Logic.upd W j (.Vint (ir x))) (Sparse.RefineSg.upd f j x) := fun i hi => by
  simp only [Logic.upd, Sparse.RefineSg.upd]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e]
  · rw [ite_eq_right e, ite_eq_right e]; exact h i hi

/-- A store of a plain value into element `i < n` of `w k`. -/
theorem agreesB_w {m m' : mem} {w : Fin 4 → block} {n : Nat} {k : Fin 4} {vals : Nat → val}
    {i : Nat} {v : val} (h : ArrayAt m .Mint32 (w k) 0 vals n) (hi : i < n)
    (hst : Mem.store .Mint32 m (w k) (elemOfs .Mint32 0 i) v = some m') (hv : PlainV .Mint32 v) :
    AgreesB m (wrs w n) m' := by
  have h' : ArrayAt m .Mint32 (w k) (intOfZ (Ptrofs.unsigned Ptrofs.zero)) vals n := h
  have := agreesB_storeArr h' hi hst false hv
  have s4 : Common.Memdata.size_chunk_nat .Mint32 = 4 := by decide
  rw [s4] at this
  exact this.widen (inWritten_sub (wrs_mem w n k) (Int.le_refl _) (Int.le_refl _))

/-- `wp_idx_store_at` for an `int` array `w k`, also giving `AgreesB`. -/
theorem wp_idx_storeA {f : function} {Q : Logic.Post} {e : env} {le : temp_env} {m : mem}
    {pe : expr} {w : Fin 4 → block} {k : Fin 4} {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m .Mint32 (w k) 0 vals n) (hn : n < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr (w k) Ptrofs.zero)) (hpty : typeof pe = tptr tint)
    (a : expr) (c : Nat) (hc : c < n)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (x : Lib.Integers.int)
    (v : val) (hrhs : Exec.evalExpr sge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty tint m = some (.Vint x))
    (hQ : ∀ m', ArrayAt m' .Mint32 (w k) 0 (upd vals c (.Vint x)) n →
      Outside m m' (w k) (0 + csize .Mint32 * c) (0 + csize .Mint32 * ((c : Int) + 1)) →
      Unch m m' (· = w k) → Alloc.Keep m m' (w k) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      AgreesB m (wrs w n) m' → Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint x) rfl
  have haddr : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 0 c := by
    apply addr_elem Ptrofs.zero _ .Mint32 rfl rfl (by omega)
    have hf := harr.fits
    have h0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := rfl
    simp only [show csize .Mint32 = 4 from rfl, h0] at hf ⊢
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' harr' (Outside.store_at harr hc hst (Int.le_refl _) (Int.le_refl _))
    (Unch.store hst rfl) (Alloc.Keep.store hst (by
      simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)
    (agreesB_w harr hc hst (plainV_int x))

/-- `wp_store_off_el` (and `wp_store_off_at`) for an `int` array `w k`, also giving
`AgreesB`. -/
theorem wp_offA {f : function} {Q : Logic.Post} {e : env} {le : temp_env} {m : mem}
    {pe : expr} {w : Fin 4 → block} {k : Fin 4} {ofs : ptrofs} {vals : Nat → val} {N off : Nat}
    (harr : ArrayAt m .Mint32 (w k) 0 vals N) (hN : N < 2147483648)
    (hp : Exec.evalExpr sge e le m pe = some (.Vptr (w k) ofs)) (hpty : typeof pe = tptr tint)
    (hofs : intOfZ (Ptrofs.unsigned ofs) = 0 + csize .Mint32 * (off : Int))
    (a : expr) (c : Nat) (hc : off + c < N)
    (ha : Exec.evalExpr sge e le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (rhs : expr) (rty : Cfrontend.Ctypes.type) (hrty : typeof rhs = rty) (v : val)
    (x : Lib.Integers.int) (hrhs : Exec.evalExpr sge e le m rhs = some v)
    (hcast : Cfrontend.Cop.sem_cast v rty tint m = some (.Vint x))
    (hQ : ∀ m', ArrayAt m' .Mint32 (w k) 0 (upd vals (off + c) (.Vint x)) N →
      Outside m m' (w k) (0 + csize .Mint32 * ((off + c : Nat) : Int))
        (0 + csize .Mint32 * (((off + c : Nat) : Int) + 1)) →
      Outside m m' (w k) 0 (0 + csize .Mint32 * N) →
      Unch m m' (· = w k) → Alloc.Keep m m' (w k) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      AgreesB m (wrs w N) m' → Q.normal E0 e le m') :
    Wp xi sge f (.Sassign (.Ederef (.Ebinop .Oadd pe a (tptr tint)) tint) rhs) Q e le m := by
  obtain ⟨m', hst, harr', -⟩ := store_array harr hc (.Vint x) rfl
  have hf := harr.fits
  have haddr : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint32 0 (off + c) := by
    rw [← elemOfs_slice]
    apply addr_elem ofs _ .Mint32 rfl hofs (by omega)
    simp only [show csize .Mint32 = 4 from rfl] at hf ⊢
    omega
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, ha, hty, hpty, hrhs, hrty]
  simp only [typeof, cop, hcast, Exec.assignLoc, Cfrontend.Ctypes.access_mode, Mem.storev]
  rw [haddr, hst]
  exact hQ m' harr' (Outside.store_at harr hc hst (Int.le_refl _) (Int.le_refl _))
    (Outside.store harr hc hst (Int.le_refl _) (Int.le_refl _))
    (Unch.store hst rfl) (Alloc.Keep.store hst (by
      simp only [elemOfs, intOfZ_zOfInt, show csize .Mint32 = 4 from rfl]; omega))
    (fun z hz => Mem.store_valid_block_1 _ _ _ _ _ _ hst _ hz)
    (agreesB_w harr hc hst (plainV_int x))

end NautyVerified.Proofs.Sparse.Bestcell
