import Track4.Sp.Fn.Free
import Track4.Sp.Lib.NautyState

/-!
# The small procedures `nauty()` calls itself

* `nautil_check(64, m, n, 0x7274)` (chunk 38, `0x406440`) and `nausparse_check(64, m, n,
  0x7274)` (chunk 51, `0x4095b0`, the dispatch slot `check`): with `WORDSIZE = 64` and the
  version `0x7274 > 0x7273` both tests pass and they return; the `fwrite`/`exit` error branches
  are not taken (`check_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

namespace NautyCheck

theorem low32 (x : BitVec 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x.setWidth 32 := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem nausparse_check_spec [WellFormedLayout chunk051] (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (hcall : SysV.Call 0 R ra t)
    (hdi : t.regs.rdi.toBitVec.setWidth 32 = 64#32)
    (hcx : t.regs.rcx.toBitVec.setWidth 32 = 0x7274#32) :
    Eventually (step1 chunk051.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 R ra t st.data ∧ st.data.dmem = t.dmem ∧
        st.data.rom = t.rom)
      ⟨t, chunk051.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  sym =>
  kstep
  kstep
  tactic =>
  rename_i _ _ v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [low32, hdi]; rfl
  clear_value v; subst hv
  simp only [show (!(0#32) == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep
  kstep
  tactic =>
  rename_i v' _
  have hv' : v' = 1#32 := by
    simp (config := { zetaDelta := true }) only [low32, hcx]; rfl
  clear_value v'; subst hv'
  have hc : BitVec.ofNat 32 t.regs.rcx.toNat = 29300#32 := by rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; exact hcx
  simp only [hc]
  simp only [show ((1#32).msb != ((1#32).toInt != (29300#32).toInt - 29299) || 1#32 == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep
  tactic =>
  rename_i rsp
  have hrsp : rsp = t.regs.rsp.toBitVec := rfl
  clear_value rsp; subst hrsp
  refine .done _ ⟨?_, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact Owned.intro hm (Int.toBytes_length _ _)

theorem nautil_check_spec [WellFormedLayout chunk038] (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) (hcall : SysV.Call 0 R ra t)
    (hdi : t.regs.rdi.toBitVec.setWidth 32 = 64#32)
    (hcx : t.regs.rcx.toBitVec.setWidth 32 = 0x7274#32) :
    Eventually (step1 chunk038.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 0 R ra t st.data ∧ st.data.dmem = t.dmem ∧
        st.data.rom = t.rom)
      ⟨t, chunk038.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  sym =>
  kstep
  kstep
  tactic =>
  rename_i _ _ v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [low32, hdi]; rfl
  clear_value v; subst hv
  simp only [show (!(0#32) == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep
  kstep
  tactic =>
  rename_i v' _
  have hv' : v' = 1#32 := by
    simp (config := { zetaDelta := true }) only [low32, hcx]; rfl
  clear_value v'; subst hv'
  have hc : BitVec.ofNat 32 t.regs.rcx.toNat = 29300#32 := by rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]; exact hcx
  simp only [hc]
  simp only [show ((1#32).msb != ((1#32).toInt != (29300#32).toInt - 29299) || 1#32 == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep
  tactic =>
  rename_i rsp
  have hrsp : rsp = t.regs.rsp.toBitVec := rfl
  clear_value rsp; subst hrsp
  refine .done _ ⟨?_, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl, rfl⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact Owned.intro hm (Int.toBytes_length _ _)

end NautyCheck

/-- `nautil_check`'s entry in the sparse image (chunk 38, `0x406440`). -/
noncomputable def sparseNautilCheck : Int64 := sparseProg.toExecutable.addrOf 5754

/-- `nausparse_check`'s entry in the sparse image (chunk 51, `0x4095b0`). -/
noncomputable def sparseNausparseCheck : Int64 := sparseProg.toExecutable.addrOf 9441

section entries
set_option maxRecDepth 100000

theorem entry_nautilCheck : sparseNautilCheck = (0x406440 : Int64) := by
  rw [sparseNautilCheck, ← chunk038_addrOf' 0 (by decide)]
  letI := chunk038_layout; decide

theorem entry_nausparseCheck : sparseNausparseCheck = Int64.ofInt Track4.Sp.NautyState.nausparseCheckA := by
  rw [sparseNausparseCheck, ← chunk051_addrOf' 0 (by decide)]
  letI := chunk051_layout; decide

end entries

/-- **`check(64, m, n, 0x7274)`**, for `nautil_check` and `nausparse_check`: both tests pass, it
returns changing no memory byte. -/
def CheckC (entry : Int64) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec sparseImage entry ra
    (fun _ t => SysV.Call 0 R ra t ∧ t.regs.rdi.toBitVec.setWidth 32 = 64#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = 0x7274#32)
    (fun os t os' s => os' = os ∧ SysV.Ret 0 R ra t s ∧ s.dmem = t.dmem ∧ s.rom = t.rom)

theorem sparse_nautil_check_spec (R : Mem 64 → Prop) (ra : Int64) :
    CheckC sparseNautilCheck R ra := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3⟩ => ?_
  rw [sparseImage_exe, sparseNautilCheck, ← show (letI := chunk038_WF;
    chunk038.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5754 from chunk038_addrOf 0
    (by omega)]
  exact chunk038_eventually (@NautyCheck.nautil_check_spec chunk038_WF R ra t h1 h2 h3)

theorem sparse_nausparse_check_spec (R : Mem 64 → Prop) (ra : Int64) :
    CheckC (Int64.ofInt Track4.Sp.NautyState.nausparseCheckA) R ra := by
  rw [← entry_nausparseCheck]
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3⟩ => ?_
  rw [sparseImage_exe, sparseNausparseCheck, ← show (letI := chunk051_WF;
    chunk051.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 9441 from chunk051_addrOf 0
    (by omega)]
  exact chunk051_eventually (@NautyCheck.nausparse_check_spec chunk051_WF R ra t h1 h2 h3)

end Track4.Sp.Fn
