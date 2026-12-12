import Track4.Fn.Free
import Track4.Lib.NautyState

/-!
# The small procedures `nauty()` calls itself

* `nautil_check(64, m, n, 0x7274)` (chunk 38, `0x4063f0`) and `naugraph_check(64, m, n,
  0x7274)` (chunk 51, `0x409150`, the dispatch slot `check`): with `WORDSIZE = 64` and the
  version `0x7274 > 0x7273` both tests pass and they return; the `fwrite`/`exit` error branches
  are not taken (`check_spec`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Fn

open Track4.Dense

namespace NautyCheck

theorem low32 (x : BitVec 64) :
    BitVec.ofNat 32 ((BitVec.ofNat 64 (x.toNat >>> 0)).toNat >>> 0) = x.setWidth 32 := by
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem naugraph_check_spec [WellFormedLayout chunk051] (R : Mem 64 → Prop) (ra : Int64)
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

/-- `nautil_check`'s entry in the dense image (chunk 38, `0x4063f0`). -/
noncomputable def denseNautilCheck : Int64 := denseProg.toExecutable.addrOf 5756

/-- `naugraph_check`'s entry in the dense image (chunk 51, `0x409150`). -/
noncomputable def denseNaugraphCheck : Int64 := denseProg.toExecutable.addrOf 8951

section entries
set_option maxRecDepth 100000

theorem entry_nautilCheck : denseNautilCheck = (0x4063f0 : Int64) := by
  rw [denseNautilCheck, ← chunk038_addrOf' 0 (by decide)]
  letI := chunk038_layout; decide

theorem entry_naugraphCheck : denseNaugraphCheck = Int64.ofInt Track4.NautyState.naugraphCheckA := by
  rw [denseNaugraphCheck, ← chunk051_addrOf' 0 (by decide)]
  letI := chunk051_layout; decide

end entries

/-- **`check(64, m, n, 0x7274)`**, for `nautil_check` and `naugraph_check`: both tests pass, it
returns changing no memory byte. -/
def CheckC (entry : Int64) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t => SysV.Call 0 R ra t ∧ t.regs.rdi.toBitVec.setWidth 32 = 64#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = 0x7274#32)
    (fun os t os' s => os' = os ∧ SysV.Ret 0 R ra t s ∧ s.dmem = t.dmem ∧ s.rom = t.rom)

theorem dense_nautil_check_spec (R : Mem 64 → Prop) (ra : Int64) :
    CheckC denseNautilCheck R ra := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3⟩ => ?_
  rw [denseImage_exe, denseNautilCheck, ← show (letI := chunk038_WF;
    chunk038.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 5756 from chunk038_addrOf 0
    (by omega)]
  exact chunk038_eventually (@NautyCheck.nautil_check_spec chunk038_WF R ra t h1 h2 h3)

theorem dense_naugraph_check_spec (R : Mem 64 → Prop) (ra : Int64) :
    CheckC (Int64.ofInt Track4.NautyState.naugraphCheckA) R ra := by
  rw [← entry_naugraphCheck]
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3⟩ => ?_
  rw [denseImage_exe, denseNaugraphCheck, ← show (letI := chunk051_WF;
    chunk051.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 8951 from chunk051_addrOf 0
    (by omega)]
  exact chunk051_eventually (@NautyCheck.naugraph_check_spec chunk051_WF R ra t h1 h2 h3)

end Track4.Fn
