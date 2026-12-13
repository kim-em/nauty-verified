import Track4.Lib.Target
import Track4.Fn.TargetcellCore
import Track4.Fn.Maketargetcell
import Track4.Lib.RomInv
import Track4.Fn.Isautom
import Track4.Fn.T3Targetcell.Contract
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `targetcell`

`targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n)` (naugraph.c, chunk 52,
`0x4091b0`): keeps the hint when it starts a nontrivial cell, scans for the first nontrivial
cell when `level > tc_level`, and otherwise runs `bestcell` (inlined): three `DYNALLOC1`s
(`workperm`, `workset`, `bucket`, each `free` then `nauty_zalloc` when too small) and its loops
(`Fn/TargetcellCore.lean`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Targetcell

open Track4.Dense Track4.NautyState Track4.Fn
open Hex.GraphIso.Nauty (VSet)

/-! ## The states of the front part -/

/-- In the body before the allocations, with entry state `t`: the frame, the arguments, and the
registers holding `g` (`rbp`), `lab` (`r9`), `ptn` (`r14`), `level` (`r15d`), `tc_level`
(`r8d`). -/
structure FAt {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra
    (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
  rbp : s.regs.rbp.toBitVec = g
  r9 : s.regs.r9.toBitVec = lab
  r14 : s.regs.r14.toBitVec = ptn
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel

/-- Returned with `v` in `eax` and the caller's memory as it was. -/
def TFin {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (v : Nat) (st : MachineState) :
    Prop :=
  st.pc = ra ∧ st.data.rom = t.rom ∧
  SysV.Ret 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R) ra t
    st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v

/-! ## The entry -/

section Front
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
theorem push_spec (t : MachineData) (ra : Int64) (A : Mem 64 → Prop)
    (hcall : SysV.Call 200 A ra t) (habs : Absent naugraphBit 512 t.dmem)
    {P : MachineState → Prop}
    (hK : ∀ s bs vs, bs.length = 120 → NautyState.SavedOk t vs → Absent naugraphBit 512 s.dmem →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168 → s.df = false → s.rom = t.rom →
      (s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra A) →
      s.regs.rbp = t.regs.rdi → s.regs.r9 = t.regs.rsi → s.regs.r14 = t.regs.rdx →
      s.regs.r15.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32 → s.regs.r8 = t.regs.r8 →
      Eventually (step1 chunk052.toExecutable) P ⟨s, chunk052.toExecutable.addrOf 11⟩) :
    Eventually (step1 chunk052.toExecutable) P ⟨t, chunk052.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨bs, vs0, hbl, hm0⟩ := entry_mem hmem
  obtain ⟨F5, hF5⟩ := saved_load hm0 (i := 5) (by omega)
  have hr : t.regs.rsp.toBitVec = t.regs.rsp.toBitVec := rfl
  -- push %r15
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm1 := saved_store hm0 (i := 5) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize hdm1 : Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  have ha1 : Absent naugraphBit 512 dm1 := by
    rw [← hdm1]
    exact habs.store hF5 (Int.toBytes_length _ _) _
  obtain ⟨F4, hF4⟩ := saved_load hm1 (i := 4) (by omega)
  -- mov %rsi,%r9; mov %ecx,%r15d; push %r14
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm2 := saved_store hm1 (i := 4) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize hdm2 : Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  have ha2 : Absent naugraphBit 512 dm2 := by
    rw [← hdm2]
    exact ha1.store hF4 (Int.toBytes_length _ _) _
  obtain ⟨F3, hF3⟩ := saved_load hm2 (i := 3) (by omega)
  -- mov %rdx,%r14; push %r13
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm3 := saved_store hm2 (i := 3) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize hdm3 : Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  have ha3 : Absent naugraphBit 512 dm3 := by
    rw [← hdm3]
    exact ha2.store hF3 (Int.toBytes_length _ _) _
  obtain ⟨F2, hF2⟩ := saved_load hm3 (i := 2) (by omega)
  -- push %r12
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm4 := saved_store hm3 (i := 2) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize hdm4 : Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  have ha4 : Absent naugraphBit 512 dm4 := by
    rw [← hdm4]
    exact ha3.store hF2 (Int.toBytes_length _ _) _
  obtain ⟨F1, hF1⟩ := saved_load hm4 (i := 1) (by omega)
  -- push %rbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hm5 := saved_store hm4 (i := 1) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize hdm5 : Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  have ha5 : Absent naugraphBit 512 dm5 := by
    rw [← hdm5]
    exact ha4.store hF1 (Int.toBytes_length _ _) _
  obtain ⟨F0, hF0⟩ := saved_load hm5 (i := 0) (by omega)
  -- mov %rdi,%rbp; push %rbx
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  have hm6 := saved_store hm5 (i := 0) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize hdm6 : Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  have ha6 : Absent naugraphBit 512 dm6 := by
    rw [← hdm6]
    exact ha5.store hF0 (Int.toBytes_length _ _) _
  -- sub $0x78,%rsp
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = t.regs.rsp.toBitVec - 168 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', cellAddr]; bv_omega
  clear_value v; subst hv
  refine hK _ bs _ hbl ?_ ha6 rfl hdf rfl hm6 rfl rfl rfl ?_ rfl
  · simp [NautyState.SavedOk, upd]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rcx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ofNat32_toNat]
end Front

/-! ## The hint test and the scan -/

/-- `TArgs` with the partition first. -/
theorem targs_part {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R =
      PartAt lab ptn n level labv ptnv ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (ArgInt (r + 24) n ⋆ (GraphAt g M gw rows ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) := by
  unfold TArgs; ac_rfl

/-- `TArgs` with the `n` argument first. -/
theorem targs_n {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R =
      ArgInt (r + 24) n ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NaugraphAt dnSz dn ⋆
          (Heap ⋆ R)))))) := by
  unfold TArgs; ac_rfl

/-- `TArgs` with the `m` argument first. -/
theorem targs_m {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R =
      ArgInt (r + 16) M ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 24) n ⋆
        (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NaugraphAt dnSz dn ⋆
          (Heap ⋆ R)))))) := by
  unfold TArgs; ac_rfl

/-- A load of `ptn[i]` in the front part. -/
theorem ptn_load {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {dnSz dn : Int} {R : Mem 64 → Prop}
    (h : m =⋆ TFrame r bs vs ra (TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt ptnv i)).At (cellAddr 4 ptn i)) ⋆ F := by
  rw [TFrame.pull (targs_part ..)] at h
  obtain ⟨-, h⟩ := PartAt.elim h
  rw [sep_assoc, sep_comm_l (CellsAt 4 lab (arrInt labv) n)] at h
  exact CellsAt.load h hi

/-- A stack `int` argument in the front part, for a 4-byte load. -/
theorem arg_load {m : Mem 64} {a : BitVec 64} {x : Int} {F : Mem 64 → Prop}
    (h : m =⋆ ArgInt a x ⋆ F) :
    ∃ (bs : List UInt8) (F' : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 x ∧ (m =⋆ Eq (bs.At a) ⋆ F') :=
  StackInt.load h


theorem FAt.partOk {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat}
    {hint : Int} {M : Nat} {dnSz dn : Int} {R : Mem 64 → Prop} {bs : List UInt8}
    {vs : Nat → Int} {s : MachineData}
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs s) :
    PartOk n level labv ptnv := by
  have h := hf.mem
  rw [TFrame.pull (targs_part ..)] at h
  exact (PartAt.elim h).1

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
/-- `L409612`: `add $0x78, %rsp; xor %eax, %eax`, the `pop`s and `ret`: returns 0. -/
theorem exit0_spec (t : MachineData) (ra : Int64) (A : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (hbl : bs.length = 120) (hsl : NautyState.SavedOk t vs)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168) (hdf : s.df = false)
    (hmem : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra A) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = ra ∧ st.data.rom = s.rom ∧
      SysV.Ret 200 A ra t st.data ∧ st.data.regs.rax.toBitVec.setWidth 32 = 0#32)
      ⟨s, chunk052.toExecutable.addrOf 314⟩ := by
  obtain ⟨F0, h0⟩ := saved_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := saved_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := saved_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := saved_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := saved_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := saved_load hmem (i := 5) (by omega)
  obtain ⟨Fr, hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by
      simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, rfl, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hbl hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']; bv_omega
  · simp (config := { zetaDelta := true })

set_option maxRecDepth 100000 in
theorem a36 : chunk052.toExecutable.addrOf 36 = chunk052.toExecutable.addrOf 37 := by decide

/-- The scan's result: returned with `eax` the first position `k ≥ i` with `ptn[k] > level`, or
0 when there is none. -/
def ScanDone {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (i : Nat) (st : MachineState) :
    Prop :=
  ∃ k, i ≤ k ∧ k ≤ n ∧ (∀ y, i ≤ y → y < k → ptnv[y]! ≤ level) ∧ (k < n → level < ptnv[k]!) ∧
    TFin t ra rows g gw lab ptn labv ptnv level hint M dnSz dn R (if k < n then k else 0) st

set_option maxHeartbeats 4000000 in
/-- The scan loop at `L40920f` from position `i`. -/
theorem scan_loop {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (hbl : bs.length = 120) (hsl : NautyState.SavedOk t vs)
    (hn : n < 2 ^ 30) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptnv[x]! < 2 ^ 31) :
    ∀ d i (s : MachineData), n - i = d → i < n →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168 → s.df = false → s.rom = t.rom →
      (s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra
        (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)) →
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      s.regs.r14.toBitVec = cellAddr 4 ptn i →
      s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      Eventually (step1 chunk052.toExecutable)
        (ScanDone t ra rows g gw lab ptn labv ptnv level hint M dnSz dn R i)
        ⟨s, chunk052.toExecutable.addrOf 33⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i s hd hi hrsp hdf hrom hmem hrax hr14 hrbx hr15
  obtain ⟨Fp, hp⟩ := ptn_load hmem hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [hr14]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hps i hi
  have hcnd : (st.sf == st.of) = decide (ptnv[i]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat, hr15, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : ptnv[i]! ≤ level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    rename_i va sa vr sr
    have hva : va = BitVec.ofNat 32 (i+1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Nat.shiftRight_zero,
        BitVec.ofNat_toNat, hrax]
      bv_omega
    have hvr : vr = cellAddr 4 ptn (i+1) := by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0', hr14]
      bv_omega
    clear_value va vr; subst hva hvr
    sym => kstep 1; tactic =>
    rename_i vc sc
    have hz : (vc == BitVec.zero 32) = decide (i + 1 = n) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, hrbx]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, BitVec.setWidth_eq, setWidth_setWidth32, hrbx,
        BitVec.zero_eq]
      constructor <;> intro h <;> bv_omega
    sym => kstep 1; tactic =>
    simp only [hz]
    by_cases hin : i + 1 = n
    · simp only [hin, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (exit0_spec t ra _ bs vs hbl hsl _ hrsp hdf hmem)
      rintro st' ⟨hpc, hrm, hret, hrax'⟩
      refine ⟨n, by omega, Nat.le_refl _, fun y h1 h2 => by
          obtain rfl : y = i := by omega
          exact hle, fun h => absurd h (Nat.lt_irrefl _),
        hpc, by rw [hrm, hrom], hret, ?_⟩
      rw [hrax', if_neg (Nat.lt_irrefl _)]
    · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (ih (n - (i+1)) (by omega) (i+1) _ rfl (by omega)
        hrsp hdf hrom hmem (by simp only [setWidth_setWidth32]) rfl hrbx hr15)
      rintro st' ⟨k, hk1, hk2, hk3, hk4, hk5⟩
      refine ⟨k, by omega, hk2, fun y h1 h2 => ?_, hk4, hk5⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hle
      · exact hk3 y h1 h2
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [a36]
    refine eventually_weaken _ _ _ _ ?_ (exit_spec 37 (.inl rfl) t ra _ bs vs hbl hsl _ hrsp hdf hmem)
    rintro st' ⟨hpc, hrm, hret, hrax'⟩
    refine ⟨i, Nat.le_refl _, Nat.le_of_lt hi, fun y h1 h2 => absurd h2 (by omega), fun _ => by omega,
      hpc, by rw [hrm, hrom], hret, ?_⟩
    rw [hrax', ite_eq_left_iff.mpr (fun h => absurd hi h)]; exact hrax


/-- The hint starts a nontrivial cell (the first test of HexGraphIso's `targetcell`). -/
def HintOK (ptnv : Array Nat) (level : Nat) (hint : Int) : Prop :=
  hint ≥ 0 ∧ ptnv[hint.toNat]! > level ∧ (hint == 0 ∨ ptnv[hint.toNat - 1]! ≤ level)

theorem targetcell_hint {n : Nat} (rows : Array (VSet n)) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (h : HintOK ptnv level hint) :
    Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint = hint.toNat := by
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.targetcell; rw [if_pos h]

theorem targetcell_best {n : Nat} (rows : Array (VSet n)) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (h : ¬ HintOK ptnv level hint) (hl : level ≤ tcLevel) :
    Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.bestcell ⟨rows⟩ labv ptnv level := by
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.targetcell; rw [if_neg h, if_pos hl]

theorem targetcell_scan {n : Nat} (rows : Array (VSet n)) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (hs : ptnv.size = n) (hlast : ptnv[n - 1]! ≤ level)
    (h : ¬ HintOK ptnv level hint) (hl : tcLevel < level) (k : Nat) (hk : k ≤ n)
    (hy : ∀ y, y < k → ptnv[y]! ≤ level) (hkk : k < n → level < ptnv[k]!) :
    Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint =
      if k < n then k else 0 := by
  have hf := NautyVerified.Spec.Bestcell.findStart hs hlast n 0 k (by omega) (by omega) hk
    (fun y _ h => hy y h) hkk
  unfold HintOK at h; unfold Hex.GraphIso.Nauty.targetcell; rw [if_neg h, if_neg (by omega)]
  unfold Hex.GraphIso.Nauty.cells
  revert hf
  cases (Hex.GraphIso.Nauty.cells.go ptnv level n n 0).find? (fun (c1, c2) => c1 ≠ c2) with
  | none => intro hf; split at hf <;> simp_all <;> omega
  | some c => intro hf; split at hf <;> simp_all


set_option maxHeartbeats 4000000 in
/-- `L4091f2` (`level > tc_level`, no usable hint): the scan from 0 returns `targetcell`. -/
theorem scan_start {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hh : ¬ HintOK ptnv level hint) (hl : tcLevel < level) :
    Eventually (step1 chunk052.toExecutable)
      (TFin t ra rows g gw lab ptn labv ptnv level hint M dnSz dn R
        (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint))
      ⟨s, chunk052.toExecutable.addrOf 22⟩ := by
  have hpo := hf.partOk
  have hn0 := hb.n0
  have hnl := hb.nlt
  sym => kstep 3; tactic =>
  rename_i v0 _ vt _
  have hv0 : v0 = 0#32 := by simp (config := { zetaDelta := true })
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, BitVec.and_self]
  clear_value v0 vt; subst hv0 hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp only [BitVec.toNat_ofNat]; omega
  simp only [hz, hs]
  sym => kstep 1; tactic =>
  simp only [ite_True']
  sym => kstep 0; tactic =>
  refine eventually_weaken _ _ _ _ ?_ (scan_loop t ra rows g gw lab ptn labv ptnv level hint M dnSz
    dn R bs vs hf.bsLen hf.saved hnl hb.levlt hpo.ptnSmall n 0 _ (Nat.sub_zero n) hn0 hf.rsp hf.df
    hf.rom hf.mem rfl (by rw [hf.r14]; simp [cellAddr]) hrbx hf.r15)
  rintro st ⟨k, -, hk2, hk3, hk4, hk5⟩
  rwa [targetcell_scan rows labv ptnv level tcLevel hint hpo.ptnSize hpo.ptnLast hh hl k hk2
    (fun y hy => hk3 y (Nat.zero_le _) hy) hk4]
end

/-! ## The hint cases -/

section
attribute [local instance] chunk052_layout

theorem targs_hint {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R =
      ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
        (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NaugraphAt dnSz dn ⋆
          (Heap ⋆ R)))))) := rfl

theorem msb_ofInt32_neg {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 0) :
    (BitVec.ofInt 32 x).msb = true := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  simp only [decide_eq_true_eq]
  rw [Int.bmod_def]; split <;> omega

/-- The front part's outcome: returned with `targetcell`, or at `L409237` (the allocations of
the inlined `bestcell`) with the front state, `ebx = n`, and `targetcell = bestcell`. -/
def FrontPost {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (st : MachineState) : Prop :=
  TFin t ra rows g gw lab ptn labv ptnv level hint M dnSz dn R
    (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint) st ∨
  (st.pc = chunk052.toExecutable.addrOf 52 ∧
    FAt t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs st.data ∧
    st.data.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
    Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.bestcell ⟨rows⟩ labv ptnv level)

set_option maxHeartbeats 4000000 in
/-- `L4091ed`: no usable hint; `level ≤ tc_level` goes to the allocations, else the scan. -/
theorem from19 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hh : ¬ HintOK ptnv level hint) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs)
      ⟨s, chunk052.toExecutable.addrOf 19⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  sym => kstep 2; tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 level - BitVec.ofNat 32 tcLevel := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat, hf.r15,
      hf.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hf.r15, hf.r8]
  rw [cond_le32]
  simp only [toInt_ofNat32 hlv, toInt_ofNat32 htc, Int.ofNat_le]
  by_cases hl : level ≤ tcLevel
  · simp only [hl, decide_true, ite_True']
    exact .done _ (.inr ⟨rfl, ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hf.mem,
      hf.rbp, hf.r9, hf.r14, hf.r15, hf.r8⟩, hrbx, targetcell_best rows labv ptnv level tcLevel
      hint hh hl⟩)
  · simp only [hl, decide_false, ite_False']
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ (fun _ h => .inl h) (scan_start t ra rows g gw lab ptn labv
      ptnv level tcLevel hint M dnSz dn R bs vs _ hb ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen,
      hf.saved, hf.mem, hf.rbp, hf.r9, hf.r14, hf.r15, hf.r8⟩ hrbx hh (by omega))


set_option maxHeartbeats 4000000 in
/-- `jle L409214` at index 49: the hint `h > 0` starts a cell iff `ptn[h-1] ≤ level`. -/
theorem at49 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (h M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel h)
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hhn : h < n) (h0 : h ≠ 0)
    (hgt : level < ptnv[h]!)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hcond : ((s.status.sf != s.status.of) || s.status.zf) = decide (ptnv[h - 1]! ≤ level)) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs)
      ⟨s, chunk052.toExecutable.addrOf 49⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  have hnot : ¬ HintOK ptnv level (h : Int) → ¬ ptnv[h - 1]! ≤ level → True := fun _ _ => trivial
  clear hnot
  sym => kstep 1; tactic =>
  simp only [hcond]
  by_cases hle : ptnv[h - 1]! ≤ level
  · simp only [hle, decide_true, ite_True']
    sym => kstep 0; tactic =>
    rw [a36]
    refine eventually_weaken _ _ _ _ ?_ (exit_spec 37 (.inl rfl) t ra _ bs vs hf.bsLen hf.saved _
      hf.rsp hf.df hf.mem)
    rintro st ⟨hpc, hrm, hret, hrax'⟩
    refine .inl ⟨hpc, by rw [hrm, hf.rom], hret, ?_⟩
    rw [hrax', targetcell_hint rows labv ptnv level tcLevel _ ⟨by simp, by simpa using hgt,
      Or.inr (by simpa using hle)⟩]
    simpa using hrax
  · simp only [hle, decide_false, Bool.false_eq_true, ite_False']
    have hh : ¬ HintOK ptnv level (h : Int) := by
      rintro ⟨-, -, h1 | h1⟩
      · simp at h1; omega
      · simp at h1; omega
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    rename_i vc _
    have hvc : vc = BitVec.ofNat 32 level - BitVec.ofNat 32 tcLevel := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat, hf.r15,
        hf.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value vc; subst hvc
    sym => kstep 1; tactic =>
    simp only [ofNat32_toNat, hf.r15, hf.r8]
    rw [cond_g32]
    simp only [toInt_ofNat32 hlv, toInt_ofNat32 htc, Int.ofNat_lt]
    by_cases hl : tcLevel < level
    · simp only [hl, decide_true, ite_True']
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => .inl h) (scan_start t ra rows g gw lab ptn labv
        ptnv level tcLevel h M dnSz dn R bs vs _ hb ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen,
        hf.saved, hf.mem, hf.rbp, hf.r9, hf.r14, hf.r15, hf.r8⟩ hrbx hh hl)
    · simp only [hl, decide_false, ite_False']
      sym => kstep 0; tactic =>
      exact .done _ (.inr ⟨rfl, ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hf.mem,
        hf.rbp, hf.r9, hf.r14, hf.r15, hf.r8⟩, hrbx, targetcell_best rows labv ptnv level tcLevel
        _ hh (by omega)⟩)

set_option maxHeartbeats 4000000 in
/-- `jg L409223` at index 18, the hint `h` in range. -/
theorem at18 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (h M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel h)
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hhn : h < n)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * h))
    (hcond : (!s.status.zf && (s.status.sf == s.status.of)) = decide (level < ptnv[h]!)) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs)
      ⟨s, chunk052.toExecutable.addrOf 18⟩ := by
  sym => kstep 1; tactic =>
  simp only [hcond]
  by_cases hgt : level < ptnv[h]!
  · simp only [hgt, decide_true, ite_True']
    have hnl := hb.nlt
    have hlv := hb.levlt
    have hpo := hf.partOk
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 h := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.and_self, BitVec.setWidth_eq, hrax]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 32 h == BitVec.zero 32) = decide (h = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    by_cases h0 : h = 0
    · subst h0
      simp only [decide_true]
      sym => kstep 1; tactic =>
      simp only [ite_True']
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (exit0_spec t ra _ bs vs hf.bsLen hf.saved _ hf.rsp hf.df
        hf.mem)
      rintro st ⟨hpc, hrm, hret, hrax'⟩
      refine .inl ⟨hpc, by rw [hrm, hf.rom], hret, ?_⟩
      rw [hrax', targetcell_hint rows labv ptnv level tcLevel _ ⟨by simp, by simpa using hgt,
        Or.inl rfl⟩]
      rfl
    · simp only [h0, decide_false]
      sym => kstep 1; tactic =>
      simp only [ite_False']
      sym => kstep 0; tactic =>
      obtain ⟨Fq, hq⟩ := ptn_load hf.mem (i := h - 1) (by omega)
      have hpc := hpo.ptnSmall (h - 1) (by omega)
      have hval : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt ptnv (h - 1)))) =
          BitVec.ofNat 32 ptnv[h - 1]! := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
      have hbpl : (Int.toBytes 4 (arrInt ptnv (h - 1))).length = 4 := Int.toBytes_length _ _
      generalize Int.toBytes 4 (arrInt ptnv (h - 1)) = bp at hq hval hbpl
      generalize hpvd : ptnv[h - 1]! = pv at hval hpc
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hq ?_
        kaddr
        rw [hf.r14, hrcx]
        simp only [cellAddr, show (-4 : Int64).toInt = -4 by decide]
        rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (-4) = -4#64 from rfl, BitVec.mul_one,
          show 4 * h = 4 * (h - 1) + 4 by omega, BitVec.ofNat_add]
        bv_omega
      case h_len => exact hbpl
      kstep 0
      tactic =>
      rename_i vm sm
      have hvm : vm = BitVec.ofNat 32 pv - BitVec.ofNat 32 level := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat, hf.r15,
          hval]
      clear_value vm; subst hvm
      refine at49 t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs _ hb
        ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hf.mem, hf.rbp, hf.r9, hf.r14,
          hf.r15, hf.r8⟩ hrbx hhn h0 hgt hrax ?_
      simp (config := { zetaDelta := true }) only [ofNat32_toNat, hf.r15, hval]
      rw [cond_le32, toInt_ofNat32 hpc, toInt_ofNat32 hlv, ← hpvd]
      simp only [Int.ofNat_le]
  · simp only [hgt, decide_false, ite_False']
    sym => kstep 0; tactic =>
    exact from19 t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs _ hb hf hrbx
      (fun hk => hgt hk.2.1)

set_option maxHeartbeats 4000000 in
/-- From after the pushes: the hint tests. -/
theorem front_spec {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs s) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs)
      ⟨s, chunk052.toExecutable.addrOf 11⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  have hpo := hf.partOk
  have hm1 := hf.mem
  rw [TFrame.pull (targs_hint ..)] at hm1
  obtain ⟨bh, Fh, hbh, hbvh, hmh⟩ := arg_load hm1
  have hm2 := hf.mem
  rw [TFrame.pull (targs_n ..)] at hm2
  obtain ⟨bn, Fnn, hbn, hbvn, hmn⟩ := arg_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hmh ?_
    kaddr; rw [hf.rsp, show (176 : Int64).toInt = 176 by decide]; bv_omega
  case h_len => exact hbh
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hmn ?_
    kaddr; rw [hf.rsp, show (192 : Int64).toInt = 192 by decide]; bv_omega
  case h_len => exact hbn
  kstep 0
  tactic =>
  simp only [hbvh, hbvn]
  have hrbx : (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))).setWidth 32 = BitVec.ofNat 32 n := by
    rw [setWidth_setWidth32, BitVec.ofInt_natCast]
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofInt 32 hint := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      setWidth_setWidth32, BitVec.and_self, BitVec.setWidth_eq]
  clear_value vt; subst hvt
  by_cases hneg : hint < 0
  · rw [msb_ofInt32_neg hb.hintge hneg]
    sym => kstep 1; tactic =>
    simp only [ite_True']
    sym => kstep 0; tactic =>
    exact from19 t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs _ hb
      ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hf.mem, hf.rbp, hf.r9, hf.r14,
        hf.r15, hf.r8⟩ hrbx (fun h => by have := h.1; omega)
  · obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ hint)
    have hhn : h < n := by have := hb.hintlt; omega
    have hnl := hb.nlt
    rw [BitVec.ofInt_natCast]
    have hms : (BitVec.ofNat 32 h).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp only [BitVec.toNat_ofNat]; omega
    rw [hms]
    obtain ⟨Fp, hp⟩ := ptn_load hf.mem hhn
    have hpc := hpo.ptnSmall h hhn
    have hval : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt ptnv h))) =
        BitVec.ofNat 32 ptnv[h]! := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
    have hbpl : (Int.toBytes 4 (arrInt ptnv h)).length = 4 := Int.toBytes_length _ _
    generalize Int.toBytes 4 (arrInt ptnv h) = bp at hp hval hbpl
    generalize hpvd : ptnv[h]! = pv at hval hpc
    sym => kstep 1; tactic =>
    simp only [ite_False']
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine sep_at_eq' hp ?_
      kaddr
      rw [hf.r14]
      simp only [cellAddr, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
        Fn.signExtend_ofNat32 (show h < 2 ^ 31 by omega)]
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact hbpl
    kstep 0
    tactic =>
    rename_i vm sm
    have hvm : vm = BitVec.ofNat 32 pv - BitVec.ofNat 32 level := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat, hf.r15, hval]
    clear_value vm; subst hvm
    simp only [address_size, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
      ofInt_disp_zero, BitVec.add_zero]
    have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 h)).toNat) =
        BitVec.ofNat 64 h := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
        Fn.signExtend_ofNat32 (show h < 2 ^ 31 by omega)]
    have hrc : 0#64 + BitVec.ofNat 64 h * BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 (4 * h) := by
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega
    rw [hsx, hrc]
    refine at18 t ra rows g gw lab ptn labv ptnv level tcLevel h M dnSz dn R bs vs _ hb
      ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hf.mem, hf.rbp, hf.r9, hf.r14,
        hf.r15, hf.r8⟩ hrbx hhn (setWidth_setWidth32 _) rfl ?_
    simp (config := { zetaDelta := true }) only [ofNat32_toNat, hf.r15, hval]
    rw [cond_g32, toInt_ofNat32 hpc, toInt_ofNat32 hlv, ← hpvd]
    simp only [Int.ofNat_lt]
end

/-! ## The allocations -/

theorem naugraphBit_inRom : InRom denseImage.romMem naugraphBit 512 :=
  RomCells.inRom dense_bitTbl

/-! ## The allocations: memory -/

/-- `TArgs` with naugraph.c's part `G` and the rest `F`. -/
def XArgs {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G F : Mem 64 → Prop) : Mem 64 → Prop :=
  ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
    (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (G ⋆ F)))))

theorem cargs_x {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (b : NaugraphF → Int) (F : Mem 64 → Prop) :
    CArgs r rows g gw lab ptn labv ptnv level hint M b F =
      XArgs r rows g gw lab ptn labv ptnv level hint M (NgOpen b) F := rfl

theorem xargs_pull {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G F : Mem 64 → Prop) :
    XArgs r rows g gw lab ptn labv ptnv level hint M G F =
      G ⋆ XArgs r rows g gw lab ptn labv ptnv level hint M emp F := by
  unfold XArgs; rw [emp_sep]; ac_rfl

theorem xargs_heap {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) :
    XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R) =
      Heap ⋆ XArgs r rows g gw lab ptn labv ptnv level hint M G R := by
  unfold XArgs; ac_rfl

theorem targs_ng {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R =
      NaugraphAt dnSz dn ⋆ XArgs r rows g gw lab ptn labv ptnv level hint M emp (Heap ⋆ R) := by
  unfold TArgs XArgs; rw [emp_sep]; ac_rfl

theorem ng_body (b : NaugraphF → Int) :
    (naugraphR.At b ⋆ DynBlock 4 (b .bucketSz) (b .bucket) ⋆
      DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) =
      NgOpen b := by
  unfold NgOpen; ac_rfl

/-- Open naugraph.c's statics. -/
theorem open_ng {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {dnSz dn : Int} {R : Mem 64 → Prop}
    (h : m =⋆ TFrame r bs vs ra (TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R)) :
    ∃ b : NaugraphF → Int, b .dnworkSz = dnSz ∧ b .dnwork = dn ∧
      m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (NgOpen b)
        (Heap ⋆ R)) := by
  rw [TFrame.pull (targs_ng ..)] at h
  obtain ⟨m1, m2, hu, hd, ⟨b, h1, h2, hb⟩, hr⟩ := h
  refine ⟨b, h1, h2, ?_⟩
  rw [TFrame.pull (xargs_pull ..)]
  rw [ng_body] at hb
  exact ⟨m1, m2, hu, hd, hb, hr⟩

/-- Close naugraph.c's statics. -/
theorem close_ng {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {dnSz dn : Int} {R : Mem 64 → Prop} {b : NaugraphF → Int} (h1 : b .dnworkSz = dnSz)
    (h2 : b .dnwork = dn)
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (NgOpen b)
        (Heap ⋆ R))) :
    m =⋆ TFrame r bs vs ra (TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R) := by
  rw [TFrame.pull (xargs_pull ..)] at h
  obtain ⟨m1, m2, hu, hd, hb, hr⟩ := h
  rw [TFrame.pull (targs_ng ..)]
  rw [← ng_body] at hb
  exact ⟨m1, m2, hu, hd, ⟨b, h1, h2, hb⟩, hr⟩

/-- The locals, saved registers, return address and arguments: the frame without the 32 bytes
below. -/
def Rest (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64) (A : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Locals r bs ⋆ (Saved r vs ⋆ (RetCell ra r ⋆ A))

/-- The frame at a `call`: the return-address slot, the callee's 24 bytes, the rest. -/
theorem tframe_call (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (A : Mem 64 → Prop) :
    TFrame r bs vs ra A = Owned 8 (r - 176) ⋆ (Reserve 24 (r - 176) ⋆ Rest r bs vs ra A) := by
  unfold TFrame Rest Reserve
  rw [show (32 : Nat) = 24 + 8 from rfl, Owned.split 24 8 _ (by omega),
    show r - 176 - BitVec.ofNat 64 24 = r - 200 by bv_omega,
    show r - 200 + BitVec.ofNat 64 24 = r - 176 by bv_omega]
  ac_rfl

/-- The zero `Reserve`. -/
theorem reserve0 (a : BitVec 64) : Reserve 0 a = emp := by simp [Reserve]

/-- The heap, the statics part `G`, the frame. -/
theorem frame_heap {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) :
    TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)) =
      Heap ⋆ (G ⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M emp R)) := by
  unfold TFrame XArgs; rw [emp_sep]; ac_rfl

/-- A part `P` of the statics' part goes to the heap. -/
theorem absorb_g {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {P G R : Mem 64 → Prop}
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (P ⋆ G)
      (Heap ⋆ R))) :
    m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)) := by
  rw [frame_heap] at h ⊢
  generalize TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M emp R) = T at h ⊢
  rw [sep_assoc, ← sep_assoc Heap] at h
  exact Heap.absorb h

/-- Statics without `workperm`'s block. -/
def GP (b : NaugraphF → Int) : Mem 64 → Prop :=
  naugraphR.At b ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 8 (b .worksetSz) (b .workset))

/-- Statics without `workset`'s block. -/
def GS (b : NaugraphF → Int) : Mem 64 → Prop :=
  naugraphR.At b ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
    DynBlock 4 (b .workpermSz) (b .workperm))

/-- Statics without `bucket`'s block. -/
def GB (b : NaugraphF → Int) : Mem 64 → Prop :=
  naugraphR.At b ⋆ (DynBlock 4 (b .workpermSz) (b .workperm) ⋆
    DynBlock 8 (b .worksetSz) (b .workset))

theorem ng_P (b : NaugraphF → Int) :
    NgOpen b = DynBlock 4 (b .workpermSz) (b .workperm) ⋆ GP b := by
  unfold NgOpen GP; ac_rfl

theorem ng_S (b : NaugraphF → Int) :
    NgOpen b = DynBlock 8 (b .worksetSz) (b .workset) ⋆ GS b := by
  unfold NgOpen GS; ac_rfl

theorem ng_B (b : NaugraphF → Int) :
    NgOpen b = DynBlock 4 (b .bucketSz) (b .bucket) ⋆ GB b := by
  unfold NgOpen GB; ac_rfl

/-- The facts of a block in the statics. -/
theorem dyn_facts {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {G F : Mem 64 → Prop} {k : Nat} {cap p : Int}
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (DynBlock k cap p ⋆ G) F)) (hk : 0 < k) :
    0 ≤ cap ∧ cap ≤ 2 ^ 47 := by
  rw [TFrame.pull (xargs_pull ..), sep_assoc] at h
  obtain ⟨m1, m2, -, -, hb, -⟩ := h
  refine ⟨hb.cap_nonneg, ?_⟩
  rcases hb.2.1 with h0 | ⟨hp, hb'⟩
  · have := hb.cap_nonneg; omega
  · have h1 : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    have : ((cap.toNat : Nat) : Int) ≤ (k : Int) * (cap.toNat : Int) := by exact_mod_cast h1
    have := Int.toNat_of_nonneg hb.cap_nonneg
    omega

/-- naugraph.c's statics to the front. -/
theorem frame_ng {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (b : NaugraphF → Int) (G F : Mem 64 → Prop) :
    TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (naugraphR.At b ⋆ G) F) =
      naugraphR.At b ⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G F) := by
  rw [TFrame.pull (xargs_pull ..), TFrame.pull (xargs_pull r rows g gw lab ptn labv ptnv level hint M G F),
    sep_assoc]

/-- In the allocations, with entry state `t`: the frame and arguments with the statics' part
`G` and the rest `Heap ⋆ R`, and the registers holding `g` (`rbp`), `ptn` (`r14`), `level`
(`r15d`), `n` (`ebx`). -/
structure XS {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 168
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra
    (XArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R))
  rbp : s.regs.rbp.toBitVec = g
  r14 : s.regs.r14.toBitVec = ptn
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n

/-- At the entry of `free` or `nauty_zalloc` called from the allocations, returning to `ret`. -/
structure CallSt {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 176
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent naugraphBit 512 s.dmem
  bsLen : bs.length = 120
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ RetCell ret (t.regs.rsp.toBitVec - 176) ⋆ (Reserve 24 (t.regs.rsp.toBitVec - 176) ⋆
    Rest t.regs.rsp.toBitVec bs vs ra
      (XArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)))
  rbp : s.regs.rbp.toBitVec = g
  r14 : s.regs.r14.toBitVec = ptn
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n

theorem rest_heap {n : Nat} (r : BitVec 64) (bs : List UInt8) (vs : Nat → Int) (ra : Int64)
    (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) :
    Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)) =
      Heap ⋆ Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G R) := by
  unfold Rest XArgs; ac_rfl

/-- Back from a call that kept memory. -/
theorem ret_same {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra ret : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {G R : Mem 64 → Prop}
    (h : m =⋆ RetCell ret (r - 176) ⋆ (Reserve 24 (r - 176) ⋆
      Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)))) :
    m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R)) := by
  rw [tframe_call]
  exact sep_mono (fun _ h => (⟨_, Int.toBytes_length _ _, h⟩ : Owned 8 _ _)) (fun _ h => h) h

/-- Back from `nauty_zalloc` with the new zero cells. -/
theorem ret_zalloc {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {G R Z : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (r - 176) ⋆ (Reserve 24 (r - 176) ⋆ (Heap ⋆ (Z ⋆
      Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G R))))) :
    m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (Z ⋆ G)
      (Heap ⋆ R)) := by
  rw [tframe_call]
  have e : (Heap ⋆ (Z ⋆ Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M G R))) =
      Rest r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M (Z ⋆ G) (Heap ⋆ R)) := by
    unfold Rest XArgs; ac_rfl
  rwa [e] at h

theorem XS.congr {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {G R : Mem 64 → Prop} {bs : List UInt8} {vs : Nat → Int}
    {s s' : MachineData} (h : XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s)
    (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.df = s.df) (e3 : s'.rom = s.rom)
    (e4 : s'.dmem = s.dmem) (e5 : s'.regs.rbp = s.regs.rbp) (e6 : s'.regs.r14 = s.regs.r14)
    (e7 : s'.regs.r15 = s.regs.r15) (e8 : s'.regs.rbx = s.regs.rbx) :
    XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s' :=
  ⟨e1 ▸ h.rsp, e2 ▸ h.df, e3 ▸ h.rom, e4 ▸ h.absent, h.bsLen, h.saved, e4 ▸ h.mem, e5 ▸ h.rbp,
    e6 ▸ h.r14, e7 ▸ h.r15, e8 ▸ h.rbx⟩

theorem XS.mem' {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {G G' R : Mem 64 → Prop} {bs : List UInt8} {vs : Nat → Int}
    {s : MachineData} (h : XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s)
    (hm : s.dmem =⋆ TFrame t.regs.rsp.toBitVec bs vs ra
      (XArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M G' (Heap ⋆ R))) :
    XS t ra rows g gw lab ptn labv ptnv level hint M G' R bs vs s :=
  ⟨h.rsp, h.df, h.rom, h.absent, h.bsLen, h.saved, hm, h.rbp, h.r14, h.r15, h.rbx⟩

theorem locals_st {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int} {ra : Int64}
    {A : Mem 64 → Prop} {x : BitVec 64} {k : Nat} {v : Int} (hd : m.storeInt x k v = m')
    (h : m =⋆ TFrame r bs vs ra A) (hbl : bs.length = 120) {o : Nat} (hok : o + k ≤ 120)
    (hx : x = r - 168 + BitVec.ofNat 64 o) :
    m' =⋆ TFrame r (setW bs o (Int.toBytes k v)) vs ra A := by
  subst hd; exact locals_store h hbl hok hx v

theorem abs_st {m m' : Mem 64} {x x' : BitVec 64} {k : Nat} {v : Int} {bs : List UInt8}
    {F : Mem 64 → Prop} (hd : m.storeInt x k v = m')
    (habs : Absent naugraphBit 512 m) (h : m =⋆ Eq (bs.At x') ⋆ F) (hl : bs.length = k)
    (hx : x = x') : Absent naugraphBit 512 m' := by
  subst hd hx; exact habs.store h hl v

theorem tc_rip (A d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 A.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 d.toInt) =
      (A + d).toBitVec := by
  simp

theorem sext_n {x : UInt64} {n : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 x.toNat) = BitVec.ofNat 64 n := by
  rw [ofNat32_toNat, h, Fn.signExtend_ofNat32 hn]

section
attribute [local instance] chunk052_layout

set_option maxRecDepth 100000 in
theorem c52_358 : chunk052.toExecutable.addrOf 358 + -30853 = 0x401e20 := by decide

set_option maxRecDepth 100000 in
theorem c52_64 : chunk052.toExecutable.addrOf 64 + -29256 = 0x402020 := by decide

/-- The outcomes of `workperm`'s size test (`L409237`): large enough (to `L40927d`), empty (to
`L40924f`, the old block given up), or `free` called on the old block (returning to `L4096a5`, the
old block given up, `r9` saved at offset 8). -/
def QP {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (st : MachineState) : Prop :=
  (st.pc = chunk052.toExecutable.addrOf 68 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs st.data ∧
    st.data.regs.r9.toBitVec = lab ∧ (n : Int) ≤ b .workpermSz) ∨
  (st.pc = chunk052.toExecutable.addrOf 59 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (GP b) R bs vs st.data ∧
    st.data.regs.r9.toBitVec = lab ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 n) ∨
  (st.pc = 0x401e20 ∧
    CallSt t ra rows g gw lab ptn labv ptnv level hint M (GP b) R
      (setW bs 8 (Int.toBytes 8 lab.toInt)) vs (chunk052.toExecutable.addrOf 358) st.data ∧
    st.data.regs.r12.toBitVec = BitVec.ofNat 64 n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem p52 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable)
      (QP t ra rows g gw lab ptn labv ptnv level hint M R b bs vs)
      ⟨s, chunk052.toExecutable.addrOf 52⟩ := by
  have hm := hx.mem
  rw [ng_P] at hm
  obtain ⟨hc0, hc1⟩ := dyn_facts hm (by omega)
  have hm2 := hx.mem
  unfold NgOpen at hm2
  rw [frame_ng] at hm2
  have hl := naugraphR.load hm2 .workpermSz
  have hw : naugraphR.width .workpermSz = 8 := rfl
  rw [hw] at hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have hcap : BitVec.ofInt 64 (b .workpermSz) = BitVec.ofNat 64 (b .workpermSz).toNat := by
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  rw [hcap]
  have hcn := hc1
  generalize hcw : (b .workpermSz).toNat = cw at hcap
  have hcw' : (cw : Int) = b .workpermSz := by rw [← hcw, Int.toNat_of_nonneg hc0]
  sym => kstep 2; tactic =>
  simp only [sext_n hx.rbx (show n < 2 ^ 31 by omega)]
  rename_i vs1 _
  have hv : vs1 = BitVec.ofNat 64 n - BitVec.ofNat 64 cw := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sext_n hx.rbx (show n < 2 ^ 31 by omega)]
  clear_value vs1; subst hv
  have hcwl : cw ≤ 2 ^ 47 := by omega
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sext_n hx.rbx (show n < 2 ^ 31 by omega)]
  rw [jbe_cond _ cw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hle : n ≤ cw
  · simp only [hle, decide_true, ite_True']
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl, hr9, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 cw := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 64 cw == BitVec.zero 64) = decide (cw = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    by_cases hc : cw = 0
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_False']
      sym => kstep 0; tactic =>
      refine .done _ (.inr (.inl ⟨rfl, (hx.mem' (absorb_g hm)).congr rfl rfl rfl rfl rfl rfl rfl rfl,
        hr9, ?_⟩))
      first | rfl | exact sext_n hx.rbx (by omega)
    · simp only [hc, decide_false, Bool.not_false, ite_True']
      sym => kstep 0; tactic =>
      have hl2 := naugraphR.load hm2 .workperm
      rw [show naugraphR.width .workperm = 8 from rfl] at hl2
      obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine sep_at_eq' hl2 ?_
        simp only [address_size, tc_rip]
        decide
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hw8 ?_
        kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
      case h_len => tactic => simp [window, XS.bsLen hx]
      kstep 0
      tactic =>
      generalize hd3 : Mem.storeInt s.dmem _ 8 _ = dm3
      have hm3 := locals_st hd3 hx.mem hx.bsLen (o := 8) (by omega)
        (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
      have hab3 := abs_st hd3 hx.absent hw8 (by simp [window, XS.bsLen hx])
        (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
      clear hd3
      rw [ng_P] at hm3
      have hm4 := absorb_g hm3
      rw [tframe_call] at hm4
      obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm4
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hm5 ?_
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      case h_len => exact hb8
      kstep 0
      tactic =>
      rename_i rsp'
      have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      clear_value rsp'; subst hrsp'
      have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
        (chunk052.toExecutable.addrOf 358).toBitVec.toInt
      have hab6 := hab3.store hm5 hb8 (chunk052.toExecutable.addrOf 358).toBitVec.toInt
      rw [hr9] at hm6
      refine .done _ (.inr (.inr ⟨c52_358, ⟨rfl, hx.df, hx.rom, hab6,
        (by rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen),
        hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, ?_⟩))
      first | rfl | exact sext_n hx.rbx (by omega)

theorem window_lab {bs : List UInt8} (hbl : bs.length = 120) (lab : BitVec 64) (o : Nat)
    (ho : o + 8 ≤ 120) :
    window (setW bs o (Int.toBytes 8 lab.toInt)) o 8 = Int.toBytes 8 lab.toInt := by
  have := window_setW_self (bs := bs) (o := o) (xs := Int.toBytes 8 lab.toInt)
    (by rw [Int.toBytes_length, hbl]; omega)
  rwa [Int.toBytes_length] at this

set_option maxHeartbeats 4000000 in
/-- `L4096a5`, back from `free`: `r9` from offset 8, to `L40924f`. -/
theorem p358 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GP b) R bs vs s)
    (hw : window bs 8 8 = Int.toBytes 8 lab.toInt) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 59 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M (GP b) R bs vs st.data ∧
      st.data.regs.r9.toBitVec = lab ∧ st.data.regs.r12 = s.regs.r12)
      ⟨s, chunk052.toExecutable.addrOf 358⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
  rw [hw] at hw8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl, ?_, rfl⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

theorem ng_st {m m' : Mem 64} {x : BitVec 64} {v : Int} {b : NaugraphF → Int}
    {F : Mem 64 → Prop} (f : NaugraphF) (hd : m.storeInt x 8 v = m')
    (h : m =⋆ naugraphR.At b ⋆ F) (hw : naugraphR.width f = 8) (hx : x = naugraphR.addr f) :
    m' =⋆ naugraphR.At (setF b f v) ⋆ F := by
  subst hd hx; have := naugraphR.store h f v; rwa [hw] at this

theorem ng_abs {m m' : Mem 64} {x : BitVec 64} {v : Int} {b : NaugraphF → Int}
    {F : Mem 64 → Prop} (f : NaugraphF) (hd : m.storeInt x 8 v = m')
    (habs : Absent naugraphBit 512 m)
    (h : m =⋆ naugraphR.At b ⋆ F) (hw : naugraphR.width f = 8) (hx : x = naugraphR.addr f) :
    Absent naugraphBit 512 m' := by
  have hl := naugraphR.load h f
  rw [hw] at hl
  exact abs_st hd habs hl (Int.toBytes_length _ _) hx

/-- The zero cells `nauty_zalloc` gave, as a work-array block of `c` cells. -/
theorem dyn_of_cells {k c p : Nat} {m : Mem 64} (h : CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c m)
    (hp : p + k * c ≤ 2 ^ 47) : DynBlock k (c : Int) (p : Int) m :=
  DynBlock.intro (by omega) (.inr ⟨by omega, by rw [Int.toNat_natCast]; exact_mod_cast hp⟩)
    (by rw [Int.toNat_natCast, BitVec.ofInt_natCast]; exact CellsAt.owned k _ _ c m (by omega) h)

/-- `workperm = p` after `nauty_zalloc`: the statics whole again. -/
theorem p64_mem {n : Nat} {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NaugraphF → Int} {x : BitVec 64} {v : Int} {p c : Nat}
    (hd : m.storeInt x 8 v = m')
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GP b) F))
    (habs : Absent naugraphBit 512 m)
    (hx : x = naugraphR.addr .workperm) (hv : v = p) (hc : b .workpermSz = c)
    (hp : p + 4 * c ≤ 2 ^ 47) :
    (m' =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (NgOpen (setF b .workperm p)) F)) ∧ Absent naugraphBit 512 m' := by
  subst hv
  have e : (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GP b) =
      naugraphR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆
        (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold GP; ac_rfl
  rw [e, frame_ng] at h
  refine ⟨?_, ng_abs .workperm hd habs h rfl hx⟩
  have h2 := ng_st .workperm hd h rfl hx
  rw [← frame_ng] at h2
  have e2 : NgOpen (setF b .workperm p) = naugraphR.At (setF b .workperm p) ⋆
      (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ (DynBlock 4 (c : Int) (p : Int) ⋆
        DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold NgOpen
    rw [setF_ne b _ (show NaugraphF.bucketSz ≠ .workperm by decide),
      setF_ne b _ (show NaugraphF.bucket ≠ .workperm by decide),
      setF_ne b _ (show NaugraphF.workpermSz ≠ .workperm by decide),
      setF_ne b _ (show NaugraphF.worksetSz ≠ .workperm by decide),
      setF_ne b _ (show NaugraphF.workset ≠ .workperm by decide), setF_self, hc]
  rw [e2]
  rw [TFrame.pull (xargs_pull ..)] at h2 ⊢
  refine sep_mono (fun m0 h0 => ?_) (fun _ h => h) h2
  obtain ⟨m1, m2, hu, hd', h1, m3, m4, hu', hd'', h3, h4⟩ := h0
  refine ⟨m1, m2, hu, hd', h1, ?_⟩
  have h5 : (DynBlock 4 (c : Int) (p : Int) ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
      DynBlock 8 (b .worksetSz) (b .workset))) m2 :=
    ⟨m3, m4, hu', hd'', dyn_of_cells h3 hp, h4⟩
  have e3 : (DynBlock 4 (c : Int) (p : Int) ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
      DynBlock 8 (b .worksetSz) (b .workset))) = (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
      (DynBlock 4 (c : Int) (p : Int) ⋆ DynBlock 8 (b .worksetSz) (b .workset))) := by ac_rfl
  rwa [e3] at h5

theorem gp_set (b : NaugraphF → Int) (f : NaugraphF) (v : Int) (h1 : f ≠ .bucketSz)
    (h2 : f ≠ .bucket) (h3 : f ≠ .worksetSz) (h4 : f ≠ .workset) :
    GP (setF b f v) = naugraphR.At (setF b f v) ⋆
      (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) := by
  unfold GP
  rw [setF_ne b v (Ne.symm h1), setF_ne b v (Ne.symm h2), setF_ne b v (Ne.symm h3),
    setF_ne b v (Ne.symm h4)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40924f`: `nauty_zalloc(4 n)` for `workperm`, `workperm_sz = n` first, `r9` saved at
offset 8. -/
theorem p59 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hn : n < 2 ^ 30)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GP b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = 0x402020 ∧
      CallSt t ra rows g gw lab ptn labv ptnv level hint M (GP (setF b .workpermSz n)) R
        (setW bs 8 (Int.toBytes 8 lab.toInt)) vs (chunk052.toExecutable.addrOf 64) st.data ∧
      st.data.regs.rdi.toNat = 4 * n)
      ⟨s, chunk052.toExecutable.addrOf 59⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, XS.bsLen hx]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := locals_st hd1 hx.mem hx.bsLen (o := 8) (by omega)
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  have hab1 := abs_st hd1 hx.absent hw8 (by simp [window, XS.bsLen hx])
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd1
  rw [hr9] at hm1
  unfold GP at hm1
  rw [frame_ng] at hm1
  have hl := naugraphR.load hm1 .workpermSz
  rw [show naugraphR.width .workpermSz = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := ng_st .workpermSz hd2 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  have hab2 := ng_abs .workpermSz hd2 hab1 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  clear hd2
  rw [hr12, toInt_ofNat64 (by omega)] at hm2
  rw [← frame_ng, ← gp_set b .workpermSz _ (by decide) (by decide) (by decide) (by decide)] at hm2
  rw [tframe_call] at hm2
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
    (chunk052.toExecutable.addrOf 64).toBitVec.toInt
  have hab6 := hab2.store hm5 hb8 (chunk052.toExecutable.addrOf 64).toBitVec.toInt
  refine .done _ ⟨c52_64, ⟨rfl, hx.df, hx.rom, hab6,
    (by rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen),
    hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, ?_⟩
  kaddr
  show (0#64 + s.regs.r12.toBitVec * BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 * n
  rw [hr12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` (index 64): `r9` restored, `workperm = p`; `p > 0`, so the
`alloc_error` branch (`je L409656`) is not taken. -/
theorem p64 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (p : Nat)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ GP b) R bs vs s)
    (hw : window bs 8 8 = Int.toBytes 8 lab.toInt) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 4 * n ≤ 2 ^ 47) (hc : b .workpermSz = n) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 68 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen (setF b .workperm p)) R bs vs
        st.data ∧ st.data.regs.r9.toBitVec = lab)
      ⟨s, chunk052.toExecutable.addrOf 64⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
  rw [hw] at hw8
  have hm := hx.mem
  have e : (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆ GP b) =
      naugraphR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) n ⋆
        (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold GP; ac_rfl
  rw [e, frame_ng] at hm
  have hl := naugraphR.load hm .workperm
  rw [show naugraphR.width .workperm = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz]
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm
  obtain ⟨hm2, hab2⟩ := p64_mem hd hx.mem hx.absent (by simp only [address_size, tc_rip]; decide)
    (by rw [hrax, toInt_ofNat64 (by omega)]) hc hp
  clear hd
  sym => kstep 1; tactic =>
  simp only [Bool.false_eq_true, ite_False']
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, ⟨hx.rsp, hx.df, hx.rom, hab2, hx.bsLen, hx.saved, hm2, hx.rbp, hx.r14,
    hx.r15, hx.rbx⟩, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

end
/-! ## The allocations: calls -/

set_option maxRecDepth 100000 in
theorem denseFree_eq : denseFree = 0x401e20 := by
  rw [denseFree, ← chunk008_addrOf' 0 (by omega)]; decide

set_option maxRecDepth 100000 in
theorem denseNautyZalloc_eq : denseNautyZalloc = 0x402020 := by
  rw [denseNautyZalloc, ← chunk017_addrOf' 0 (by omega)]; decide

/-- `free` called from the allocations: back at `ret` with the same memory. -/
theorem call_free {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {G R : Mem 64 → Prop} {bs : List UInt8} {vs : Nat → Int}
    {ret : Int64} {P : Proc → Prop} (os : OS) (d : MachineData) (hal : EntryAligned t)
    (hc : CallSt t ra rows g gw lab ptn labv ptnv level hint M G R bs vs ret d)
    (hk : ∀ s', XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s' →
      SavedRegs d s' → Eventually (Proc.step denseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨d, 0x401e20⟩, os, none⟩ := by
  have hcall : SysV.Call 0 (Reserve 24 (t.regs.rsp.toBitVec - 176) ⋆
      Rest t.regs.rsp.toBitVec bs vs ra
        (XArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M G (Heap ⋆ R))) ret d := by
    refine ⟨?_, hc.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
      rw [hc.rsp]; bv_omega
    · rw [hc.rsp, reserve0, emp_sep]; exact hc.mem
  rw [← denseFree_eq]
  refine ProcSpec.call (dense_free_spec _ ret) hcall fun os' s' ⟨hos, hret, hdm, hrm⟩ => ?_
  subst hos
  obtain ⟨hrsp, hdf, hsv, -⟩ := hret
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
  refine hk s' ⟨?_, hdf, by rw [hrm, hc.rom], by rw [hdm]; exact hc.absent, hc.bsLen, hc.saved,
    by rw [hdm]; exact ret_same hc.mem, by rw [e2]; exact hc.rbp, by rw [e5]; exact hc.r14,
    by rw [e6]; exact hc.r15, by rw [e1]; exact hc.rbx⟩ ⟨e1, e2, e3, e4, e5, e6⟩
  rw [hrsp, hc.rsp]; bv_omega

/-- `nauty_zalloc(k * c)` called from the allocations: back at `ret` with `c` zero cells of `k`
bytes at `p > 0` in the statics' part. -/
theorem call_zalloc {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)}
    {g : BitVec 64} {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat}
    {level : Nat} {hint : Int} {M : Nat} {G R : Mem 64 → Prop} {bs : List UInt8}
    {vs : Nat → Int} {ret : Int64} {P : Proc → Prop} (os : OS) (d : MachineData)
    (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (k c : Nat)
    (hc : CallSt t ra rows g gw lab ptn labv ptnv level hint M G R bs vs ret d)
    (hrdi : d.regs.rdi.toNat = k * c) (hkc : k * c ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), XS t ra rows g gw lab ptn labv ptnv level hint M
      (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ G) R bs vs s' →
      SavedRegs d s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + k * c ≤ 2 ^ 47 →
      Eventually (Proc.step denseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨d, 0x402020⟩, os, none⟩ := by
  have hcall : SysV.Call 24 (Heap ⋆ Rest t.regs.rsp.toBitVec bs vs ra
      (XArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M G R)) ret d := by
    refine ⟨?_, hc.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      have h2 : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
      rw [hc.rsp]; bv_omega
    · rw [hc.rsp, ← rest_heap]; exact hc.mem
  rw [← denseNautyZalloc_eq]
  refine ProcSpec.call (dense_nauty_zalloc_cells_romInv naugraphBit 512 naugraphBit_inRom k c _ ret)
    ⟨⟨hcall, hrdi, hkc⟩, by rw [hc.rom, htrom], hc.absent⟩ fun os' s' ⟨⟨hos, p, hp, _, hp0, hpk, hret⟩,
      hrom', habs'⟩ => ?_
  subst hos
  obtain ⟨hrsp, hdf, hsv, hm⟩ := hret
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
  rw [hc.rsp] at hm
  refine hk s' p ⟨?_, hdf, by rw [hrom', htrom], habs', hc.bsLen, hc.saved, ret_zalloc hm,
    by rw [e2]; exact hc.rbp, by rw [e5]; exact hc.r14, by rw [e6]; exact hc.r15,
    by rw [e1]; exact hc.rbx⟩ ⟨e1, e2, e3, e4, e5, e6⟩ hp hp0 hpk
  rw [hrsp, hc.rsp]; bv_omega


/-! ## `workset` -/

theorem xargs_m {n : Nat} (r : BitVec 64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G F : Mem 64 → Prop) :
    XArgs r rows g gw lab ptn labv ptnv level hint M G F =
      ArgInt (r + 16) M ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 24) n ⋆
        (GraphAt g M gw rows ⋆ (PartAt lab ptn n level labv ptnv ⋆ (G ⋆ F))))) := by
  unfold XArgs; ac_rfl

section
attribute [local instance] chunk052_layout

set_option maxRecDepth 100000 in
theorem c52_364 : chunk052.toExecutable.addrOf 364 + -30880 = 0x401e20 := by decide

set_option maxRecDepth 100000 in
theorem c52_83 : chunk052.toExecutable.addrOf 83 + -29344 = 0x402020 := by decide



/-- The outcomes of `workset`'s size test (`L40927d`, the sign-extended `m` stored at offset 8):
large enough (to `L4092d5`), empty (to `L4092a2`), or `free` called on the old block (returning
to `L4096c0`, `r9` saved at offset 16). -/
def QS {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (st : MachineState) : Prop :=
  (st.pc = chunk052.toExecutable.addrOf 87 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R
      (setW bs 8 (Int.toBytes 8 (M : Int))) vs st.data ∧
    st.data.regs.r9.toBitVec = lab ∧ (M : Int) ≤ b .worksetSz) ∨
  (st.pc = chunk052.toExecutable.addrOf 77 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (GS b) R
      (setW bs 8 (Int.toBytes 8 (M : Int))) vs st.data ∧
    st.data.regs.r9.toBitVec = lab) ∨
  (st.pc = 0x401e20 ∧
    CallSt t ra rows g gw lab ptn labv ptnv level hint M (GS b) R
      (setW (setW bs 8 (Int.toBytes 8 (M : Int))) 16 (Int.toBytes 8 lab.toInt)) vs
      (chunk052.toExecutable.addrOf 364) st.data)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem p68 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hM : M < 2 ^ 25) :
    Eventually (step1 chunk052.toExecutable)
      (QS t ra rows g gw lab ptn labv ptnv level hint M R b bs vs)
      ⟨s, chunk052.toExecutable.addrOf 68⟩ := by
  have hm := hx.mem
  rw [ng_S] at hm
  obtain ⟨hc0, hc1⟩ := dyn_facts hm (by omega)
  have hm1 := hx.mem
  rw [TFrame.pull (xargs_m ..)] at hm1
  obtain ⟨bm, Fm, hbm, hbvm, hmm⟩ := arg_load hm1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hmm ?_
    kaddr; rw [hx.rsp, show (184 : Int64).toInt = 184 by decide]; bv_omega
  case h_len => exact hbm
  kstep 0
  tactic =>
  rw [hbvm, BitVec.ofInt_natCast, Fn.signExtend_ofNat32 (by omega)]
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => tactic => simp [window, XS.bsLen hx]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := locals_st hd1 hx.mem hx.bsLen (o := 8) (by omega)
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  have hab1 := abs_st hd1 hx.absent hw8 (by simp [window, XS.bsLen hx])
    (by kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega)
  clear hd1
  have hMM : BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat = BitVec.ofNat 64 M := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [hMM] at hm1 hab1 ⊢
  rw [toInt_ofNat64 (by omega)] at hm1
  have hm2 := hm1
  unfold NgOpen at hm2
  rw [frame_ng] at hm2
  have hl := naugraphR.load hm2 .worksetSz
  rw [show naugraphR.width .worksetSz = 8 from rfl] at hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have hcap : BitVec.ofInt 64 (b .worksetSz) = BitVec.ofNat 64 (b .worksetSz).toNat := by
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  rw [hcap]
  generalize hcw : (b .worksetSz).toNat = cw at hcap
  have hcw' : (cw : Int) = b .worksetSz := by rw [← hcw, Int.toNat_of_nonneg hc0]
  have hbl8 : (setW bs 8 (Int.toBytes 8 (M : Int))).length = 120 := by
    rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen
  sym => kstep 1; tactic =>
  rename_i vs1 _
  have hv : vs1 = BitVec.ofNat 64 M - BitVec.ofNat 64 cw := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vs1; subst hv
  have hcwl : cw ≤ 2 ^ 47 := by omega
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [jbe_cond _ cw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hle : M ≤ cw
  · simp only [hle, decide_true, ite_True']
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, ⟨hx.rsp, hx.df, hx.rom, hab1, hbl8, hx.saved, hm1, hx.rbp, hx.r14,
      hx.r15, hx.rbx⟩, hr9, by omega⟩)
  · simp only [hle, decide_false, Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 cw := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 64 cw == BitVec.zero 64) = decide (cw = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    have hm3 := hm1
    rw [ng_S] at hm3
    by_cases hc : cw = 0
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_False']
      sym => kstep 0; tactic =>
      exact .done _ (.inr (.inl ⟨rfl, ⟨hx.rsp, hx.df, hx.rom, hab1, hbl8, hx.saved,
        absorb_g hm3, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, hr9⟩))
    · simp only [hc, decide_false, Bool.not_false, ite_True']
      sym => kstep 0; tactic =>
      have hl2 := naugraphR.load hm2 .workset
      rw [show naugraphR.width .workset = 8 from rfl] at hl2
      obtain ⟨Fw, hw16⟩ := locals_load hm1 hbl8 (o := 16) (k := 8) (by omega)
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine sep_at_eq' hl2 ?_
        simp only [address_size, tc_rip]
        decide
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hw16 ?_
        kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
      case h_len => tactic => simp [window, hbl8]
      kstep 0
      tactic =>
      generalize hd3 : Mem.storeInt dm1 _ 8 _ = dm3
      have hm4 := locals_st hd3 (absorb_g hm3) hbl8 (o := 16) (by omega)
        (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
      have hab3 := abs_st hd3 hab1 hw16 (by simp [window, hbl8])
        (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
      clear hd3
      rw [tframe_call] at hm4
      obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm4
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hm5 ?_
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      case h_len => exact hb8
      kstep 0
      tactic =>
      rename_i rsp'
      have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      clear_value rsp'; subst hrsp'
      have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
        (chunk052.toExecutable.addrOf 364).toBitVec.toInt
      have hab6 := hab3.store hm5 hb8 (chunk052.toExecutable.addrOf 364).toBitVec.toInt
      rw [hr9] at hm6
      exact .done _ (.inr (.inr ⟨c52_364, ⟨rfl, hx.df, hx.rom, hab6,
        (by rw [setW_length (by rw [Int.toBytes_length, hbl8]; omega)]; exact hbl8),
        hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩⟩))

set_option maxHeartbeats 4000000 in
/-- `L4096c0`, back from `free`: `r9` from offset 16, to `L4092a2`. -/
theorem p364 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s)
    (hw : window bs 16 8 = Int.toBytes 8 lab.toInt) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 77 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs st.data ∧
      st.data.regs.r9.toBitVec = lab)
      ⟨s, chunk052.toExecutable.addrOf 364⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  rw [hw] at hw8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

theorem gs_set (b : NaugraphF → Int) (f : NaugraphF) (v : Int) (h1 : f ≠ .bucketSz)
    (h2 : f ≠ .bucket) (h3 : f ≠ .workpermSz) (h4 : f ≠ .workperm) :
    GS (setF b f v) = naugraphR.At (setF b f v) ⋆
      (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 4 (b .workpermSz) (b .workperm)) := by
  unfold GS
  rw [setF_ne b v (Ne.symm h1), setF_ne b v (Ne.symm h2), setF_ne b v (Ne.symm h3),
    setF_ne b v (Ne.symm h4)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L4092a2`: `nauty_zalloc(8 m)` for `workset`, `workset_sz = m` first, `r9` saved at
offset 16. -/
theorem p77 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hM : M < 2 ^ 25)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GS b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hwM : window bs 8 8 = Int.toBytes 8 (M : Int)) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = 0x402020 ∧
      CallSt t ra rows g gw lab ptn labv ptnv level hint M (GS (setF b .worksetSz M)) R
        (setW bs 16 (Int.toBytes 8 lab.toInt)) vs (chunk052.toExecutable.addrOf 83) st.data ∧
      st.data.regs.rdi.toNat = 8 * M)
      ⟨s, chunk052.toExecutable.addrOf 77⟩ := by
  obtain ⟨Fm, hwm⟩ := locals_load hx.mem hx.bsLen (o := 8) (k := 8) (by omega)
  rw [hwM] at hwm
  obtain ⟨Fw, hw16⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hwm ?_
    kaddr; rw [hx.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw16 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => tactic => simp [window, XS.bsLen hx]
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := locals_st hd1 hx.mem hx.bsLen (o := 16) (by omega)
    (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  have hab1 := abs_st hd1 hx.absent hw16 (by simp [window, XS.bsLen hx])
    (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  clear hd1
  rw [hr9] at hm1
  unfold GS at hm1
  rw [frame_ng] at hm1
  have hl := naugraphR.load hm1 .worksetSz
  rw [show naugraphR.width .worksetSz = 8 from rfl] at hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := ng_st .worksetSz hd2 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  have hab2 := ng_abs .worksetSz hd2 hab1 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  clear hd2
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm2
  rw [toInt_ofNat64 (by omega)] at hm2
  rw [← frame_ng, ← gs_set b .worksetSz _ (by decide) (by decide) (by decide) (by decide)] at hm2
  rw [tframe_call] at hm2
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
    (chunk052.toExecutable.addrOf 83).toBitVec.toInt
  have hab6 := hab2.store hm5 hb8 (chunk052.toExecutable.addrOf 83).toBitVec.toInt
  refine .done _ ⟨c52_83, ⟨rfl, hx.df, hx.rom, hab6,
    (by rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen),
    hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, ?_⟩
  show (BitVec.setWidth 64 (BitVec.ofInt 64 0 + BitVec.ofInt 64
    ((BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toInt * ((8 : Nat) : Int)) +
    BitVec.ofInt 64 (0 : Int64).toInt)).toNat = 8 * M
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [toInt_ofNat64 (by omega), show (0 : Int64).toInt = 0 from rfl,
    show ((M : Int) * ((8 : Nat) : Int)) = ((M * 8 : Nat) : Int) by push_cast; rfl,
    BitVec.ofInt_natCast]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- `workset = p` after `nauty_zalloc`: the statics whole again. -/
theorem p83_mem {n : Nat} {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NaugraphF → Int} {x : BitVec 64} {v : Int} {p c : Nat}
    (hd : m.storeInt x 8 v = m')
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GS b) F))
    (habs : Absent naugraphBit 512 m)
    (hx : x = naugraphR.addr .workset) (hv : v = p) (hc : b .worksetSz = c)
    (hp : p + 8 * c ≤ 2 ^ 47) :
    (m' =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (NgOpen (setF b .workset p)) F)) ∧ Absent naugraphBit 512 m' := by
  subst hv
  have e : (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GS b) =
      naugraphR.At b ⋆ (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆
        (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 4 (b .workpermSz) (b .workperm))) := by
    unfold GS; ac_rfl
  rw [e, frame_ng] at h
  refine ⟨?_, ng_abs .workset hd habs h rfl hx⟩
  have h2 := ng_st .workset hd h rfl hx
  rw [← frame_ng] at h2
  have e2 : NgOpen (setF b .workset p) = naugraphR.At (setF b .workset p) ⋆
      (DynBlock 8 (c : Int) (p : Int) ⋆ (DynBlock 4 (b .bucketSz) (b .bucket) ⋆
        DynBlock 4 (b .workpermSz) (b .workperm))) := by
    unfold NgOpen
    rw [setF_ne b _ (show NaugraphF.bucketSz ≠ .workset by decide),
      setF_ne b _ (show NaugraphF.bucket ≠ .workset by decide),
      setF_ne b _ (show NaugraphF.workpermSz ≠ .workset by decide),
      setF_ne b _ (show NaugraphF.workperm ≠ .workset by decide),
      setF_ne b _ (show NaugraphF.worksetSz ≠ .workset by decide), setF_self, hc]
    ac_rfl
  rw [e2]
  rw [TFrame.pull (xargs_pull ..)] at h2 ⊢
  refine sep_mono (fun m0 h0 => ?_) (fun _ h => h) h2
  obtain ⟨m1, m2, hu, hd', h1, m3, m4, hu', hd'', h3, h4⟩ := h0
  exact ⟨m1, m2, hu, hd', h1, m3, m4, hu', hd'', dyn_of_cells h3 hp, h4⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` (index 83): `r9` restored, `workset = p`; `p > 0`, so the
`alloc_error` branch (`je L409656`, index 86) is not taken. -/
theorem p83 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (p : Nat)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M ⋆ GS b) R bs vs s)
    (hw : window bs 16 8 = Int.toBytes 8 lab.toInt) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 8 * M ≤ 2 ^ 47) (hc : b .worksetSz = M) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 87 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen (setF b .workset p)) R bs vs
        st.data ∧ st.data.regs.r9.toBitVec = lab)
      ⟨s, chunk052.toExecutable.addrOf 83⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  rw [hw] at hw8
  have hm := hx.mem
  have e : (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M ⋆ GS b) =
      naugraphR.At b ⋆ (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) M ⋆
        (DynBlock 4 (b .bucketSz) (b .bucket) ⋆ DynBlock 4 (b .workpermSz) (b .workperm))) := by
    unfold GS; ac_rfl
  rw [e, frame_ng] at hm
  have hl := naugraphR.load hm .workset
  rw [show naugraphR.width .workset = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz]
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm
  obtain ⟨hm2, hab2⟩ := p83_mem hd hx.mem hx.absent (by simp only [address_size, tc_rip]; decide)
    (by rw [hrax, toInt_ofNat64 (by omega)]) hc hp
  clear hd
  sym => kstep 1; tactic =>
  simp only [Bool.false_eq_true, ite_False']
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, ⟨hx.rsp, hx.df, hx.rom, hab2, hx.bsLen, hx.saved, hm2, hx.rbp, hx.r14,
    hx.r15, hx.rbx⟩, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

end


/-! ## `bucket` -/

theorem lea2_n {x : UInt64} {n : Nat} (h : x.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 2)))).toNat).toNat) = BitVec.ofNat 64 (n + 2) := by
  have e1 : BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt = x.toBitVec := by simp
  have e2 : BitVec.setWidth 32 (x.toBitVec + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 2)) =
      BitVec.ofNat 32 (n + 2) := by
    rw [show Int64.toInt 2 = 2 from rfl]
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [e1, e2]
  have e3 : (BitVec.setWidth 64 (BitVec.ofNat 32 (n + 2))).toNat = n + 2 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e4 : BitVec.ofNat 32 (BitVec.ofNat 64 (n + 2)).toNat = BitVec.ofNat 32 (n + 2) := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [e3, e4, Fn.signExtend_ofNat32 (by omega)]

section
attribute [local instance] chunk052_layout

set_option maxRecDepth 100000 in
theorem c52_352 : chunk052.toExecutable.addrOf 352 + -30829 = 0x401e20 := by decide

set_option maxRecDepth 100000 in
theorem c52_332 : chunk052.toExecutable.addrOf 332 + -30241 = 0x402020 := by decide

/-- The outcomes of `bucket`'s size test (`L4092d5`): large enough (to `L4092ec`, `bestcell`'s
part), empty (to `L409628`), or `free` called on the old block (returning to `L40968d`, `r9`
saved at offset 16). -/
def QB {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (st : MachineState) : Prop :=
  (st.pc = chunk052.toExecutable.addrOf 93 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs st.data ∧
    st.data.regs.r9.toBitVec = lab ∧ (n : Int) + 2 ≤ b .bucketSz) ∨
  (st.pc = chunk052.toExecutable.addrOf 327 ∧
    XS t ra rows g gw lab ptn labv ptnv level hint M (GB b) R bs vs st.data ∧
    st.data.regs.r9.toBitVec = lab ∧ st.data.regs.r12.toBitVec = BitVec.ofNat 64 (n + 2)) ∨
  (st.pc = 0x401e20 ∧
    CallSt t ra rows g gw lab ptn labv ptnv level hint M (GB b) R
      (setW bs 16 (Int.toBytes 8 lab.toInt)) vs (chunk052.toExecutable.addrOf 352) st.data ∧
    st.data.regs.r12.toBitVec = BitVec.ofNat 64 (n + 2))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem p87 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable)
      (QB t ra rows g gw lab ptn labv ptnv level hint M R b bs vs)
      ⟨s, chunk052.toExecutable.addrOf 87⟩ := by
  have hm := hx.mem
  rw [ng_B] at hm
  obtain ⟨hc0, hc1⟩ := dyn_facts hm (by omega)
  have hm2 := hx.mem
  unfold NgOpen at hm2
  rw [frame_ng] at hm2
  have hl := naugraphR.load hm2 .bucketSz
  rw [show naugraphR.width .bucketSz = 8 from rfl] at hl
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  have hcap : BitVec.ofInt 64 (b .bucketSz) = BitVec.ofNat 64 (b .bucketSz).toNat := by
    rw [← Int.toNat_of_nonneg hc0, BitVec.ofInt_natCast, Int.toNat_natCast]
  rw [hcap]
  generalize hcw : (b .bucketSz).toNat = cw at hcap
  have hcw' : (cw : Int) = b .bucketSz := by rw [← hcw, Int.toNat_of_nonneg hc0]
  sym => kstep 1; tactic =>
  simp only [address_size, lea2_n hx.rbx hn]
  sym => kstep 1; tactic =>
  rename_i vs1 _
  have hv : vs1 = BitVec.ofNat 64 (n + 2) - BitVec.ofNat 64 cw := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vs1; subst hv
  have hcwl : cw ≤ 2 ^ 47 := by omega
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [← Bool.not_or, jbe_cond _ cw (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hle : n + 2 ≤ cw
  · simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ite_False']
    sym => kstep 0; tactic =>
    exact .done _ (.inl ⟨rfl, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl, hr9, by omega⟩)
  · simp only [hle, decide_false, Bool.not_false, ite_True']
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 64 cw := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 64 cw == BitVec.zero 64) = decide (cw = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    by_cases hc : cw = 0
    · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_False']
      sym => kstep 0; tactic =>
      exact .done _ (.inr (.inl ⟨rfl, (hx.mem' (absorb_g hm)).congr rfl rfl rfl rfl rfl rfl rfl rfl,
        hr9, rfl⟩))
    · simp only [hc, decide_false, Bool.not_false, ite_True']
      sym => kstep 0; tactic =>
      have hl2 := naugraphR.load hm2 .bucket
      rw [show naugraphR.width .bucket = 8 from rfl] at hl2
      obtain ⟨Fw, hw16⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine sep_at_eq' hl2 ?_
        simp only [address_size, tc_rip]
        decide
      case h_len => exact Int.toBytes_length _ _
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hw16 ?_
        kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
      case h_len => tactic => simp [window, XS.bsLen hx]
      kstep 0
      tactic =>
      generalize hd3 : Mem.storeInt s.dmem _ 8 _ = dm3
      have hm3 := locals_st hd3 hx.mem hx.bsLen (o := 16) (by omega)
        (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
      have hab3 := abs_st hd3 hx.absent hw16 (by simp [window, XS.bsLen hx])
        (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
      clear hd3
      rw [ng_B] at hm3
      have hm4 := absorb_g hm3
      rw [tframe_call] at hm4
      obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm4
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hm5 ?_
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      case h_len => exact hb8
      kstep 0
      tactic =>
      rename_i rsp'
      have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
        simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
      clear_value rsp'; subst hrsp'
      have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
        (chunk052.toExecutable.addrOf 352).toBitVec.toInt
      have hab6 := hab3.store hm5 hb8 (chunk052.toExecutable.addrOf 352).toBitVec.toInt
      rw [hr9] at hm6
      exact .done _ (.inr (.inr ⟨c52_352, ⟨rfl, hx.df, hx.rom, hab6,
        (by rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen),
        hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- `L40968d`, back from `free`: `r9` from offset 16, to `L409628`. -/
theorem p352 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (G R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs s)
    (hw : window bs 16 8 = Int.toBytes 8 lab.toInt) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 327 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M G R bs vs st.data ∧
      st.data.regs.r9.toBitVec = lab ∧ st.data.regs.r12 = s.regs.r12)
      ⟨s, chunk052.toExecutable.addrOf 352⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  rw [hw] at hw8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, hx.congr rfl rfl rfl rfl rfl rfl rfl rfl, ?_, rfl⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

theorem gb_set (b : NaugraphF → Int) (f : NaugraphF) (v : Int) (h1 : f ≠ .workpermSz)
    (h2 : f ≠ .workperm) (h3 : f ≠ .worksetSz) (h4 : f ≠ .workset) :
    GB (setF b f v) = naugraphR.At (setF b f v) ⋆
      (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset)) := by
  unfold GB
  rw [setF_ne b v (Ne.symm h1), setF_ne b v (Ne.symm h2), setF_ne b v (Ne.symm h3),
    setF_ne b v (Ne.symm h4)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409628`: `nauty_zalloc(4 (n + 2))` for `bucket`, `bucket_sz = n + 2` first, `r9` saved at
offset 16. -/
theorem p327 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hn : n < 2 ^ 30)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GB b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (n + 2)) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = 0x402020 ∧
      CallSt t ra rows g gw lab ptn labv ptnv level hint M (GB (setF b .bucketSz (n + 2))) R
        (setW bs 16 (Int.toBytes 8 lab.toInt)) vs (chunk052.toExecutable.addrOf 332) st.data ∧
      st.data.regs.rdi.toNat = 4 * (n + 2))
      ⟨s, chunk052.toExecutable.addrOf 327⟩ := by
  obtain ⟨Fw, hw16⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hw16 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => tactic => simp [window, XS.bsLen hx]
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := locals_st hd1 hx.mem hx.bsLen (o := 16) (by omega)
    (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  have hab1 := abs_st hd1 hx.absent hw16 (by simp [window, XS.bsLen hx])
    (by kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega)
  clear hd1
  rw [hr9] at hm1
  unfold GB at hm1
  rw [frame_ng] at hm1
  have hl := naugraphR.load hm1 .bucketSz
  rw [show naugraphR.width .bucketSz = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := ng_st .bucketSz hd2 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  have hab2 := ng_abs .bucketSz hd2 hab1 hm1 rfl (by simp only [address_size, tc_rip]; decide)
  clear hd2
  rw [hr12, toInt_ofNat64 (by omega)] at hm2
  rw [← frame_ng, ← gb_set b .bucketSz _ (by decide) (by decide) (by decide) (by decide)] at hm2
  rw [tframe_call] at hm2
  obtain ⟨b8, hb8, hm5⟩ := Owned.elim hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hm5 ?_
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i rsp'
  have hrsp' : rsp' = t.regs.rsp.toBitVec - 176 := by
    simp (config := { zetaDelta := true }) only [hx.rsp]; bv_omega
  clear_value rsp'; subst hrsp'
  have hm6 := Mem.storeInt_sep _ 8 b8 _ _ ⟨hm5, hb8⟩
    (chunk052.toExecutable.addrOf 332).toBitVec.toInt
  have hab6 := hab2.store hm5 hb8 (chunk052.toExecutable.addrOf 332).toBitVec.toInt
  refine .done _ ⟨c52_332, ⟨rfl, hx.df, hx.rom, hab6,
    (by rw [setW_length (by rw [Int.toBytes_length, hx.bsLen]; omega)]; exact hx.bsLen),
    hx.saved, hm6, hx.rbp, hx.r14, hx.r15, hx.rbx⟩, ?_⟩
  kaddr
  show (0#64 + s.regs.r12.toBitVec * BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 * (n + 2)
  rw [hr12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `bucket = p` after `nauty_zalloc`: the statics whole again. -/
theorem p332_mem {n : Nat} {m m' : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NaugraphF → Int} {x : BitVec 64} {v : Int} {p c : Nat}
    (hd : m.storeInt x 8 v = m')
    (h : m =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GB b) F))
    (habs : Absent naugraphBit 512 m)
    (hx : x = naugraphR.addr .bucket) (hv : v = p) (hc : b .bucketSz = c)
    (hp : p + 4 * c ≤ 2 ^ 47) :
    (m' =⋆ TFrame r bs vs ra (XArgs r rows g gw lab ptn labv ptnv level hint M
      (NgOpen (setF b .bucket p)) F)) ∧ Absent naugraphBit 512 m' := by
  subst hv
  have e : (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆ GB b) =
      naugraphR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) c ⋆
        (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold GB; ac_rfl
  rw [e, frame_ng] at h
  refine ⟨?_, ng_abs .bucket hd habs h rfl hx⟩
  have h2 := ng_st .bucket hd h rfl hx
  rw [← frame_ng] at h2
  have e2 : NgOpen (setF b .bucket p) = naugraphR.At (setF b .bucket p) ⋆
      (DynBlock 4 (c : Int) (p : Int) ⋆ (DynBlock 4 (b .workpermSz) (b .workperm) ⋆
        DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold NgOpen
    rw [setF_ne b _ (show NaugraphF.bucketSz ≠ .bucket by decide), setF_self,
      setF_ne b _ (show NaugraphF.workperm ≠ .bucket by decide),
      setF_ne b _ (show NaugraphF.workpermSz ≠ .bucket by decide),
      setF_ne b _ (show NaugraphF.worksetSz ≠ .bucket by decide),
      setF_ne b _ (show NaugraphF.workset ≠ .bucket by decide), hc]
  rw [e2]
  rw [TFrame.pull (xargs_pull ..)] at h2 ⊢
  refine sep_mono (fun m0 h0 => ?_) (fun _ h => h) h2
  obtain ⟨m1, m2, hu, hd', h1, m3, m4, hu', hd'', h3, h4⟩ := h0
  exact ⟨m1, m2, hu, hd', h1, m3, m4, hu', hd'', dyn_of_cells h3 hp, h4⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `nauty_zalloc` (index 332): `r9` restored, `bucket = p`; `p > 0`, so `jne L4092ec`
is taken and `alloc_error` (`L409656`, index 336) is not reached. -/
theorem p332 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (b : NaugraphF → Int) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (p : Nat)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M
      (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) (n + 2) ⋆ GB b) R bs vs s)
    (hw : window bs 16 8 = Int.toBytes 8 lab.toInt) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p + 4 * (n + 2) ≤ 2 ^ 47) (hc : b .bucketSz = n + 2) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = chunk052.toExecutable.addrOf 93 ∧
      XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen (setF b .bucket p)) R bs vs
        st.data ∧ st.data.regs.r9.toBitVec = lab)
      ⟨s, chunk052.toExecutable.addrOf 332⟩ := by
  obtain ⟨Fw, hw8⟩ := locals_load hx.mem hx.bsLen (o := 16) (k := 8) (by omega)
  rw [hw] at hw8
  have hm := hx.mem
  have e : (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) (n + 2) ⋆ GB b) =
      naugraphR.At b ⋆ (CellsAt 4 (BitVec.ofNat 64 p) (fun _ => 0) (n + 2) ⋆
        (DynBlock 4 (b .workpermSz) (b .workperm) ⋆ DynBlock 8 (b .worksetSz) (b .workset))) := by
    unfold GB; ac_rfl
  rw [e, frame_ng] at hm
  have hl := naugraphR.load hm .bucket
  rw [show naugraphR.width .bucket = 8 from rfl] at hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hw8 ?_
    kaddr; rw [hx.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    simp only [address_size, tc_rip]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz]
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm
  obtain ⟨hm2, hab2⟩ := p332_mem hd hx.mem hx.absent (by simp only [address_size, tc_rip]; decide)
    (by rw [hrax, toInt_ofNat64 (by omega)]) hc hp
  clear hd
  sym => kstep 1; tactic =>
  simp only [Bool.not_false, ite_True']
  sym => kstep 0; tactic =>
  refine .done _ ⟨rfl, ⟨hx.rsp, hx.df, hx.rom, hab2, hx.bsLen, hx.saved, hm2, hx.rbp, hx.r14,
    hx.r15, hx.rbx⟩, ?_⟩
  show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 lab.toInt)) = lab
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]

end

/-! ## The process: the allocations and their calls composed -/

theorem setW_len8 {bs : List UInt8} (hbl : bs.length = 120) (o : Nat) (ho : o + 8 ≤ 120) (v : Int) :
    (setW bs o (Int.toBytes 8 v)).length = 120 := by
  rw [setW_length (by rw [Int.toBytes_length, hbl]; omega)]; exact hbl

theorem window_i8 {bs : List UInt8} (hbl : bs.length = 120) (v : Int) (o : Nat) (ho : o + 8 ≤ 120) :
    window (setW bs o (Int.toBytes 8 v)) o 8 = Int.toBytes 8 v := by
  have := window_setW_self (bs := bs) (o := o) (xs := Int.toBytes 8 v)
    (by rw [Int.toBytes_length, hbl]; omega)
  rwa [Int.toBytes_length] at this

theorem window_o8 {bs : List UInt8} (hbl : bs.length = 120) (v : Int) {X : List UInt8}
    (hw : window bs 8 8 = X) : window (setW bs 16 (Int.toBytes 8 v)) 8 8 = X := by
  rw [window_setW_ne (by rw [hbl, Int.toBytes_length]; omega) (by omega)]; exact hw

theorem coreAt_of {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {R : Mem 64 → Prop} {b : NaugraphF → Int} {bs : List UInt8}
    {vs : Nat → Int} {s : MachineData}
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hml : window bs 8 8 = Int.toBytes 8 (M : Int))
    (h1 : (n : Int) ≤ b .workpermSz) (h2 : (M : Int) ≤ b .worksetSz)
    (h3 : (n : Int) + 2 ≤ b .bucketSz) :
    CoreAt t ra rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R) bs vs s :=
  ⟨hx.rsp, hx.df, hx.rom, hx.absent, hx.bsLen, hx.saved, hml, hx.mem, h1, h2, h3, hx.rbp, hr9,
    hx.r14, hx.r15, hx.rbx⟩

section
attribute [local instance] chunk052_layout

/-- A segment of `chunk052` in the process. -/
theorem seg {Q : MachineState → Prop} {P : Proc → Prop} {s : MachineData} {k : Nat} {os : OS}
    (h : Eventually (step1 chunk052.toExecutable) Q ⟨s, chunk052.toExecutable.addrOf k⟩)
    (hQ : ∀ m', Q m' → Eventually (Proc.step denseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf k⟩, os, none⟩ :=
  lift (by rw [denseImage_exe]; exact chunk052_eventually' h) hQ

/-- What follows the allocations: from `L4092ec` with the three arrays large enough. -/
def K93 {n : Nat} (t : MachineData) (ra : Int64) (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat)
    (hint : Int) (M : Nat) (R : Mem 64 → Prop) (vs : Nat → Int) (dnSz dn : Int) (os : OS)
    (P : Proc → Prop) : Prop :=
  ∀ b bs s, CoreAt t ra rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R) bs vs s →
    b .dnworkSz = dnSz → b .dnwork = dn →
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 93⟩, os, none⟩

variable {n : Nat} {t : MachineData} {ra : Int64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {dnSz dn : Int} {os : OS}
    {P : Proc → Prop}

theorem phB327 (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GB b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (n + 2))
    (hml : window bs 8 8 = Int.toBytes 8 (M : Int)) (hcP : (n : Int) ≤ b .workpermSz)
    (hcS : (M : Int) ≤ b .worksetSz) (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 327⟩, os, none⟩ := by
  refine seg (p327 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hn hx hr9 hr12) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zalloc os d hal htrom 4 (n + 2) hc hrdi (by omega) fun s' p hx' _ hrax hp0 hpk => ?_
  refine seg (p332 t ra rows g gw lab ptn labv ptnv level hint M R _ _ vs s' p hx'
    (window_i8 hx.bsLen _ 16 (by omega)) hrax hp0 hpk (setF_self ..)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92⟩
  simp only at hpc2; subst hpc2
  refine hk _ _ d2 (coreAt_of hx2 hr92 (window_o8 hx.bsLen _ hml) ?_ ?_ ?_) ?_ ?_ <;>
    simp [setF, hd1, hd2] <;> omega

theorem phB (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab)
    (hml : window bs 8 8 = Int.toBytes 8 (M : Int)) (hcP : (n : Int) ≤ b .workpermSz)
    (hcS : (M : Int) ≤ b .worksetSz) (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 87⟩, os, none⟩ := by
  refine seg (p87 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hx hr9 hn) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', hr9', hcB⟩ | ⟨hpc, hx', hr9', hr12⟩ | ⟨hpc, hc, hr12⟩) <;>
    simp only at hpc <;> subst hpc
  · exact hk b bs d (coreAt_of hx' hr9' hml hcP hcS hcB) hd1 hd2
  · exact phB327 hal htrom hn hk b bs d hx' hr9' hr12 hml hcP hcS hd1 hd2
  · refine call_free os d hal hc fun s' hx'' hsv => ?_
    refine seg (p352 t ra rows g gw lab ptn labv ptnv level hint M (GB b) R _ vs s' hx''
      (window_i8 hx.bsLen _ 16 (by omega))) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92, hr122⟩
    simp only at hpc2; subst hpc2
    exact phB327 hal htrom hn hk b _ d2 hx2 hr92 (by rw [hr122, hsv.2.2.1]; exact hr12)
      (window_o8 hx.bsLen _ hml) hcP hcS hd1 hd2

theorem phS77 (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GS b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab)
    (hml : window bs 8 8 = Int.toBytes 8 (M : Int)) (hcP : (n : Int) ≤ b .workpermSz)
    (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 77⟩, os, none⟩ := by
  refine seg (p77 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hM hx hr9 hml) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zalloc os d hal htrom 8 M hc hrdi (by omega) fun s' p hx' _ hrax hp0 hpk => ?_
  refine seg (p83 t ra rows g gw lab ptn labv ptnv level hint M R _ _ vs s' p hx'
    (window_i8 hx.bsLen _ 16 (by omega)) hrax hp0 hpk (setF_self ..)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92⟩
  simp only at hpc2; subst hpc2
  refine phB hal htrom hn hk _ _ d2 hx2 hr92 (window_o8 hx.bsLen _ hml) ?_ ?_ ?_ ?_ <;>
    simp [setF, hd1, hd2] <;> omega

theorem phS (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hcP : (n : Int) ≤ b .workpermSz)
    (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 68⟩, os, none⟩ := by
  refine seg (p68 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hx hr9 hM) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', hr9', hcS⟩ | ⟨hpc, hx', hr9'⟩ | ⟨hpc, hc⟩) <;>
    simp only at hpc <;> subst hpc
  · exact phB hal htrom hn hk b _ d hx' hr9' (window_i8 hx.bsLen _ 8 (by omega)) hcP hcS hd1 hd2
  · exact phS77 hal htrom hn hM hk b _ d hx' hr9' (window_i8 hx.bsLen _ 8 (by omega)) hcP hd1 hd2
  · refine call_free os d hal hc fun s' hx'' _ => ?_
    refine seg (p364 t ra rows g gw lab ptn labv ptnv level hint M (GS b) R _ vs s' hx''
      (window_i8 (setW_len8 hx.bsLen 8 (by omega) _) _ 16 (by omega))) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92⟩
    simp only at hpc2; subst hpc2
    exact phS77 hal htrom hn hM hk b _ d2 hx2 hr92
      (window_o8 (setW_len8 hx.bsLen 8 (by omega) _) _ (window_i8 hx.bsLen _ 8 (by omega)))
      hcP hd1 hd2

theorem phP59 (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (GP b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n)
    (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 59⟩, os, none⟩ := by
  refine seg (p59 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hn hx hr9 hr12) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zalloc os d hal htrom 4 n hc hrdi (by omega) fun s' p hx' _ hrax hp0 hpk => ?_
  refine seg (p64 t ra rows g gw lab ptn labv ptnv level hint M R _ _ vs s' p hx'
    (window_i8 hx.bsLen _ 8 (by omega)) hrax hp0 hpk (setF_self ..)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92⟩
  simp only at hpc2; subst hpc2
  refine phS hal htrom hn hM hk _ _ d2 hx2 hr92 ?_ ?_ ?_ <;> simp [setF, hd1, hd2]

theorem phP (hal : EntryAligned t) (htrom : t.rom = denseImage.romMem) (hn : n < 2 ^ 30)
    (hM : M < 2 ^ 25)
    (hk : K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os P)
    (b : NaugraphF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra rows g gw lab ptn labv ptnv level hint M (NgOpen b) R bs vs s)
    (hr9 : s.regs.r9.toBitVec = lab) (hd1 : b .dnworkSz = dnSz) (hd2 : b .dnwork = dn) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk052.toExecutable.addrOf 52⟩, os, none⟩ := by
  refine seg (p52 t ra rows g gw lab ptn labv ptnv level hint M R b bs vs s hx hr9 hn) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', hr9', hcP⟩ | ⟨hpc, hx', hr9', hr12⟩ | ⟨hpc, hc, hr12⟩) <;>
    simp only at hpc <;> subst hpc
  · exact phS hal htrom hn hM hk b bs d hx' hr9' hcP hd1 hd2
  · exact phP59 hal htrom hn hM hk b bs d hx' hr9' hr12 hd1 hd2
  · refine call_free os d hal hc fun s' hx'' hsv => ?_
    refine seg (p358 t ra rows g gw lab ptn labv ptnv level hint M R b _ vs s' hx''
      (window_i8 hx.bsLen _ 8 (by omega))) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2, hr92, hr122⟩
    simp only at hpc2; subst hpc2
    exact phP59 hal htrom hn hM hk b _ d2 hx2 hr92 (by rw [hr122, hsv.2.2.1]; exact hr12) hd1 hd2

/-- `targetcell`'s postcondition, as a predicate on the process. -/
def TGoal {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (σ : Proc) :
    Prop :=
  σ.exit = none ∧ σ.m.pc = ra ∧ (σ.os = os ∧
    SysV.Ret 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
      ra t σ.m.data ∧
    σ.m.data.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint))

theorem targetcell_of_k93 {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hK : ∀ os t vs, TBounds n M level tcLevel hint → t.rom = denseImage.romMem → EntryAligned t →
      Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint =
        Hex.GraphIso.Nauty.bestcell ⟨rows⟩ labv ptnv level →
      K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os
        (TGoal rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os t)) :
    targetcellContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra := by
  rintro os t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, htrom, habs, hb⟩
  have hal : EntryAligned t := hcall.1
  rw [show denseTargetcell = chunk052.toExecutable.addrOf 0 from (chunk052_addrOf' 0 (by omega)).symm]
  refine seg (Q := fun st => ∃ bs vs,
    FrontPost t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R bs vs st)
    (push_spec t ra _ hcall habs fun s bs vs hbl hsv habs' hrsp hdf hrom hm hrbp hr9 hr14 hr15
      hr8' => eventually_weaken _ _ _ _ (fun m h => ⟨bs, vs, h⟩) (front_spec t ra rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R
        bs vs s hb ⟨hrsp, hdf, hrom, habs', hbl, hsv, hm, by rw [hrbp]; exact hrdi,
          by rw [hr9]; exact hrsi, by rw [hr14]; exact hrdx, by rw [hr15]; exact hrcx,
          by rw [hr8']; exact hr8⟩)) ?_
  rintro ⟨d, pc⟩ ⟨bs, vs, ⟨hpc, hrom, hret, hrax⟩ | ⟨hpc, hf, hrbx, heq⟩⟩
  · exact .done _ ⟨rfl, hpc, rfl, hret, hrax⟩
  · simp only at hpc; subst hpc
    obtain ⟨b, hd1, hd2, hm⟩ := open_ng hf.mem
    exact phP hal htrom hb.nlt hb.Mlt (hK os t vs hb htrom hal heq) b bs d
      ⟨hf.rsp, hf.df, hf.rom, hf.absent, hf.bsLen, hf.saved, hm, hf.rbp, hf.r14, hf.r15, hrbx⟩
      hf.r9 hd1 hd2

end

/-! ## The return from `bestcell`'s part -/


/-- Close naugraph.c's statics in the caller's view. -/
theorem cargs_targs {n : Nat} {m : Mem 64} {r : BitVec 64} {rows : Array (VSet n)} {g : BitVec 64}
    {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat}
    {hint : Int} {M : Nat} {dnSz dn : Int} {R : Mem 64 → Prop} {b : NaugraphF → Int}
    (h1 : b .dnworkSz = dnSz) (h2 : b .dnwork = dn)
    (h : CArgs r rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R) m) :
    TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R m := by
  rw [cargs_x, xargs_pull] at h
  rw [targs_ng]
  obtain ⟨m1, m2, hu, hd, hb, hr⟩ := h
  rw [← ng_body] at hb
  exact ⟨m1, m2, hu, hd, ⟨b, h1, h2, hb⟩, hr⟩

theorem ret_targs {n : Nat} {t s : MachineData} {ra : Int64} {rows : Array (VSet n)}
    {g : BitVec 64} {gw : Nat → BitVec 64} {lab ptn : BitVec 64} {labv ptnv : Array Nat}
    {level : Nat} {hint : Int} {M : Nat} {dnSz dn : Int} {R : Mem 64 → Prop}
    {b : NaugraphF → Int} (h1 : b .dnworkSz = dnSz) (h2 : b .dnwork = dn)
    (h : SysV.Ret 200 (CArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M b
      (Heap ⋆ R)) ra t s) :
    SysV.Ret 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
      ra t s :=
  ⟨h.1, h.2.1, h.2.2.1, sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => cargs_targs h1 h2 h) h) h.2.2.2⟩

section
attribute [local instance] chunk052_layout

/-- `bestcell`'s part, as `targetcell_core` states it (step1 on `denseProg` from index 93). -/
def CoreSpec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ∀ (t : MachineData) (b : NaugraphF → Int) (bs : List UInt8) (vs : Nat → Int) (s : MachineData),
    CoreAt t ra rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R) bs vs s →
    t.rom = denseImage.romMem → t.regs.rsp.toBitVec.toNat % 16 = 8 →
    0 < n → n < 1073741824 → n ≤ 64 * M → 0 < M → M < 33554432 → level < 2147483648 →
    Eventually (step1 denseProg.toExecutable)
      (CoreDone t ra rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R))
      ⟨s, denseProg.toExecutable.addrOf (8974 + 93)⟩

theorem k93_of {n : Nat} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat} {hint : Int} {M : Nat}
    {dnSz dn : Int} {R : Mem 64 → Prop} {ra : Int64}
    (hcore : CoreSpec rows g gw lab ptn labv ptnv level hint M R ra)
    (os : OS) (t : MachineData) (vs : Nat → Int) (hb : TBounds n M level tcLevel hint)
    (htrom : t.rom = denseImage.romMem) (hal : EntryAligned t)
    (heq : Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.bestcell ⟨rows⟩ labv ptnv level) :
    K93 t ra rows g gw lab ptn labv ptnv level hint M R vs dnSz dn os
      (TGoal rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os t) := by
  intro b bs s hc hd1 hd2
  rw [chunk052_addrOf' 93 (by omega)]
  refine lift (by
    rw [denseImage_exe]
    exact hcore t b bs vs s hc htrom hal hb.n0 hb.nlt hb.nM hb.M0 hb.Mlt hb.levlt) ?_
  rintro m ⟨hpc, -, hret, hrax⟩
  exact .done _ ⟨rfl, hpc, rfl, ret_targs hd1 hd2 hret, by rw [heq]; exact hrax⟩

end

/-- `targetcell`'s contract from `bestcell`'s part. -/
theorem targetcell_of_core {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (hcore : CoreSpec rows g gw lab ptn labv ptnv level hint M R ra) :
    targetcellContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra :=
  targetcell_of_k93 rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
    fun os t vs hb htrom hal heq => k93_of hcore os t vs hb htrom hal heq


/-! ## The contracts -/

/-- `targetcell` (chunk 52, `0x4091b0`) meets `targetcellContract`. -/
theorem dense_targetcell_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    targetcellContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra :=
  targetcell_of_core rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
    fun t b bs vs s hc hrom hal hn0 hn hnM hM0 hM hlev =>
      TargetcellCore.targetcell_core t ra rows g gw lab ptn labv ptnv level hint M b (Heap ⋆ R)
        bs vs s hc hrom hal hn0 hn hnM hM0 hM hlev

/-- The routine at the `targetcell` dispatch slot (`targetcellA`) meets the contract there.
Rule 2: this is the one instantiation line; the search (`dense_maketargetcell_spec`) and the
bundle (`DenseDispatch`) reach `targetcell` only through it. -/
theorem dense_targetcellA_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (hint : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel hint
      M dnSz dn R ra :=
  Track3.Targetcell.dense_t3_targetcell_spec'
    (fun _ h => ⟨h.n0, h.nlt, h.nM, h.M0, h.Mlt, h.levlt, h.tclt, h.hintlt, h.hintge, h.vH, h.vM,
      h.vN, h.lab, h.ptn, h.ptnLast, h.al, h.bW, h.bB, h.bS⟩)
    rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra
    (by rw [show Int64.ofInt Track3.Targetcell.oldTargetcellA = denseTargetcell from
          Fn.Mtc.oldTargetcell_entry]
        exact dense_targetcell_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)

/-- `maketargetcell` (chunk 33, `0x406020`) meets `maketargetcellContract`, calling
`targetcell` through its function-pointer argument. -/
theorem dense_maketargetcell_spec {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64) (psz ppos : BitVec 64)
    (sz pos : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    maketargetcellContract rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz
      pos M dnSz dn R ra :=
  Fn.maketargetcell_of_targetcell (fun rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra =>
    dense_targetcellA_spec rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)
    rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz pos M dnSz dn R ra

end Track4.Targetcell
