import Track4.Sp.Fn.T3Targetcell.ST1Lib

/-!
# `t3s_targetcell`'s entry guard (instructions 0 to 8, and `.Lsc_old`), for any layout (agent ST1)

```
movslq 24(%rsp), %rax
cmpq 0x4343f0, %rax;  ja .Lsc_old     # n > work1_sz
cmpq 0x4343e0, %rax;  ja .Lsc_old     # n > work2_sz
cmpq 0x4343d0, %rax;  ja .Lsc_old     # n > work3_sz
cmpq 0x4343c0, %rax;  ja .Lsc_old     # n > work4_sz
.Lsc_old: jmp 0x409610                # label 198, jmp 199
```
`segG_ok : SegG`, as the dense iteration's `PlumbGuard.lean` (its helpers `ja_cond`, `low4`,
`low4_sx`, `gagree` are `T3Refine/Guard.lean`'s).
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track3.Refine (Agree THide ja_cond low4 low4_len low4_sx)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg] {t : MachineData} {vn z1 z2 z3 z4 : BitVec 64}

set_option maxHeartbeats 4000000 in
/-- `.Lsc_old: jmp 0x409610`. -/
private theorem st1_g_old (s : MachineData) (ha : Agree t s) :
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4)
      ⟨s, t3sProg.toExecutable.addrOf 198⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨ha, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- `cmpq work4_sz, %rax; ja .Lsc_old`. -/
private theorem st1_g4 (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide ((BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z1.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z2.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z3.toNat))
    {F : Mem 64 → Prop} (h4 : s.dmem =⋆ Eq ((Int.toBytes 8 z4.toInt).At work4SzA) ⋆ F) :
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4)
      ⟨s, t3sProg.toExecutable.addrOf 7⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h4 (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hc : (!st1.cf && !st1.zf) =
      decide (z4.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, hrax]
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : z4.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat
  · simp only [hc, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_g_old _ (gagree ha)
  simp only [hc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨gagree ha, Or.inr ⟨rfl, hrax, hh.out.1, hh.out.2.1, hh.out.2.2, by omega⟩⟩

set_option maxHeartbeats 1000000 in
/-- `cmpq work3SzA, %rax; ja .Lsc_old`. -/
private theorem st1_g3 (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide ((BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z1.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z2.toNat))
    {F : Mem 64 → Prop} (hz : s.dmem =⋆ Eq ((Int.toBytes 8 z3.toInt).At work3SzA) ⋆ F)
    {F4 : Mem 64 → Prop} (h4 : s.dmem =⋆ Eq ((Int.toBytes 8 z4.toInt).At work4SzA) ⋆ F4) :
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4)
      ⟨s, t3sProg.toExecutable.addrOf 5⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hz (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hc : (!st1.cf && !st1.zf) =
      decide (z3.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, hrax]
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : z3.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat
  · simp only [hc, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_g_old _ (gagree ha)
  simp only [hc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact st1_g4 _ (gagree ha) hrax (THide.mk ⟨hh.out.1, hh.out.2, by omega⟩) h4

set_option maxHeartbeats 1000000 in
/-- `cmpq work2SzA, %rax; ja .Lsc_old`. -/
private theorem st1_g2 (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide ((BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ z1.toNat))
    {F : Mem 64 → Prop} (hz : s.dmem =⋆ Eq ((Int.toBytes 8 z2.toInt).At work2SzA) ⋆ F)
    {F3 : Mem 64 → Prop} (h3 : s.dmem =⋆ Eq ((Int.toBytes 8 z3.toInt).At work3SzA) ⋆ F3)
    {F4 : Mem 64 → Prop} (h4 : s.dmem =⋆ Eq ((Int.toBytes 8 z4.toInt).At work4SzA) ⋆ F4) :
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4)
      ⟨s, t3sProg.toExecutable.addrOf 3⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hz (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hc : (!st1.cf && !st1.zf) =
      decide (z2.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, hrax]
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : z2.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat
  · simp only [hc, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_g_old _ (gagree ha)
  simp only [hc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact st1_g3 _ (gagree ha) hrax (THide.mk ⟨hh.out, by omega⟩) h3 h4

set_option maxHeartbeats 1000000 in
/-- `cmpq work1SzA, %rax; ja .Lsc_old`. -/
private theorem st1_g1 (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    {F : Mem 64 → Prop} (hz : s.dmem =⋆ Eq ((Int.toBytes 8 z1.toInt).At work1SzA) ⋆ F)
    {F2 : Mem 64 → Prop} (h2 : s.dmem =⋆ Eq ((Int.toBytes 8 z2.toInt).At work2SzA) ⋆ F2)
    {F3 : Mem 64 → Prop} (h3 : s.dmem =⋆ Eq ((Int.toBytes 8 z3.toInt).At work3SzA) ⋆ F3)
    {F4 : Mem 64 → Prop} (h4 : s.dmem =⋆ Eq ((Int.toBytes 8 z4.toInt).At work4SzA) ⋆ F4) :
    Eventually (step1 t3sProg.toExecutable) (GuardPost t vn z1 z2 z3 z4)
      ⟨s, t3sProg.toExecutable.addrOf 1⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hz (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hc : (!st1.cf && !st1.zf) =
      decide (z1.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, hrax]
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : z1.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat
  · simp only [hc, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact st1_g_old _ (gagree ha)
  simp only [hc, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact st1_g2 _ (gagree ha) hrax (THide.mk (by omega)) h2 h3 h4

end

set_option maxHeartbeats 1000000 in
/-- **`t3s_targetcell`'s entry guard**, for any layout of its chunk. -/
theorem segG_ok [WellFormedLayout t3sProg] : SegG := by
  intro t vn z1 z2 z3 z4 F0 F1 F2 F3 F4 hn h1 h2 h3 h4
  have ha := Agree.refl t
  have hn4 := low4 hn
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hn4 (by kaddr; rfl)
  case h_len => exact low4_len _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, low4_sx]
  exact st1_g1 _ (gagree ha) rfl h1 h2 h3 h4

end Track3.SpTargetcell
