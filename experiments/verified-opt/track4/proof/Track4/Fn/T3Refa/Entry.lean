import Track4.Fn.T3Refa.Prog
import Track4.Fn.T3Refine.MainLib
import Track4.Fn.T3Refine.PlumbDefs

/-!
# `t3_refa`'s hot path (directives 0 to 9), for any layout (Tier A)

```
movslq 32(%rsp), %rax;  cmpq 0x4303b0, %rax;  ja .Lra_grow
movslq 24(%rsp), %r10;  cmpq 0x4303c0, %r10;  ja .Lra_grow
leaq 2(%rax), %r11;     cmpq 0x4303a0, %r11;  ja .Lra_grow
jmp t3_refine                                    # directive 9, target addrOf 10 - 2993
.Lra_grow:                                       # label, directive 10
```
`entry_spec`: the routine reaches `t3_refine` (the `jmp`'s target) or `.Lra_grow`, having
changed only `rax`, `r10`, `r11` and the flags (`Agree`). Which branch is taken does not matter
for the contract (t3_refine re-checks the sizes, the grow path re-reads them), so no comparison
is tracked.
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track3.Refine (Agree low4 low4_len workpermSzA worksetSzA bucketSzA)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- Where the hot path leaves the entry block. -/
def EntryPost [WellFormedLayout refaProg] (t : MachineData) (st : MachineState) : Prop :=
  Agree t st.data ∧
    (st.pc = refaProg.toExecutable.addrOf 10 + -2993 ∨ st.pc = refaProg.toExecutable.addrOf 10)

macro "gagree" ha:ident : term => `(⟨($ha).rsp, ($ha).rdi, ($ha).rsi, ($ha).rdx, ($ha).rcx, ($ha).r8,
  ($ha).r9, ($ha).rbx, ($ha).rbp, ($ha).r12, ($ha).r13, ($ha).r14, ($ha).r15, ($ha).df,
  ($ha).dmem, ($ha).rom⟩)

section
variable [WellFormedLayout refaProg] {t : MachineData}

set_option maxHeartbeats 1000000 in
theorem e_jmp (s : MachineData) (ha : Agree t s) :
    Eventually (step1 refaProg.toExecutable) (EntryPost t) ⟨s, refaProg.toExecutable.addrOf 9⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨ha, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
theorem e_b (s : MachineData) (ha : Agree t s) (bk : BitVec 64) {F : Mem 64 → Prop}
    (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F) :
    Eventually (step1 refaProg.toExecutable) (EntryPost t) ⟨s, refaProg.toExecutable.addrOf 6⟩ := by
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hbk (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (!st1.cf && !st1.zf) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨gagree ha, Or.inr rfl⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact e_jmp _ (gagree ha)

set_option maxHeartbeats 1000000 in
theorem e_m (s : MachineData) (ha : Agree t s) (vM ws bk : BitVec 64) {F : Mem 64 → Prop}
    (hM : s.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (s.regs.rsp.toBitVec + 24#64)) ⋆ F)
    {F' : Mem 64 → Prop} (hws : s.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F')
    {F'' : Mem 64 → Prop} (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F'') :
    Eventually (step1 refaProg.toExecutable) (EntryPost t) ⟨s, refaProg.toExecutable.addrOf 3⟩ := by
  have hM4 := low4 hM
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hM4 (by kaddr; rfl)
  case h_len => exact low4_len _
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hws (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v2 st2
  clear_value v2 st2
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (!st2.cf && !st2.zf) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨gagree ha, Or.inr rfl⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact e_b _ (gagree ha) bk hbk

end

set_option maxHeartbeats 1000000 in
/-- **`t3_refa`'s entry block**, for any layout of its chunk: to `t3_refine` or `.Lra_grow`. -/
theorem entry_spec [WellFormedLayout refaProg] (t : MachineData) (vn vM wp bk ws : BitVec 64)
    {F1 F2 F3 F4 F5 : Mem 64 → Prop}
    (hm : t.dmem =⋆ Eq ((Int.toBytes 8 vn.toInt).At (t.regs.rsp.toBitVec + 32#64)) ⋆ F1)
    (hM : t.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (t.regs.rsp.toBitVec + 24#64)) ⋆ F2)
    (hwp : t.dmem =⋆ Eq ((Int.toBytes 8 wp.toInt).At workpermSzA) ⋆ F3)
    (hbk : t.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F4)
    (hws : t.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F5) :
    Eventually (step1 refaProg.toExecutable) (EntryPost t) ⟨t, refaProg.toExecutable.addrOf 0⟩ := by
  have ha := Track3.Refine.Agree.refl t
  have hm4 := low4 hm
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hm4 (by kaddr; rfl)
  case h_len => exact low4_len _
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hwp (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v0 st0
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (!st0.cf && !st0.zf) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨gagree ha, Or.inr rfl⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact e_m _ (gagree ha) vM ws bk hM hws hbk

end Track3.Refa
