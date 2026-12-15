import Track4.Fn.T3Refine.T3Prog
import Track4.Fn.T3Refine.MainLib
import Track4.Fn.T3Refine.PlumbDefs

/-!
# `t3_refine`'s entry guard (instructions 0 to 8, and `.Lold`), for any layout (Tier A)

```
movslq 32(%rsp), %rax;  cmpq 0x4303b0, %rax;  ja .Lold     # n > workperm_sz
movslq 24(%rsp), %r10;  cmpq 0x4303c0, %r10;  ja .Lold     # m > workset_sz
leaq 2(%rax), %r11;     cmpq 0x4303a0, %r11;  ja .Lold     # n + 2 > bucket_sz
.Lold: jmp refine                                            # label 538, jmp 539
```
(unsigned 64-bit compares of the sign-extended `int`s). `guard_spec`: from the stack words of
`n` (`rsp + 32`) and `m` (`rsp + 24`) and the three size statics, the guard ends at the old
`refine` (the `jmp`'s target, `addrOf 597 - 9048`) or at the first `push` (`kPush = 9`) with
the sizes large enough, having changed only `rax`, `r10`, `r11` and the flags (`Agree`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- Where the guard leaves `t3_refine`. -/
def GuardPost [WellFormedLayout t3Prog] (t : MachineData) (vn vM wp bk ws : BitVec 64)
    (st : MachineState) : Prop :=
  Agree t st.data ∧
    (st.pc = t3Prog.toExecutable.addrOf 593 + -9197 ∨
     (st.pc = t3Prog.toExecutable.addrOf 9 ∧
      (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ wp.toNat ∧
      (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat ≤ bk.toNat ∧
      (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤ ws.toNat))

/-- The fields of `Agree` after a block that changed only `rax`, `r10`, `r11` and the flags. -/
macro "gagree" ha:ident : term => `(⟨($ha).rsp, ($ha).rdi, ($ha).rsi, ($ha).rdx, ($ha).rcx, ($ha).r8,
  ($ha).r9, ($ha).rbx, ($ha).rbp, ($ha).r12, ($ha).r13, ($ha).r14, ($ha).r15, ($ha).df,
  ($ha).dmem, ($ha).rom⟩)

/-- The first two size checks passed. -/
def GHeadOk (vn wp : BitVec 64) : Prop :=
  (BitVec.signExtend 64 (vn.setWidth 32)).toNat ≤ wp.toNat

/-- `ja` after `cmp %b, mem` (`a - b`, `a` the register): taken iff `b < a` unsigned. -/
theorem ja_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned) && !((a - b) == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  rw [jb_cond, cond_z64]
  by_cases h1 : a.toNat < b.toNat
  · have : a ≠ b := fun e => by subst e; omega
    simp [h1, this]; omega
  · by_cases h2 : a = b
    · subst h2; simp
    · have : b.toNat < a.toNat := by
        have : a.toNat ≠ b.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
        omega
      simp [h1, h2, this]

theorem low4_sx (v : BitVec 64) :
    BitVec.ofInt 32 (Int.ofBytes ((Int.toBytes 8 v.toInt).take 4)) = v.setWidth 32 := by
  rw [low4_val]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

section
variable [WellFormedLayout t3Prog] {t : MachineData} {vn vM wp bk ws : BitVec 64}

set_option maxHeartbeats 4000000 in
/-- `.Lold: jmp refine`. -/
theorem g_old (s : MachineData) (ha : Agree t s) :
    Eventually (step1 t3Prog.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3Prog.toExecutable.addrOf 591⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨ha, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- `leaq 2(%rax), %r11; cmpq bucket_sz, %r11; ja .Lold`. -/
theorem g_b (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide (GHeadOk vn wp ∧ (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤ ws.toNat))
    {F : Mem 64 → Prop} (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F) :
    Eventually (step1 t3Prog.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3Prog.toExecutable.addrOf 6⟩ := by
  sym =>
  kstep 1
  tactic =>
  kaddr
  simp only [show BitVec.ofInt 64 (Int64.toInt 2) = 2#64 from rfl, hrax]
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hbk (by kaddr; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hc : (!st1.cf && !st1.zf) =
      decide (bk.toNat < (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond]
  clear_value v1 st1
  sym =>
  kstep 1
  tactic =>
  by_cases h2 : bk.toNat < (BitVec.signExtend 64 (vn.setWidth 32) + 2#64).toNat
  · simp only [hc, h2, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact g_old _ (gagree ha)
  simp only [hc, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨gagree ha, Or.inr ⟨rfl, hh.out.1, by omega, hh.out.2⟩⟩

set_option maxHeartbeats 1000000 in
/-- `movslq 24(%rsp), %r10; cmpq workset_sz, %r10; ja .Lold`. -/
theorem g_m (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide (GHeadOk vn wp)) {F : Mem 64 → Prop}
    (hM : s.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (s.regs.rsp.toBitVec + 24#64)) ⋆ F)
    {F' : Mem 64 → Prop} (hws : s.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F')
    {F'' : Mem 64 → Prop} (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F'') :
    Eventually (step1 t3Prog.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3Prog.toExecutable.addrOf 3⟩ := by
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
  have hc : (!st2.cf && !st2.zf) =
      decide (ws.toNat < (BitVec.signExtend 64 (vM.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, low4_sx]
  clear_value v2 st2
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : ws.toNat < (BitVec.signExtend 64 (vM.setWidth 32)).toNat
  · simp only [hc, h3, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact g_old _ (gagree ha)
  simp only [hc, h3, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact g_b _ (gagree ha) hrax (THide.mk ⟨hh.out, by omega⟩) hbk

end

set_option maxHeartbeats 1000000 in
/-- **`t3_refine`'s entry guard**, for any layout of its chunk. -/
theorem guard_spec [WellFormedLayout t3Prog] (t : MachineData) (vn vM wp bk ws : BitVec 64)
    {F1 F2 F3 F4 F5 : Mem 64 → Prop}
    (hm : t.dmem =⋆ Eq ((Int.toBytes 8 vn.toInt).At (t.regs.rsp.toBitVec + 32#64)) ⋆ F1)
    (hM : t.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (t.regs.rsp.toBitVec + 24#64)) ⋆ F2)
    (hwp : t.dmem =⋆ Eq ((Int.toBytes 8 wp.toInt).At workpermSzA) ⋆ F3)
    (hbk : t.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F4)
    (hws : t.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F5) :
    Eventually (step1 t3Prog.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨t, t3Prog.toExecutable.addrOf 0⟩ := by
  have ha := Agree.refl t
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
  have hc : (!st0.cf && !st0.zf) =
      decide (wp.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Track4.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_eq, ja_cond, low4_sx]
  clear_value v0 st0
  simp only [low4_sx]
  sym =>
  kstep 1
  tactic =>
  by_cases h1 : wp.toNat < (BitVec.signExtend 64 (vn.setWidth 32)).toNat
  · simp only [hc, h1, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact g_old _ (gagree ha)
  simp only [hc, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact g_m _ (gagree ha) rfl (THide.mk (by unfold GHeadOk; omega)) hM hws hbk

end Track3.Refine
