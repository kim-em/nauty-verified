import Track4.Fn.T3Targetcell.Segs
import Track4.Fn.T3Refine.Guard

/-!
# `t3_targetcell`'s entry guard (instructions 0 to 8, and `.Ltc_old`), for any layout (Tier A)

```
movslq 24(%rsp), %rax;  cmpq 0x4303b0, %rax;  ja .Ltc_old     # n > workperm_sz
movslq 16(%rsp), %r10;  cmpq 0x4303c0, %r10;  ja .Ltc_old     # m > workset_sz
leaq 2(%rax), %r11;     cmpq 0x4303a0, %r11;  ja .Ltc_old     # n + 2 > bucket_sz
.Ltc_old: jmp 0x4091b0                                          # label 237, jmp 238
```
`seg_guard : SegG`: from the stack words of `n` (`rsp + 24`) and `m` (`rsp + 16`) and the three
size statics, the guard ends at the old `targetcell` (`tOld = addrOf 239 - 4557`) or at
`kFast = 9` with the sizes large enough and `rax`, `r10` the sign-extended `n`, `m`, having
changed only `rax`, `r10`, `r11` and the flags (`Agree`). The proof is `T3Refine/Guard.lean`'s
with the offsets of `targetcell`'s stack arguments; its helpers (`ja_cond`, `low4`, `low4_sx`,
`gagree`) are imported from there.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track3.Refine (Agree workpermSzA bucketSzA worksetSzA THide GHeadOk ja_cond low4 low4_len
  low4_sx)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout t3tcProg] {t : MachineData} {vn vM wp bk ws : BitVec 64}

set_option maxHeartbeats 4000000 in
/-- `.Ltc_old: jmp 0x4091b0`. -/
private theorem g_old (s : MachineData) (ha : Agree t s) :
    Eventually (step1 t3tcProg.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3tcProg.toExecutable.addrOf 237⟩ := by
  sym => kstep 1; tactic =>
  exact .done _ ⟨ha, Or.inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- `leaq 2(%rax), %r11; cmpq bucket_sz, %r11; ja .Ltc_old`. -/
private theorem g_b (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hr10 : s.regs.r10.toBitVec = BitVec.signExtend 64 (vM.setWidth 32))
    (hh : THide (GHeadOk vn wp ∧ (BitVec.signExtend 64 (vM.setWidth 32)).toNat ≤ ws.toNat))
    {F : Mem 64 → Prop} (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F) :
    Eventually (step1 t3tcProg.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3tcProg.toExecutable.addrOf 6⟩ := by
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
  exact .done _ ⟨gagree ha, Or.inr ⟨rfl, hrax, hr10, hh.out.1, by omega, hh.out.2⟩⟩

set_option maxHeartbeats 1000000 in
/-- `movslq 16(%rsp), %r10; cmpq workset_sz, %r10; ja .Ltc_old`. -/
private theorem g_m (s : MachineData) (ha : Agree t s)
    (hrax : s.regs.rax.toBitVec = BitVec.signExtend 64 (vn.setWidth 32))
    (hh : THide (GHeadOk vn wp)) {F : Mem 64 → Prop}
    (hM : s.dmem =⋆ Eq ((Int.toBytes 8 vM.toInt).At (s.regs.rsp.toBitVec + 16#64)) ⋆ F)
    {F' : Mem 64 → Prop} (hws : s.dmem =⋆ Eq ((Int.toBytes 8 ws.toInt).At worksetSzA) ⋆ F')
    {F'' : Mem 64 → Prop} (hbk : s.dmem =⋆ Eq ((Int.toBytes 8 bk.toInt).At bucketSzA) ⋆ F'') :
    Eventually (step1 t3tcProg.toExecutable) (GuardPost t vn vM wp bk ws)
      ⟨s, t3tcProg.toExecutable.addrOf 3⟩ := by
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
  simp only [low4_sx]
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : ws.toNat < (BitVec.signExtend 64 (vM.setWidth 32)).toNat
  · simp only [hc, h3, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact g_old _ (gagree ha)
  simp only [hc, h3, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact g_b _ (gagree ha) hrax rfl (THide.mk ⟨hh.out, by omega⟩) hbk

end

set_option maxHeartbeats 1000000 in
/-- **`t3_targetcell`'s entry guard**, for any layout of its chunk. -/
theorem seg_guard [WellFormedLayout t3tcProg] : SegG := by
  intro t vn vM wp bk ws F1 F2 F3 F4 F5 hm hM hwp hbk hws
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

end Track3.Targetcell
