import Kraken.X64.OmniSemantics
import Kraken.X64.SysV

/-!
# Plumbing: what `t3_refine`'s entry guard reads and leaves alone

These definitions mention no image, so that the layout-generic proof of the guard (which
imports only its chunk's code module) can state its post with them.

* `GuardMem n M m`: naugraph.c's three `DYNALLSTAT` sizes, read from `.bss` (`bucket_sz` at
  `0x4303a0`, `workperm_sz` at `0x4303b0`, `workset_sz` at `0x4303c0`), are large enough for the
  fast path: `workperm_sz ≥ n`, `bucket_sz ≥ n + 2`, `workset_sz ≥ M`. Its field-level form
  is `GuardOk` (`Plumb.lean`).
* `Agree t s`: `s` differs from `t` at most in `rax`, `r10`, `r11`, the status flags and the
  vector registers: the guard's only effects.
-/

namespace Track3.Refine

open Kraken.X64

/-- `bucket_sz` (naugraph.c's `.bss`, `naugraphBase + 0x10`). -/
abbrev bucketSzA : BitVec 64 := 0x4303a0#64
/-- `workperm_sz` (`naugraphBase + 0x20`). -/
abbrev workpermSzA : BitVec 64 := 0x4303b0#64
/-- `workset_sz` (`naugraphBase + 0x30`). -/
abbrev worksetSzA : BitVec 64 := 0x4303c0#64

/-- **The dispatch condition, as the guard reads it**: the three size statics, as 8-byte
unsigned loads, are at least `n`, `n + 2` and `M`. -/
def GuardMem (n M : Nat) (m : DataMem) : Prop :=
  ∃ wp bk ws : Nat, m.loadInt workpermSzA 8 = some (wp : Int) ∧
    m.loadInt bucketSzA 8 = some (bk : Int) ∧ m.loadInt worksetSzA 8 = some (ws : Int) ∧
    n ≤ wp ∧ n + 2 ≤ bk ∧ M ≤ ws

/-- `s` agrees with `t` everywhere but `rax`, `r10`, `r11`, the flags and the vector
registers. -/
structure Agree (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  rdi : s.regs.rdi = t.regs.rdi
  rsi : s.regs.rsi = t.regs.rsi
  rdx : s.regs.rdx = t.regs.rdx
  rcx : s.regs.rcx = t.regs.rcx
  r8 : s.regs.r8 = t.regs.r8
  r9 : s.regs.r9 = t.regs.r9
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = t.df
  dmem : s.dmem = t.dmem
  rom : s.rom = t.rom

theorem Agree.refl (t : MachineData) : Agree t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `jb`/`jc` condition after `cmp %b, mem` (`a - b`): `a < b`, unsigned. -/
theorem jb_cond (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub]; omega

end Track3.Refine
