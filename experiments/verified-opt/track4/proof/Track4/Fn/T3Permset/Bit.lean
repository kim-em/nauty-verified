import Track4.Fn.T3Permset.Word

/-!
# `t3_permset`: one step of `.Lpm_bits` (indices 17..32) (Tier A)

`mov %rax, %rdx; neg %rdx; xor %rax, %rdx; popcnt %rdx, %rcx` is `b`, the last set bit of `x`
(`cpop_xor_neg`); `lea -1(%rax), %rdx; and %rdx, %rax` clears it (`and_sub_one_eq`).
`movslq (%r11,%rcx,4), %rdx` reads `perm[64 wi + b]` (in bounds: `taken_lt`);
`mov %edx, %ecx; shr $6, %rdx; lea (%rsi,%rdx,8), %rdx; movabs $MIN, %r8; shr %cl, %r8;
or %r8, (%rdx)` or-s `bit(v % 64)` into cell `v / 64 < m` of `set2` (`addW`), the only store.
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr words arrInt addW)
open Track4.Fn (ofNat_toNat_shr0' ofNat_toNat_bv)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout pmProg]

set_option maxHeartbeats 2000000 in
/-- `mov %rax, %rdx; neg %rdx; xor %rax, %rdx; popcnt %rdx, %rcx; lea -1(%rax), %rdx;
and %rdx, %rax`: `rcx = b` (the last set bit of `x`), `rax = x ^^^ bitAt b`. -/
theorem lowbit_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (x : BitVec 64) (b : Nat)
    (hb : LastBit x b) (Q : MachineState → Prop)
    (s : MachineData) (hl : WL t R ra p1 p2 pp w1 w2 perm M n wi s)
    (hrax : s.regs.rax.toBitVec = x)
    (hk : ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 b → s'.regs.rax.toBitVec = x ^^^ bitAt b →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 24⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 17⟩ := by
  obtain ⟨hfx, hrdi, hr9, hr11⟩ := hl
  rw [label_addr 17 "L40a931" (by decide)]
  sym => kstep 6; tactic =>
  rename_i vneg _ vxor _ vpop _ vand _
  have hvneg : vneg = -x := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax]
    done
  have hvxor : vxor = x ^^^ -x := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax, hvneg]
    exact BitVec.xor_comm _ _
  have hvpop : vpop = BitVec.ofNat 64 b := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hvxor]
    exact cpop_xor_neg hb
  have hvand : vand = x ^^^ bitAt b := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax,
      Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64,
      BitVec.add_zero]
    have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := by decide +kernel
    rw [e1, ← BitVec.sub_eq_add_neg, and_sub_one_eq hb]
  clear_value vneg vxor vpop vand
  subst hvpop hvand
  exact hk _ ⟨hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hrdi, hr9, hr11⟩ rfl rfl

theorem min_shr : ∀ j < 64, (9223372036854775808#64).ushiftRight j = bitAt j := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- `or %r8, (%rdx)` with `rdx = &set2[v / 64]`, `r8 = bit(v % 64)`: `ADDELEMENT(set2, v)`, the
only write to `set2` in the bit loop: cell `v / 64 < m` becomes `w2 (v / 64) ||| bitAt (v % 64)`;
every other cell, and all other memory, is unchanged. -/
theorem or2_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n v : Nat) (hvM : v / 64 < M)
    (Q : MachineState → Prop) (s : MachineData)
    (hfx : Fx t R ra p1 p2 pp w1 (words w2) perm M n s)
    (hrdx : s.regs.rdx.toBitVec = cellAddr 8 p2 (v / 64))
    (hr8 : s.regs.r8.toBitVec = bitAt (v % 64))
    (hk : ∀ s', Fx t R ra p1 p2 pp w1 (words (addW w2 v)) perm M n s' →
      s'.regs.rax = s.regs.rax → s'.regs.rdi = s.regs.rdi → s'.regs.r9 = s.regs.r9 →
      s'.regs.r11 = s.regs.r11 →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 31⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 30⟩ := by
  have hsp := p2_split hfx.mem
  obtain ⟨F, hF⟩ := CellsAt.load hsp hvM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hF ?_
    kaddr
    rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine Track4.sep_at_eq hF ?_
    kaddr
    rw [hrdx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  simp only [hrdx, Track4.Fn.Permset.or_val', hr8]
  have hm1 := p2_join (Track4.CellsAt.addW hsp hvM)
  generalize Mem.storeInt s.dmem (cellAddr 8 p2 (v / 64)) 8
    (w2 (v / 64) ||| bitAt (v % 64)).toInt = dm1 at hm1 ⊢
  exact hk _ ⟨hfx.rsp, hfx.df, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14, hfx.r15, hfx.rom,
    hfx.rsi, hm1⟩ rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
/-- `movslq (%r11,%rcx,4), %rdx` (`v = perm[64 wi + b]`); `mov %edx, %ecx; shr $6, %rdx;
lea (%rsi,%rdx,8), %rdx; movabs $MIN, %r8; shr %cl, %r8; or %r8, (%rdx)`: `set2 = addW w2 v`. -/
theorem or_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (b : Nat) (hb : b < 64)
    (hu : 64 * wi + b < n) (hpu : perm[64 * wi + b]! < n) (hnM : n ≤ 64 * M) (hM2 : M < 33554432)
    (Q : MachineState → Prop)
    (s : MachineData) (hl : WL t R ra p1 p2 pp w1 w2 perm M n wi s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 b)
    (hk : ∀ s', WL t R ra p1 p2 pp w1 (addW w2 perm[64 * wi + b]!) perm M n wi s' →
      s'.regs.rax = s.regs.rax →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 31⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 24⟩ := by
  obtain ⟨hfx, hrdi, hr9, hr11⟩ := hl
  obtain ⟨Fp, hp⟩ := ld_pp hfx.mem hu
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hr11, hrcx, cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv31 : perm[64 * wi + b]! < 2 ^ 31 := by omega
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
    Track4.signExtend_ofNat32' hv31]
  generalize hv : perm[64 * wi + b]! = v at hv31 hk hpu
  sym => kstep 2; tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have hsh : (BitVec.ofNat 64 v).ushiftRight 6 = BitVec.ofNat 64 (v / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [ofNat_toNat_bv, hsh, Track4.Fn.Permset.sw64' (by omega : v < 2 ^ 32)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    Track4.Fn.Permset.sw64' (by omega : v < 2 ^ 32)]
  sym => kstep 2; tactic =>
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = v % 64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  by_cases h0 : v % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine or2_spec t R ra p1 p2 pp w1 w2 perm M n v (by omega) Q _
      (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ (by rw [h0]; rfl)
      (fun s'' hf ha hdi h9 h11 => hk s'' ⟨hf, by rw [hdi]; exact hrdi, by rw [h9]; exact hr9,
        by rw [h11]; exact hr11⟩ ha)
    simp only [Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, ofNat_toNat_bv,
      Track4.Fn.ofInt_toInt_mul, BitVec.setWidth_eq, Track4.Fn.ofInt_disp_zero, BitVec.add_zero,
      hfx.rsi]
    exact (Track4.Fn.Permset.cell8_addr p2 (v / 64)).symm
  · have h1 : (v % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show v % 64 < 64 from Nat.mod_lt _ (by omega)]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      refine or2_spec t R ra p1 p2 pp w1 w2 perm M n v (by omega) Q _
        (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ (min_shr _ (Nat.mod_lt _ (by omega)))
        (fun s'' hf ha hdi h9 h11 => hk s'' ⟨hf, by rw [hdi]; exact hrdi, by rw [h9]; exact hr9,
          by rw [h11]; exact hr11⟩ ha)
      simp only [Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, ofNat_toNat_bv,
        Track4.Fn.ofInt_toInt_mul, BitVec.setWidth_eq, Track4.Fn.ofInt_disp_zero, BitVec.add_zero,
        hfx.rsi]
      exact (Track4.Fn.Permset.cell8_addr p2 (v / 64)).symm
    · sym => kstep 0; tactic =>
      refine or2_spec t R ra p1 p2 pp w1 w2 perm M n v (by omega) Q _
        (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ (min_shr _ (Nat.mod_lt _ (by omega)))
        (fun s'' hf ha hdi h9 h11 => hk s'' ⟨hf, by rw [hdi]; exact hrdi, by rw [h9]; exact hr9,
          by rw [h11]; exact hr11⟩ ha)
      simp only [Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, ofNat_toNat_bv,
        Track4.Fn.ofInt_toInt_mul, BitVec.setWidth_eq, Track4.Fn.ofInt_disp_zero, BitVec.add_zero,
        hfx.rsi]
      exact (Track4.Fn.Permset.cell8_addr p2 (v / 64)).symm

end

end Track3.Permset
