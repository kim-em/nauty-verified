import Track4.Fn.T3Permset.Entry

/-!
# `t3_permset`: the word loop's head and tail, and the `ret` (Tier A)

`.Lpm_word` (13): `mov (%rdi,%r9,8), %rax` (word `wi` of `set1`: `rdi + 8 (wi - m) = set1 + 8 wi`);
`test %rax, %rax; je .Lpm_next`. `.Lpm_next` (33): `add $256, %r11; inc %r9; jne .Lpm_word`
(`r9 = wi + 1 - m` is zero exactly at the last word). 37: `ret`.
-/

namespace Track3.Permset

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr words arrInt)
open Track4.Fn (ofNat_toNat_shr0' ofNat_toNat_bv)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout pmProg]

set_option maxHeartbeats 2000000 in
/-- `.Lpm_word`: load word `wi` of `set1`; on to `.Lpm_next` if it is empty, else `.Lpm_bits`. -/
theorem word_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (Q : MachineState → Prop)
    (s : MachineData) (hl : WL t R ra p1 p2 pp w1 w2 perm M n wi s) (hwi : wi < M)
    (hM2 : M < 33554432)
    (hz : w1 wi = 0#64 → ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 33⟩)
    (hnz : w1 wi ≠ 0#64 → ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n wi s' →
      s'.regs.rax.toBitVec = w1 wi →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 17⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 13⟩ := by
  obtain ⟨hfx, hrdi, hr9, hr11⟩ := hl
  obtain ⟨F, hF⟩ := ld_p1 hfx.mem hwi
  rw [label_addr 13 "L40a928" (by decide)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hF ?_
    kaddr
    rw [hrdi, hr9, cellAddr, show BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [words, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = w1 wi := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self]
  clear_value vt; subst hvt
  have hl : ∀ s', s'.regs.rdi = s.regs.rdi → s'.regs.r9 = s.regs.r9 →
      s'.regs.r11 = s.regs.r11 → Fx t R ra p1 p2 pp w1 (words w2) perm M n s' →
      WL t R ra p1 p2 pp w1 w2 perm M n wi s' :=
    fun s' e1 e2 e3 hf => ⟨hf, e1 ▸ hrdi, e2 ▸ hr9, e3 ▸ hr11⟩
  by_cases hw : w1 wi = 0#64
  · have hc : (w1 wi == BitVec.zero 64) = true := by simp [hw, BitVec.zero]
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    exact hz hw _ (hl _ rfl rfl rfl (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  · have hc : (w1 wi == BitVec.zero 64) = false := by simpa [BitVec.zero] using hw
    simp only [hc]
    sym => kstep 1; tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hnz hw _ (hl _ rfl rfl rfl (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) rfl

set_option maxHeartbeats 2000000 in
/-- `.Lpm_next`: `add $256, %r11; inc %r9; jne .Lpm_word`. -/
theorem next_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) (perm : Array Nat) (M n wi : Nat) (Q : MachineState → Prop)
    (s : MachineData) (hl : WL t R ra p1 p2 pp w1 w2 perm M n wi s) (hwi : wi < M)
    (hM2 : M < 33554432)
    (hmore : wi + 1 < M → ∀ s', WL t R ra p1 p2 pp w1 w2 perm M n (wi + 1) s' →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 13⟩)
    (hdone : wi + 1 = M → ∀ s', Fx t R ra p1 p2 pp w1 (words w2) perm M n s' →
      Eventually (step1 pmProg.toExecutable) Q ⟨s', pmProg.toExecutable.addrOf 37⟩) :
    Eventually (step1 pmProg.toExecutable) Q ⟨s, pmProg.toExecutable.addrOf 33⟩ := by
  obtain ⟨hfx, hrdi, hr9, hr11⟩ := hl
  rw [label_addr 33 "L40a969" (by decide)]
  sym => kstep 2; tactic =>
  rename_i v11 _ v9 st
  have hv11 : v11 = pp + BitVec.ofNat 64 (256 * (wi + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hr11]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hv9 : v9 = BitVec.ofNat 64 (wi + 1) - BitVec.ofNat 64 M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hr9]
    bv_omega
  have hzf : st.zf = decide (wi + 1 = M) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hr9]
    rw [show BitVec.ofNat 64 wi - BitVec.ofNat 64 M + 1 =
      BitVec.ofNat 64 (wi + 1) - BitVec.ofNat 64 M by bv_omega, Track4.cond_z64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · rintro rfl; rfl
  clear_value st v9 v11
  subst hv9 hv11
  sym => kstep 1; tactic =>
  by_cases he : wi + 1 = M
  · simp only [hzf, he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hdone he _ (hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [hzf, he, decide_false, Bool.not_false, ↓reduceIte]
    exact hmore (by omega) _ ⟨hfx.of_eq _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      hrdi, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- `ret`: back to `ra` with `set2` holding `w2`. -/
theorem ret_spec (t : MachineData) (R : Mem 64 → Prop) (ra : Int64) (p1 p2 pp : BitVec 64)
    (w1 w2 : Nat → BitVec 64) {n : Nat} (sv : VSet n) (perm : Array Nat) (M : Nat)
    (s : MachineData) (hfx : Fx t R ra p1 p2 pp w1 (words w2) perm M n s)
    (hrep : SetRep w2 M (sv.permset perm)) :
    Eventually (step1 pmProg.toExecutable) (Track4.Fn.Permset.PDone t R ra p1 p2 pp w1 sv perm M)
      ⟨s, pmProg.toExecutable.addrOf 37⟩ := by
  obtain ⟨F, hF⟩ := ld_ret hfx.mem
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hfx.rsp]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Fn.Permset.sep_at_eq' hF (by
      simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, w2, hrep, ⟨?_, hfx.df, ⟨hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
    hfx.r15⟩, ret_mem hfx.mem⟩, hfx.rom⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]

end

end Track3.Permset
