import Track4.Sp.Fn.T3Sortints.Inv

/-!
# `t3s_sortints`: the entry of the `k ≥ 3` path and the min/max loop (any layout)

* `big_entry` (0..15): `cmp $2, %esi; ja .Lsi_big; mov %esi, %r8d; movl (%rdi), %eax;
  mov %rax, %rdx; mov $1, %ecx`, to `SM 1 x₀ x₀` at `.Lsi_mm` (16);
* `mm_step` (16..24): one round of the min/max loop.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open Track4.Fn (ofNat32_toNat ofNat_toNat_u64 ofInt_toInt_mul ofInt_zero64 ofNat_toNat_bv ofInt_disp_zero)

theorem r8_val (v : BitVec 64) (n : Nat) (h : v.setWidth 32 = BitVec.ofNat 32 n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 v.toNat) = BitVec.ofNat 64 n := by
  have h' := congrArg BitVec.toNat h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h' ⊢
  omega

theorem idx_addr (a : BitVec 64) (k i : Nat) :
    a + BitVec.ofNat 64 i * BitVec.ofInt 64 ((k : Nat) : Int) = a + BitVec.ofNat 64 (k * i) := by
  rw [BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_comm]

theorem inc64 (i : Nat) : 1#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_comm]

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem big_entry (P : Par) (hok : P.Ok) (hl : 3 ≤ P.len) (Q : MachineState → Prop)
    (K : Hid <| ∀ s, SM P 1 (x P 0) (x P 0) s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 16⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨P.t, siProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨⟨-, hdf, hm⟩, hrdi, hrsi, hb, hl31, hx, hp4, hp⟩ := hok
  sym => kstep 1; tactic =>
  rename_i v st0
  have hcf : st0.cf = decide (P.len < 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, cf_sub32, BitVec.toNat_ofNat]
    try (simp only [decide_eq_decide]; omega)
  have hzf : st0.zf = decide (P.len = 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, zf_sub32, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st0 v
  sym => kstep 1; tactic =>
  simp only [hcf, hzf, show decide (P.len < 2) = false by simp; omega,
    show decide (P.len = 2) = false by simp; omega, Bool.not_false, Bool.and_self, ↓reduceIte]
  obtain ⟨F0, h0⟩ := ld_entry hm (i := P.start) (by omega)
  sym =>
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  have hx0 : P.X[P.start]! < 2 ^ 31 := hx _ (by omega) (by omega)
  have hza := zx_nat (show P.X[P.start]! < 2 ^ 32 by omega)
  exact K.out _ ⟨⟨rfl, hdf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, body_of_entry hm,
    r8_val _ _ hrsi (by omega), rfl,
    by simp only [x, Nat.add_zero]; exact hza,
    by simp only [x, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hza,
    Nat.le_refl _, by omega, fun q hq => by
      have : q = 0 := by omega
      subst this; exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
    by simp only [x, Nat.add_zero]; exact hx0, by simp only [x, Nat.add_zero]; exact hx0⟩

set_option maxHeartbeats 2000000 in
theorem mm_step (P : Par) (hB : Base P) (i lo hi : Nat) (s : MachineData) (hs : SM P i lo hi s)
    (hil : i < P.len) (Q : MachineState → Prop)
    (K1 : Hid <| i + 1 < P.len → ∀ s', SM P (i + 1) (min lo (x P i)) (max hi (x P i)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 16⟩)
    (K2 : Hid <| P.len ≤ i + 1 → ∀ s', SM P (i + 1) (min lo (x P i)) (max hi (x P i)) s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 25⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 16⟩ := by
  obtain ⟨hfx, hrsi, ⟨Bv, hm⟩, hr8, hrcx, hrax, hrdx, hi1, hin, hbnd, hlo, hhi⟩ := hs
  have hxi : P.X[P.start + i]! < 2 ^ 31 := hB.hx i hil
  obtain ⟨F0, h0⟩ := ld_x hm (i := P.start + i) (by have := hB.hb; omega)
  have hrdi : s.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start) := by
    rw [hfx.rdi]; exact hB.hrdi
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq h0 ?_
    kaddr
    rw [hrdi, hrcx, idx_addr]; exact (x_addr _ _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [show arrInt P.X (P.start + i) = ((P.X[P.start + i]! : Nat) : Int) from rfl,
    zx_nat (show P.X[P.start + i]! < 2 ^ 32 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 st1
  have hcf1 : st1.cf = decide (lo < P.X[P.start + i]!) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; omega
  have hzf1 : st1.zf = decide (lo = P.X[P.start + i]!) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, zf_sub64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st1 v1
  sym =>
  kstep 1
  tactic =>
  rename_i vr
  have hvr : vr = BitVec.ofNat 64 (min lo P.X[P.start + i]!) := by
    simp (config := { zetaDelta := true }) only [hcf1, hzf1, hrax, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split
    · rename_i h; simp at h; rw [Nat.min_eq_right (by omega)]
    · rename_i h; simp at h; rw [Nat.min_eq_left (by omega)]
  clear_value vr
  subst hvr
  sym =>
  kstep 1
  tactic =>
  rename_i v2 st2
  have hcf2 : st2.cf = decide (hi < P.X[P.start + i]!) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; omega
  clear_value st2 v2
  sym =>
  kstep 1
  tactic =>
  rename_i vd
  have hvd : vd = BitVec.ofNat 64 (max hi P.X[P.start + i]!) := by
    simp (config := { zetaDelta := true }) only [hcf2, hrdx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    split
    · rename_i h; simp at h; rw [Nat.max_eq_right (by omega)]
    · rename_i h; simp at h; rw [Nat.max_eq_left (by omega)]
  clear_value vd
  subst hvd
  sym =>
  kstep 1
  tactic =>
  rename_i vc st3
  have hvc : vc = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [hrcx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inc64 i
  clear_value vc st3
  subst hvc
  sym =>
  kstep 1
  tactic =>
  rename_i v4 st4
  have hcf4 : st4.cf = decide (i + 1 < P.len) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; have := hB.hl; omega
  clear_value st4 v4
  have hS : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.regs.rdi = s.regs.rdi →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rsi = s.regs.rsi → s'.dmem = s.dmem → s'.regs.r8 = s.regs.r8 →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1) →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (min lo P.X[P.start + i]!) →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (max hi P.X[P.start + i]!) →
      SM P (i + 1) (min lo P.X[P.start + i]!) (max hi P.X[P.start + i]!) s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    refine ⟨⟨e1.trans hfx.rsp, e2.trans hfx.df, e3.trans hfx.rdi, e4.trans hfx.rbx,
      e5.trans hfx.rbp, e6.trans hfx.r12, e7.trans hfx.r13, e8.trans hfx.r14, e9.trans hfx.r15⟩,
      e10.trans hrsi, ⟨Bv, e11 ▸ hm⟩, by rw [e12]; exact hr8, e13, e14, e15, by omega, by omega,
      fun q hq => ?_, by omega, by omega⟩
    simp only [x] at hbnd ⊢
    by_cases hqi : q < i
    · have := hbnd q hqi; constructor <;> omega
    · have : q = i := by omega
      subst this; constructor <;> omega
  sym =>
  kstep 1
  tactic =>
  by_cases hlt : i + 1 < P.len
  · simp only [hcf4, hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out hlt _ (hS _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [hcf4, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K2.out (by omega) _ (hS _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

end
end Track3.SpSortints
