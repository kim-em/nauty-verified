import Track4.Sp.Fn.T3Sortints.Mm

/-!
# `t3s_sortints`: the window block (25..31) and the fallback jump (76..77) (any layout)

* `win_spec` (25..31): `andq $-64, %rax; subq %rax, %rdx; shrq $6, %rdx; cmpq $63, %rdx;
  ja .Lsi_old; leaq 1(%rdx), %r10; xorl %ecx, %ecx`, from `SM n lo hi` to `SOld` at 76 or
  `SZ base W 0` at 32, `base = lo - lo % 64`, `W = (hi - base) / 64 + 1`;
* `old_spec` (76..77): `jmp` to `addrOf 78 + -23213`, `Old`.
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

theorem m64_bits : ∀ i : Fin 64, (18446744073709551552#64).getLsbD i.val = decide (6 ≤ i.val) := by
  decide

theorem and_m64 (v : BitVec 64) : v &&& 18446744073709551552#64 = (v >>> 6) <<< 6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := m64_bits ⟨i, hi⟩
  simp only at h
  simp only [BitVec.getLsbD_and, h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases h6 : 6 ≤ i
  · simp [h6, show ¬ i < 6 by omega, show 6 + (i - 6) = i by omega]
  · simp [h6, show i < 6 by omega]

theorem and_m64_toNat (v : BitVec 64) :
    (v &&& 18446744073709551552#64).toNat = v.toNat - v.toNat % 64 := by
  rw [and_m64, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have := v.isLt
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : v.toNat / 2 ^ 6 * 2 ^ 6 = v.toNat - v.toNat % 64 := by
    have := Nat.div_add_mod v.toNat 64; simp only [show (2:Nat) ^ 6 = 64 from rfl]; omega
  rw [h1]; apply Nat.mod_eq_of_lt; omega

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem win_spec (P : Par) (hB : Base P) (hl3 : 3 ≤ P.len) (lo hi : Nat) (s : MachineData)
    (hs : SM P P.len lo hi s) (Q : MachineState → Prop)
    (K1 : Hid <| ∀ s', SOld P s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 76⟩)
    (K2 : Hid <| Win P (lo - lo % 64) ((hi - (lo - lo % 64)) / 64 + 1) → ∀ Bv s',
      SZ P (lo - lo % 64) ((hi - (lo - lo % 64)) / 64 + 1) 0 Bv s' →
      Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 32⟩) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 25⟩ := by
  obtain ⟨hfx, hrsi, ⟨Bv, hm⟩, hr8, hrcx, hrax, hrdx, hi1, hin, hbnd, hlo, hhi⟩ := hs
  sym =>
  kstep 1
  tactic =>
  rename_i va af0
  have hva : va = BitVec.ofNat 64 (lo - lo % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, and_m64_toNat, BitVec.toNat_ofNat]
    omega
  clear_value va
  subst hva
  have hbase : lo - lo % 64 ≤ hi := by
    have := hbnd 0 (by omega); omega
  sym =>
  kstep 1
  tactic =>
  rename_i vd st1
  have hvd : vd = BitVec.ofNat 64 (hi - (lo - lo % 64)) := by
    apply BitVec.eq_of_toNat_eq
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  clear_value vd st1
  subst hvd
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have hsh : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (hi - (lo - lo % 64))).toNat).toNat).ushiftRight 6 =
      BitVec.ofNat 64 ((hi - (lo - lo % 64)) / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [hsh]
  sym =>
  kstep 1
  tactic =>
  rename_i v2 st2
  have hcf2 : st2.cf = decide ((hi - (lo - lo % 64)) / 64 < 63) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, cf_sub64, BitVec.toNat_ofNat]
    simp only [decide_eq_decide]; omega
  have hzf2 : st2.zf = decide ((hi - (lo - lo % 64)) / 64 = 63) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, zf_sub64, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st2 v2
  sym =>
  kstep 1
  tactic =>
  by_cases hw : 63 < (hi - (lo - lo % 64)) / 64
  · simp only [hcf2, hzf2, show decide ((hi - (lo - lo % 64)) / 64 < 63) = false by simp; omega,
      show decide ((hi - (lo - lo % 64)) / 64 = 63) = false by simp; omega, Bool.not_false,
      Bool.and_self, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K1.out _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14, hfx.r15⟩,
      hrsi, ⟨Bv, hm⟩⟩
  · simp only [hcf2, hzf2, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [ite_eq_right_iff.mpr (by omega)]
    sym =>
    kstep 0
    kstep 1
    kstep 1
    tactic =>
    have hwin : Win P (lo - lo % 64) ((hi - (lo - lo % 64)) / 64 + 1) := by
      refine ⟨by omega, by omega, by omega, fun q hq => ?_, by omega, hl3⟩
      have := hbnd q hq
      simp only [x]
      have := Nat.div_add_mod (hi - (lo - lo % 64)) 64
      constructor <;> omega
    refine K2.out hwin Bv _ ⟨⟨hfx.rsp, hfx.df, hfx.rdi, hfx.rbx, hfx.rbp, hfx.r12, hfx.r13, hfx.r14,
      hfx.r15⟩, hrsi, hm, fun j hj => absurd hj (Nat.not_lt_zero _), hr8, ?_, rfl, ?_, by omega⟩
    · simp (config := { zetaDelta := true })
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
        Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero]
      rw [show Int64.toInt 1 = ((1 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofNat_add]

theorem old_spec (P : Par) (s : MachineData) (hs : SOld P s) (Q : MachineState → Prop)
    (K : Hid <| ∀ st, Old P (siProg.toExecutable.addrOf 78 + -23213) st → Q st) :
    Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 76⟩ := by
  obtain ⟨hfx, hrsi, hm⟩ := hs
  sym =>
  kstep 0
  kstep 1
  tactic =>
  exact .done _ (K.out _ ⟨rfl, hfx, hrsi, hm⟩)

end

end Track3.SpSortints
