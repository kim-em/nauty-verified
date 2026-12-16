import Track4.Fn.T3Nvw.Entry

/-!
# `t3_nvw`: the chunks (`mulq` by the magic of `10 ^ 8`), directives 10..36

`n_div`: from `r10 = u` (`1 ≤ u < 2 ^ 64`), the lead chunk in `rdi`, the number `c` of chunks
after it in `r8`, the middle chunk in `rsi` (`c = 2`) and the low chunk in `r10` (`c ≥ 1`), at
`.Lnw_lead` (37).
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.IO
open Track4.Fn (ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64 ofInt_disp_zero)
open Track3.NvWrite (Hid Fx Fr ja_cond bv_ofNat_toNat bv_mul bv_add bv_ushr bv_shl bv_and at_eq)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- The chunks of `u`: the lead, and `c` chunks of 8 digits after it. -/
def Ch (u c lead r2 r1 : Nat) : Prop :=
  lead < 100000000 ∧
  ((c = 0 ∧ lead = u) ∨ (c = 1 ∧ 1 ≤ lead ∧ lead = u / 100000000 ∧ r1 = u % 100000000) ∨
    (c = 2 ∧ 1 ≤ lead ∧ lead = u / 100000000 / 100000000 ∧ r2 = u / 100000000 % 100000000 ∧
      r1 = u % 100000000))

theorem mul_hi (u M : Nat) (hu : u < 2 ^ 64) (hM : M < 2 ^ 64) :
    BitVec.ofInt 64 (((BitVec.ofNat 64 u).unsigned * (BitVec.ofNat 64 M).unsigned) >>> 64) =
      BitVec.ofNat 64 (u * M / 2 ^ 64) := by
  simp only [BitVec.unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hM]
  rw [Int.shiftRight_eq_div_pow, show ((u : Int) * (M : Int)) = ((u * M : Nat) : Int) by simp]
  rw [← Int.natCast_ediv, BitVec.ofInt_natCast]

theorem mul_hiK (u : Nat) {kM : Int64} (hu : u < 2 ^ 64)
    (hkM : kM.toBitVec = BitVec.ofNat 64 12379400392853802749) :
    BitVec.ofInt 64 (((BitVec.ofNat 64 u).unsigned * kM.toBitVec.unsigned) >>> 64) =
      BitVec.ofNat 64 (u * 12379400392853802749 / 18446744073709551616) := by
  rw [hkM]; exact mul_hi u _ hu (by decide)

theorem q_shr (u : Nat) (hu : u < 2 ^ 64) :
    (BitVec.ofNat 64 (u * 12379400392853802749 / 18446744073709551616)).ushiftRight 26 = BitVec.ofNat 64 (u / 100000000) := by
  rw [bv_ushr _ _ (by omega), Nat.div_div_eq_div_mul, show 18446744073709551616 * 2 ^ 26 = 2 ^ 90 by decide,
    div1e8 u hu]

theorem bv_sub (a b : Nat) (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  omega

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64} [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

/-- What the chunk code keeps: everything but `rax rcx rdx rsi rdi r8 r10 r11` and the flags. -/
structure Fd (d d' : MachineData) : Prop where
  fk : Fk d d'
  dmem : d'.dmem = d.dmem
  r9 : d'.regs.r9 = d.regs.r9

theorem Fd.trans {a b c : MachineData} (h1 : Fd a b) (h2 : Fd b c) : Fd a c :=
  ⟨h1.fk.trans h2.fk, h2.dmem.trans h1.dmem, h2.r9.trans h1.r9⟩

theorem Fd.rfl' {a b : MachineData} (h1 : b.regs.rsp = a.regs.rsp) (h2 : b.df = a.df) (h3 : b.rom = a.rom)
    (h4 : SavedRegs a b) (h5 : b.dmem = a.dmem) (h6 : b.regs.r9 = a.regs.r9) : Fd a b :=
  ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩

/-- `kq` is `10 ^ 8`. -/
theorem kq_mul (q : Nat) {kq : Int64} (hkq : kq = 100000000) :
    BitVec.ofNat 64 q * kq.toBitVec = BitVec.ofNat 64 (q * 100000000) := by
  subst hkq; exact bv_mul q 100000000

set_option maxHeartbeats 400000 in
/-- The first division, 10..16: `rdx = u / 10 ^ 8`, `r10 = u % 10 ^ 8`. -/
theorem d_div1 (d : MachineData) (u : Nat) (hu : u < 2 ^ 64) (hkq : kq = 100000000)
    (hkM : kM.toBitVec = BitVec.ofNat 64 12379400392853802749)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 u) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fd d d' → d'.regs.rdx.toBitVec = BitVec.ofNat 64 (u / 100000000) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 (u % 100000000) →
      d'.regs.r11.toBitVec = kM.toBitVec →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 17⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 10⟩ := by
  sym =>
  kstep 3
  tactic =>
  nws [hr10, show (Width.W64 == Width.W8) = false from rfl, mul_hiK u hu hkM]
  sym => kstep 1; tactic =>
  nws [q_shr u hu]

  sym => kstep 1; tactic =>
  nws [kq_mul _ hkq]
  sym => kstep 1; tactic =>
  nws [hr10, bv_sub u (u / 100000000 * 100000000) hu (Nat.div_mul_le_self _ _)]
  exact K.out _ (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl
    (show BitVec.ofNat 64 (u - u / 100000000 * 100000000) = _ by congr 1; omega) rfl

set_option maxHeartbeats 4000000 in
/-- The second division, 19..24: `rdx = q / 10 ^ 8`, `rsi = q % 10 ^ 8`. -/
theorem d_div2 (d : MachineData) (q : Nat) (hq : q < 2 ^ 64) (hkq : kq = 100000000)
    (hkM : kM.toBitVec = BitVec.ofNat 64 12379400392853802749)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 q) (hr11 : d.regs.r11.toBitVec = kM.toBitVec)
    (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fd d d' → d'.regs.rdx.toBitVec = BitVec.ofNat 64 (q / 100000000) →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (q % 100000000) →
      d'.regs.r11.toBitVec = kM.toBitVec → d'.regs.r10 = d.regs.r10 →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 25⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 19⟩ := by
  sym =>
  kstep 3
  tactic =>
  nws [hrdx, hr11, show (Width.W64 == Width.W8) = false from rfl, mul_hiK q hq hkM]
  sym => kstep 1; tactic =>
  nws [q_shr q hq]
  sym => kstep 1; tactic =>
  nws [kq_mul _ hkq]
  sym => kstep 1; tactic =>
  nws [hrdx, bv_sub q (q / 100000000 * 100000000) hq (Nat.div_mul_le_self _ _)]
  exact K.out _ (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl
    (show BitVec.ofNat 64 (q - q / 100000000 * 100000000) = _ by congr 1; omega) hr11 rfl

theorem zf_ofNat (q : Nat) (hq : q < 2 ^ 64) :
    (BitVec.ofNat 64 q == BitVec.zero 64) = decide (q = 0) := by
  by_cases h : q = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 q ≠ BitVec.zero 64 := by
      intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at this; exact h this
    rw [show decide (q = 0) = false by simp [h]]; exact beq_false_of_ne this

set_option maxHeartbeats 4000000 in
/-- The chunks, 10..36: the lead chunk in `rdi`, the count `c` in `r8`, to `.Lnw_lead` (37). -/
theorem n_div (d : MachineData) (u : Nat) (hu : u < 2 ^ 64) (hkq : kq = 100000000)
    (hkM : kM.toBitVec = BitVec.ofNat 64 12379400392853802749)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 u) (Q : MachineState → Prop)
    (K : Hid <| ∀ d' c lead r2 r1, Fd d d' → Ch u c lead r2 r1 →
      d'.regs.rdi.toBitVec = BitVec.ofNat 64 lead → d'.regs.r8.toBitVec = BitVec.ofNat 64 c →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 r2 → d'.regs.r10.toBitVec = BitVec.ofNat 64 r1 →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 37⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 10⟩ := by
  refine d_div1 d u hu hkq hkM hr10 Q ⟨fun d1 hf1 h1dx h1r10 h1r11 => ?_⟩
  sym =>
  kstep 1
  tactic =>
  nws [h1dx, BitVec.and_self, zf_ofNat (u / 100000000) (by omega)]
  by_cases h0 : u / 100000000 = 0
  · have hd : decide (u / 100000000 = 0) = true := by simp [h0]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    sym => kstep 2; tactic =>
    nws [h1r10, BitVec.xor_self]
    refine K.out _ 0 u d1.regs.rsi.toBitVec.toNat d1.regs.r10.toBitVec.toNat (hf1.trans (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl))
      ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩ ?_ ?_ ?_ ?_
    · show BitVec.ofNat 64 (u % 100000000) = _; congr 1; omega
    · first | rfl | decide
    · show d1.regs.rsi.toBitVec = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show d1.regs.r10.toBitVec = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hd : decide (u / 100000000 = 0) = false := by simp [h0]
    rw [hd]
    sym => kstep 1; tactic =>
    simp only [↓reduceIte]
    refine d_div2 (kh := kh) (kt := kt) (kc := kc) (km := km) (kd := kd) (kw := kw) (kA := kA) (kp := kp) (kr := kr) _ (u / 100000000) (by omega) hkq hkM ?_ ?_ Q ⟨fun d2 hf2 h2dx h2si h2r11 h2r10 => ?_⟩
    · exact h1dx
    · exact h1r11
    have hf1 : Fd d d2 := by
      refine Fd.trans hf1 (Fd.trans ?_ hf2); exact Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    sym =>
    kstep 1
    tactic =>
    nws [h2dx, BitVec.and_self, zf_ofNat (u / 100000000 / 100000000) (by omega)]
    by_cases h00 : u / 100000000 / 100000000 = 0
    · have hd : decide (u / 100000000 / 100000000 = 0) = true := by simp [h00]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      sym => kstep 3; tactic =>
      nws [h2si]
      refine K.out _ 1 (u / 100000000) d2.regs.rsi.toBitVec.toNat (u % 100000000)
        (hf1.trans (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl))
        ⟨by omega, Or.inr (Or.inl ⟨rfl, by omega, rfl, rfl⟩)⟩ ?_ ?_ ?_ ?_
      · show BitVec.ofNat 64 (u / 100000000 % 100000000) = _; congr 1; omega
      · first | rfl | decide
      · show d2.regs.rsi.toBitVec = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show d2.regs.r10.toBitVec = _; rw [h2r10, h1r10]
    · have hd : decide (u / 100000000 / 100000000 = 0) = false := by simp [h00]
      rw [hd]
      sym => kstep 1; tactic =>
      simp only [↓reduceIte]
      sym => kstep 3; tactic =>
      nws [h2dx]
      refine K.out _ 2 (u / 100000000 / 100000000) (u / 100000000 % 100000000) (u % 100000000)
        (hf1.trans (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl))
        ⟨by omega, Or.inr (Or.inr ⟨rfl, by omega, rfl, rfl, rfl⟩)⟩ ?_ ?_ ?_ ?_
      · rfl
      · first | rfl | decide
      · exact h2si
      · show d2.regs.r10.toBitVec = _; rw [h2r10, h1r10]

end
end Track3.Nvw
