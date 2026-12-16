import Track4.Fn.T3Nvw.Div

/-!
# `t3_nvw`: the 8-digit SWAR conversion (directives 38..57, 74..93, 99..118)

From a chunk `x < 10 ^ 8` in a register, the word `SW x` whose byte `i` is the digit
`x / 10 ^ (7 - i) % 10`.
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

/-- The SWAR constants. -/
structure KE (Kh Kt Kc Km Kd Kw P R : Nat) : Prop where
  h : Kh = 109951163
  t : Kt = 10000
  c : Kc = 10486
  m : Km = 18446744073702998017
  d : Kd = 103
  w : Kw = 18446744073709549057
  p : P = 545460846719
  r : R = 4222189076152335

/-- The SWAR immediates, as the (opaque) naturals `Kh .. R`: literal multipliers in the
symbolic state make the kernel unfold `Nat.mul` (deep recursion). -/
structure KS (kh kt kc km kd kw kp kr : Int64) (Kh Kt Kc Km Kd Kw P R : Nat) : Prop where
  kh : kh.toBitVec = BitVec.ofNat 64 Kh
  kt : kt.toBitVec = BitVec.ofNat 64 Kt
  kc : kc.toBitVec = BitVec.ofNat 64 Kc
  km : km.toBitVec = BitVec.ofNat 64 Km
  kd : kd.toBitVec = BitVec.ofNat 64 Kd
  kw : kw.toBitVec = BitVec.ofNat 64 Kw
  kp : kp.toBitVec = BitVec.ofNat 64 P
  kr : kr.toBitVec = BitVec.ofNat 64 R
  e : KE Kh Kt Kc Km Kd Kw P R

theorem KS.std : KS 109951163 10000 10486 (-6553599) 103 (-2559) 545460846719 4222189076152335
    109951163 10000 10486 18446744073702998017 103 18446744073709549057 545460846719 4222189076152335 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem bv_or (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

theorem bv_mod (n : Nat) : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The values of the SWAR steps on `x < 10 ^ 8`, with `lo = x % 10 ^ 4`, `hi = x / 10 ^ 4`. -/
theorem sw_steps (x : Nat) (hx : x < 100000000) {Kh Kt Kc Km Kd Kw P R : Nat}
    (hK : KE Kh Kt Kc Km Kd Kw P R) :
    (BitVec.ofNat 64 (x * Kh)).ushiftRight 40 = BitVec.ofNat 64 (x / 10000) ∧
    BitVec.ofNat 64 x - BitVec.ofNat 64 (x / 10000 * Kt) = BitVec.ofNat 64 (x % 10000) ∧
    BitVec.ofNat 64 (2 ^ 32 * (x % 10000)) ||| BitVec.ofNat 64 (x / 10000) =
      BitVec.ofNat 64 (2 ^ 32 * (x % 10000) + x / 10000) ∧
    (BitVec.ofNat 64 ((2 ^ 32 * (x % 10000) + x / 10000) * Kc)).ushiftRight 20 &&&
        BitVec.ofNat 64 P =
      BitVec.ofNat 64 (2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100) ∧
    BitVec.ofNat 64 (2 ^ 16 * (2 ^ 32 * (x % 10000) + x / 10000)) +
        BitVec.ofNat 64 ((2 ^ 32 * (x % 10000 / 100) + x / 10000 / 100) * Km) =
      BitVec.ofNat 64 (2 ^ 48 * (x % 10000 % 100) + 2 ^ 32 * (x % 10000 / 100) + 2 ^ 16 * (x / 10000 % 100) +
        x / 10000 / 100) ∧
    (BitVec.ofNat 64 ((2 ^ 48 * (x % 10000 % 100) + 2 ^ 32 * (x % 10000 / 100) + 2 ^ 16 * (x / 10000 % 100) +
        x / 10000 / 100) * Kd)).ushiftRight 10 &&& BitVec.ofNat 64 R =
      BitVec.ofNat 64 (2 ^ 48 * (x % 10000 % 100 / 10) + 2 ^ 32 * (x % 10000 / 100 / 10) +
        2 ^ 16 * (x / 10000 % 100 / 10) + x / 10000 / 100 / 10) ∧
    BitVec.ofNat 64 (2 ^ 8 * (2 ^ 48 * (x % 10000 % 100) + 2 ^ 32 * (x % 10000 / 100) +
        2 ^ 16 * (x / 10000 % 100) + x / 10000 / 100)) +
      BitVec.ofNat 64 ((2 ^ 48 * (x % 10000 % 100 / 10) + 2 ^ 32 * (x % 10000 / 100 / 10) +
        2 ^ 16 * (x / 10000 % 100 / 10) + x / 10000 / 100 / 10) * Kw) =
      BitVec.ofNat 64 (SW x) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ushr _ _ (by omega), s_hi x hx]
  · rw [bv_sub _ _ (by omega) (Nat.div_mul_le_self _ _)]; congr 1; omega
  · rw [bv_or _ _ (by omega) (by omega), or_lane 32 _ _ (by omega), Nat.mul_comm]
  · rw [bv_ushr _ _ (by omega), bv_and _ _ (by omega) (by decide), s_h _ _ (by omega) (by omega)]
  · rw [bv_add, ← bv_mod, s_m _ _ (by omega) (by omega)]
  · rw [bv_ushr _ _ (by omega), bv_and _ _ (by omega) (by decide),
      s_t _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  · rw [bv_add, ← bv_mod, s_y x hx]

theorem add_k (a b k : Nat) (kv : Int64) (hk : kv.toBitVec = BitVec.ofNat 64 k) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 a * kv.toBitVec).toNat + (BitVec.ofNat 64 b).toNat) =
      BitVec.ofNat 64 b + BitVec.ofNat 64 (a * k) := by
  rw [hk, bv_mul, bv_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.add_comm b, Nat.add_mod (a * k) b]

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64} [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

set_option maxHeartbeats 4000000 in
theorem s_lead (d : MachineData) (x : Nat) (hx : x < 100000000) {Kh Kt Kc Km Kd Kw P R : Nat} (hk : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw P R)
    (hrdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 x) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fd d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 → d'.regs.rsi = d.regs.rsi →
      d'.regs.rdi.toBitVec = BitVec.ofNat 64 (SW x) →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 58⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 38⟩ := by
  have hx64 : x < 2 ^ 64 := by omega
  sym =>
  kstep 1
  tactic =>
  nws [hrdi, hk.kh, bv_mul]
  sym => kstep 1; tactic =>
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := sw_steps x hx hk.e
  nws [h0]
  have h1' := h1; have h2' := h2; have h3' := h3; have h4' := h4; have h5' := h5; have h6' := h6
  simp only [Nat.reducePow] at h1' h2' h3' h4' h5' h6'
  sym => kstep 1; tactic =>
  nws [hk.kt, bv_mul]
  sym => kstep 1; tactic =>
  nws [hrdi, h1, h1']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [h2, h2']
  sym => kstep 1; tactic =>
  nws [hk.kc, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kp, h3, h3']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ km hk.km, h4, h4']
  sym => kstep 1; tactic =>
  nws [hk.kd, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kr, h5, h5']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ kw hk.kw, h6, h6']
  exact K.out _ (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl rfl rfl rfl rfl


set_option maxHeartbeats 4000000 in
theorem s_mid (d : MachineData) (x : Nat) (hx : x < 100000000) {Kh Kt Kc Km Kd Kw P R : Nat} (hk : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw P R)
    (hrdi : d.regs.rsi.toBitVec = BitVec.ofNat 64 x) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fd d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 → d'.regs.rdi = d.regs.rdi →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (SW x) →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 94⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 74⟩ := by
  have hx64 : x < 2 ^ 64 := by omega
  sym =>
  kstep 1
  tactic =>
  nws [hrdi, hk.kh, bv_mul]
  sym => kstep 1; tactic =>
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := sw_steps x hx hk.e
  nws [h0]
  have h1' := h1; have h2' := h2; have h3' := h3; have h4' := h4; have h5' := h5; have h6' := h6
  simp only [Nat.reducePow] at h1' h2' h3' h4' h5' h6'
  sym => kstep 1; tactic =>
  nws [hk.kt, bv_mul]
  sym => kstep 1; tactic =>
  nws [hrdi, h1, h1']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [h2, h2']
  sym => kstep 1; tactic =>
  nws [hk.kc, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kp, h3, h3']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ km hk.km, h4, h4']
  sym => kstep 1; tactic =>
  nws [hk.kd, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kr, h5, h5']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ kw hk.kw, h6, h6']
  exact K.out _ (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem s_low (d : MachineData) (x : Nat) (hx : x < 100000000) {Kh Kt Kc Km Kd Kw P R : Nat} (hk : KS kh kt kc km kd kw kp kr Kh Kt Kc Km Kd Kw P R)
    (hrdi : d.regs.rsi.toBitVec = BitVec.ofNat 64 x) (Q : MachineState → Prop)
    (K : Hid <| ∀ d', Fd d d' → d'.regs.r8 = d.regs.r8 → d'.regs.r10 = d.regs.r10 →
      d'.regs.r11 = d.regs.r11 → d'.regs.rdi = d.regs.rdi →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (SW x) →
      Eventually (step1 (NP).toExecutable) Q ⟨d', nA 119⟩) :
    Eventually (step1 (NP).toExecutable) Q ⟨d, nA 99⟩ := by
  have hx64 : x < 2 ^ 64 := by omega
  sym =>
  kstep 1
  tactic =>
  nws [hrdi, hk.kh, bv_mul]
  sym => kstep 1; tactic =>
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := sw_steps x hx hk.e
  nws [h0]
  have h1' := h1; have h2' := h2; have h3' := h3; have h4' := h4; have h5' := h5; have h6' := h6
  simp only [Nat.reducePow] at h1' h2' h3' h4' h5' h6'
  sym => kstep 1; tactic =>
  nws [hk.kt, bv_mul]
  sym => kstep 1; tactic =>
  nws [hrdi, h1, h1']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws [h2, h2']
  sym => kstep 1; tactic =>
  nws [hk.kc, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kp, h3, h3']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ km hk.km, h4, h4']
  sym => kstep 1; tactic =>
  nws [hk.kd, bv_mul]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [hk.kr, h5, h5']
  sym => kstep 1; tactic =>
  nws [bv_shl]
  sym => kstep 1; tactic =>
  nws []
  sym => kstep 1; tactic =>
  nws [add_k _ _ _ kw hk.kw, h6, h6']
  exact K.out _ (Fd.rfl' rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) rfl rfl rfl rfl rfl

end
end Track3.Nvw
