import Track4.Fn.T3Refine.B4Place

/-!
# DQ-B4 (`t3_rb4`): unpacking `r11` and packing the bucket into lanes

`b4_unpack` (77 .. 82: `r10 = bmin`, `r11 = bmax`, `rsi = 0`, `rax = bmax`), `b4_pk_step` /
`b4_pk_loop` (83 .. 89: `rsi = (rsi << 16) | bucket[rax]` for `rax = bmax` down to `bmin`, so
`rsi = lanes bucket bmin (bmax + 1 - bmin)`), `b4_pre` (90, 91: `rdx = cell1`, `r8 = workperm`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- `dec` of a small natural, as a signed value (`-1` at `0`). -/
theorem b4_dec_toInt (x : Nat) (h : x < 2 ^ 63) : (BitVec.ofNat 64 x - 1#64).toInt = (x : Int) - 1 := by
  by_cases h0 : x = 0
  · subst h0; decide
  · rw [show (1#64) = (1 : BitVec 64) from rfl, nc_pred x (by omega) h, toInt_ofNat64 (by omega)]; omega

/-- One more lane below: `(L << 16) | x`. -/
theorem b4_lane_or (L x : Nat) (hL : L < 2 ^ 48) (hx : x < 65536) :
    BitVec.ofNat 64 (2 ^ 16 * L) ||| BitVec.ofNat 64 x = BitVec.ofNat 64 (x + 65536 * L) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 16 * L < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x + 65536 * L < 2 ^ 64 by omega),
    ← Nat.two_pow_add_eq_or_of_lt (show x < 2 ^ 16 by omega)]
  omega

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- 77 .. 82: `r10 = r11 >> 32 = bmin`, `r11d = bmax` (zero-extended), `rsi = 0`, `rax = bmax`. -/
theorem b4_unpack (d : MachineData) (bmin bmax : Nat) (h1 : bmin < 2 ^ 31) (h2 : bmax < 2 ^ 31)
    (h11 : d.regs.r11.toBitVec = rR bmin bmax) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 83 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
      RegK [.rax, .rsi, .r10, .r11] d st.data ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 bmin ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 bmax ∧
      st.data.regs.rsi.toBitVec = 0#64 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 bmax)
      ⟨d, b4A 77⟩ := by
  have hsh : (rR bmin bmax).ushiftRight 32 = BitVec.ofNat 64 bmin := by
    rw [b4_ushr _ _ (by omega)]; congr 1; omega
  have hlo : BitVec.setWidth 64 ((rR bmin bmax).setWidth 32) = BitVec.ofNat 64 bmax := by
    rw [rR_lo bmin bmax h1 h2]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hRn : d.regs.r11.toNat = 2 ^ 32 * bmin + bmax := by
    rw [show d.regs.r11.toNat = d.regs.r11.toBitVec.toNat from rfl, h11, BitVec.toNat_ofNat]; omega
  generalize rR bmin bmax = R at hsh hlo h11
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 32 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af of
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h11, hsh]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl,
    (by intro r hr; cases r <;> (try simp at hr) <;> rfl), rfl, ?_, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h11, hlo, BitVec.xor_self]
  all_goals first
    | rfl
    | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hRn]; omega)

set_option maxHeartbeats 4000000 in
/-- **One packing step** (83 .. 89) at `rax = v`: `rsi = (rsi << 16) | bucket[v]`, `rax = v - 1`,
back to 83 while `v - 1 ≥ bmin` (signed). -/
theorem b4_pk_step (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (bmin v x L : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hN : P.n ≤ 65535) (hv : v < P.n + 2) (hbv : bmin ≤ v)
    (hb : s.bucket v = (x : Int)) (hx : x < 65536) (hL : L < 2 ^ 48)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 v) (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 L)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (hdi : d.regs.rdi.toBitVec = P.pB)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.dmem = d.dmem →
      RegK [.rax, .rcx, .rsi] d d' → d'.regs.rsi.toBitVec = BitVec.ofNat 64 (x + 65536 * L) →
      (bmin < v → d'.regs.rax.toBitVec = BitVec.ofNat 64 (v - 1) →
        Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 83⟩) ∧
      (v = bmin → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 90⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 83⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hsh : BitVec.ofNat 64 L <<< 16 = BitVec.ofNat 64 (2 ^ 16 * L) := b4_shl L 16 (by omega)
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 16 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af of
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hsi, hsh]
  obtain ⟨Fb, hFb⟩ := bucket_load hm hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFb ?_
    tsimp
    rw [hdi, hax, idx_addrK 4 v (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl, hb, zx32_nat (show x < 2147483648 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i w1 f1
  have hw1 : w1 = BitVec.ofNat 64 (x + 65536 * L) := by
    simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    exact b4_lane_or L x hL hx
  clear_value w1
  subst hw1
  sym =>
  kstep 1
  tactic =>
  rename_i w2 f2
  have hw2 : w2.toInt = (v : Int) - 1 := by
    simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hax]
    exact b4_dec_toInt v (by omega)
  have hw2' : 1 ≤ v → w2 = BitVec.ofNat 64 (v - 1) := fun h => by
    simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hax]
    exact nc_pred v (by omega) (by omega)
  clear_value w2 f2
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hge : (st.sf == st.of) = decide ((bmin : Int) ≤ (v : Int) - 1) := by
    have := cond_ge64 w2 (BitVec.ofNat 64 bmin)
    rw [hw2, toInt_ofNat64 (show bmin < 2 ^ 63 by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h10, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    rw [hw2, toInt_ofNat64 (show bmin < 2 ^ 63 by omega)]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (bmin : Int) ≤ (v : Int) - 1
  · simp only [hge, decide_eq_true hc, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ ?_ ?_).1 (by omega) ?_
    · rfl
    · rfl
    · rfl
    · regk
    · rfl
    · exact hw2' (by omega)
  · simp only [hge, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ ?_ ?_).2 (by omega)
    · rfl
    · rfl
    · rfl
    · regk
    · rfl

set_option maxHeartbeats 4000000 in
/-- **The packing loop** (83 .. 89) from `rax = bmin + j` to 90:
`rsi = lanes bucket bmin (bmax + 1 - bmin)`. -/
theorem b4_pk_loop (P : TP) (s : St) (fr : SF → Int) (bmin bmax : Nat)
    (hN : P.n ≤ 65535) (hbb : bmin ≤ bmax) (hb3 : bmax ≤ bmin + 3) (hbn : bmax ≤ P.n + 1)
    (hOK : LaneOK s.bucket bmin (bmax + 1 - bmin)) :
    ∀ (j : Nat) (d : MachineData), j ≤ bmax - bmin → (d.dmem =⋆ Body P s fr) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (bmin + j) →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes s.bucket (bmin + j + 1) (bmax - bmin - j)) →
      d.regs.r10.toBitVec = BitVec.ofNat 64 bmin → d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 90 ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
        RegK [.rax, .rcx, .rsi] d st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes s.bucket bmin (bmax + 1 - bmin)))
      ⟨d, b4A 83⟩ := by
  intro j
  induction j with
  | zero =>
    intro d hj hm hax hsi h10 hdi
    have h0 := hOK 0 (by omega)
    have hOK1 : LaneOK s.bucket (bmin + 0 + 1) (bmax - bmin - 0) := fun k hk => by
      have := hOK (k + 1) (by omega); rwa [show bmin + (k + 1) = bmin + 0 + 1 + k by omega] at this
    have hL := lanes_lt _ _ _ hOK1
    have h48 : (65536 : Nat) ^ 3 = 2 ^ 48 := by decide
    have hp : (65536 : Nat) ^ (bmax - bmin - 0) ≤ 65536 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    refine b4_pk_step P s fr d bmin (bmin + 0) (s.bucket (bmin + 0)).toNat _ _ hm hN (by omega) (by omega)
      (by omega) (by omega) (by omega) hax hsi h10 hdi ?_
    intro d' hro hdf hdm hreg hsi'
    refine ⟨fun h => absurd h (by omega), fun _ => .done _ ⟨rfl, hdm, hro, hdf, hreg, ?_⟩⟩
    rw [hsi', show bmax + 1 - bmin = (bmax - bmin - 0) + 1 by omega]
    rfl
  | succ j ih =>
    intro d hj hm hax hsi h10 hdi
    have h0 := hOK (j + 1) (by omega)
    have hOK1 : LaneOK s.bucket (bmin + (j + 1) + 1) (bmax - bmin - (j + 1)) := fun k hk => by
      have := hOK (j + 1 + k + 1) (by omega)
      rwa [show bmin + (j + 1 + k + 1) = bmin + (j + 1) + 1 + k by omega] at this
    have hL := lanes_lt _ _ _ hOK1
    have h48 : (65536 : Nat) ^ 3 = 2 ^ 48 := by decide
    have hp : (65536 : Nat) ^ (bmax - bmin - (j + 1)) ≤ 65536 ^ 3 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    refine b4_pk_step P s fr d bmin (bmin + (j + 1)) (s.bucket (bmin + (j + 1))).toNat _ _ hm hN (by omega)
      (by omega) (by omega) (by omega) (by omega) hax hsi h10 hdi ?_
    intro d' hro hdf hdm hreg hsi'
    refine ⟨fun _ hax' => ?_, fun h => absurd h (by omega)⟩
    refine eventually_weaken _ _ _ _ ?_ (ih d' (by omega) (hdm ▸ hm)
      (by rw [hax', show bmin + (j + 1) - 1 = bmin + j by omega]) ?_ (hreg.v .r10 (by simp) h10) (hreg.v .rdi (by simp) hdi))
    · rintro st ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2.trans hdm, h3.trans hro, h4.trans hdf, hreg.trans h5, h6⟩
    · rw [hsi', show bmax - bmin - j = (bmax - bmin - (j + 1)) + 1 by omega,
        show bmin + j + 1 = bmin + (j + 1) by omega]
      rfl

set_option maxHeartbeats 4000000 in
/-- 90, 91: `rdx = cell1`, `r8 = workperm`. -/
theorem b4_pre (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 : Nat)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hcl : fr .cell1 = (cell1 : Int)) (hwp : fr .wp = P.pW.toInt) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 92 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rdx, .r8] d st.data ∧
      st.data.regs.rdx.toBitVec = BitVec.ofNat 64 cell1 ∧ st.data.regs.r8.toBitVec = P.pW)
      ⟨d, b4A 90⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .cell1) ?_
    tsimp; exact slot_eq hrsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hcl]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .wp) ?_
    tsimp; exact slot_eq hrsp .wp rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hwp]
  refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, BitVec.ofInt_natCast _ _, BitVec.ofInt_toInt⟩

set_option maxHeartbeats 4000000 in
/-- 107, 108: `rdi = bucket`, `rax = r10`. -/
theorem b4_mid (P : TP) (S : St) (fr : SF → Int) (d : MachineData)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hfb : fr .bucket = P.pB.toInt) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 109 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax, .rdi] d st.data ∧
      st.data.regs.rdi.toBitVec = P.pB ∧ st.data.regs.rax = d.regs.r10)
      ⟨d, b4A 107⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .bucket) ?_
    tsimp; exact slot_eq hrsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hfb, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, rfl, ?_⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  done

set_option maxHeartbeats 4000000 in
/-- 117, 118: `rsi = r8 = workperm`, `jmp .Ln_placed`. -/
theorem b4_end (d : MachineData) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 119 + -7030 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rsi] d st.data ∧
      st.data.regs.rsi = d.regs.r8)
      ⟨d, b4A 117⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, by regk, ?_⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  done

end Track3.Refine.Nc
