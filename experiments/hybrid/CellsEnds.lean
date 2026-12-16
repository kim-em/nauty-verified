import CellsLoopA

/-!
# The member-loop mode and the ends fast path

At entry (`.Lscan`, instructions 242-294) the routine picks the member-loop mode once and
keeps it in `xmm15` (`modeOf`): 3 if the window is one word, else 2 if the window holds two
vertices only (`Pair`, the loop of `CellsPair`), else 1 if its interior words are zero
(`Ends`), else 0 (the general member loop). It also sets `r11` and `r13` for the mode
(`Ctx.r11v`, `Ctx.r13v`). In mode 1 each count is the sum over the two end words of the
window (`.Lfast`, instructions 304-323). That is the model's `rowCount` by
`rowCount_ends`. `.Lpick` (295-303) selects the member loop per cell.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-! ## The model side -/

/-- The window has at least two words and its interior words are zero. -/
def Ends (P : Par) : Prop := 2 ≤ P.wn ∧ ∀ k < P.wn, 0 < k → k + 1 < P.wn → P.ws (P.wlo + k) = 0

instance (P : Par) : Decidable (Ends P) := by unfold Ends; infer_instance

theorem rowPart_ends (P : Par) (v : Nat) (h : Ends P) :
    ∀ k, 1 ≤ k → k < P.wn →
      rowPart P v k = (P.ws P.wlo &&& P.g (v * P.m + P.wlo)).cpop.toNat := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
    intro _ hk
    rw [rowPart_succ]
    by_cases k0 : k = 0
    · subst k0; simp [rowPart_zero]
    · rw [ih (by omega) (by omega), h.2 k (by omega) (by omega) (by omega)]
      simp

/-- With the interior words of the window zero, a row's count is the sum over the
    two end words. -/
theorem rowCount_ends (P : Par) (v : Nat) (h : Ends P) :
    rowCount P v = (P.ws P.wlo &&& P.g (v * P.m + P.wlo)).cpop.toNat +
      (P.ws (P.wlo + (P.wn - 1)) &&& P.g (v * P.m + P.wlo + (P.wn - 1))).cpop.toNat := by
  have h2 := h.1
  show rowPart P v P.wn = _
  rw [show P.wn = (P.wn - 1) + 1 by omega, rowPart_succ, rowPart_ends P v h _ (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]

/-- The population count as a sum of the low `n` bits. -/
theorem cpopRec_eq (x : BitVec 64) : ∀ n, x.cpopNatRec n 0 = ((List.range n).map fun i => (x.getLsbD i).toNat).sum := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem cpopRec_one (x : BitVec 64) : ∀ n p, p < n → x.getLsbD p = true → 1 ≤ x.cpopNatRec n 0 := by
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp h1
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq]
    by_cases hpn : p = n
    · subst hpn; rw [h1]; simp
    · have := ih p (by omega) h1; omega


theorem cpopRec_two (x : BitVec 64) : ∀ n p q, p < n → q < n → p ≠ q → x.getLsbD p = true →
    x.getLsbD q = true → 2 ≤ x.cpopNatRec n 0 := by
  intro n
  induction n with
  | zero => intro p q hp; omega
  | succ n ih =>
    intro p q hp hq hpq h1 h2
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq]
    by_cases hpn : p = n
    · subst hpn
      rw [h1]
      have : 1 ≤ x.cpopNatRec p 0 := by
        have := cpopRec_one x p q (by omega) h2
        exact this
      simp; omega
    · by_cases hqn : q = n
      · subst hqn
        rw [h2]
        have := cpopRec_one x q p (by omega) h1
        simp; omega
      · have := ih p q (by omega) (by omega) hpq h1 h2
        omega

theorem cpopRec_single (z : BitVec 64) (p : Nat) (h : ∀ i, i ≠ p → z.getLsbD i = false) :
    ∀ n, z.cpopNatRec n 0 = if p < n then (z.getLsbD p).toNat else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih]
    by_cases hpn : p = n
    · subst hpn; simp
    · rw [h n (Ne.symm hpn)]
      by_cases hp : p < n
      · simp [hp, show p < n + 1 by omega]
      · simp [hp, show ¬ p < n + 1 by omega]

/-- A word of one bit: every other bit is clear. -/
theorem one_bit (x : BitVec 64) (hx : x.cpop.toNat = 1) (p : Nat) (hp : x.getLsbD p = true) :
    ∀ i, i ≠ p → x.getLsbD i = false := by
  intro i hi
  have hp64 : p < 64 := by
    by_cases hc : p < 64
    · exact hc
    · rw [BitVec.getLsbD_of_ge x p (by omega)] at hp; cases hp
  cases hi' : x.getLsbD i
  · rfl
  exfalso
  have hi64 : i < 64 := by
    by_cases hc2 : i < 64
    · exact hc2
    · rw [BitVec.getLsbD_of_ge x i (by omega)] at hi'; cases hi'
  have := cpopRec_two x 64 p i hp64 hi64 (Ne.symm hi) hp hi'
  rw [BitVec.toNat_cpop] at hx
  omega

/-- `x &&& y` for a one-bit `x` (bit `p`) has one bit at most: its population count is bit `p` of `y`. -/
theorem cpop_and_one (x y : BitVec 64) (hx : x.cpop.toNat = 1) (p : Nat) (hp64 : p < 64)
    (hp : x.getLsbD p = true) : (x &&& y).cpop.toNat = (y.getLsbD p).toNat := by
  have hz : ∀ i, i ≠ p → (x &&& y).getLsbD i = false := by
    intro i hi; rw [BitVec.getLsbD_and, one_bit x hx p hp i hi]; rfl
  rw [BitVec.toNat_cpop, cpopRec_single _ p hz 64, if_pos hp64, BitVec.getLsbD_and, hp, Bool.true_and]

theorem bit_lsb : ∀ c : Fin 64, bit c.val = 1#64 <<< (63 - c.val) := by decide

/-- `ISELEMENT`'s mask test is bit `63 - c % 64` of the word. -/
theorem and_bit_lsb (y : BitVec 64) (c : Nat) : (y &&& bit c != 0) = y.getLsbD (63 - c % 64) := by
  have hc : c % 64 < 64 := Nat.mod_lt _ (by decide)
  have hb : bit c = bit (c % 64) := by simp [bit]
  rw [hb, bit_lsb ⟨c % 64, hc⟩]
  generalize 63 - c % 64 = k
  by_cases hk : k < 64
  · cases hy : y.getLsbD k
    · have : y &&& 1#64 <<< k = 0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
        by_cases hik : i = k
        · subst hik; simp [hy]
        · simp [BitVec.getLsbD_one]; intro _ _; omega
      rw [this]; rfl
    · have : y &&& 1#64 <<< k ≠ 0 := by
        intro e
        have := congrArg (fun z => z.getLsbD k) e
        rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hy] at this
        simp [hk] at this
      simpa using this
  · have : (1#64 <<< k) = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]; intro _ _; omega
    rw [this, BitVec.getLsbD_of_ge y k (by omega)]; simp

/-- `ISELEMENT(a, c)` is the sign bit of `a[SETWD(c)] << SETBT(c)` (as `IaBits.isElt_msb`). -/
theorem isElt_msb' (a : Nat → BitVec 64) (c : Nat) : isElt a c = (a (c / 64) <<< (c % 64)).msb := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold isElt
  rw [and_bit_lsb, BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_shiftLeft, Nat.zero_add,
    BitVec.getMsbD_eq_getLsbD]
  simp [hk]

/-- `shrq $63`: the sign bit. -/
theorem shr63 (x : BitVec 64) : x.ushiftRight 63 = BitVec.ofNat 64 x.msb.toNat := by
  apply BitVec.eq_of_toNat_eq
  show (x >>> 63).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.msb_eq_decide]
  have := x.isLt
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp [h, Nat.shiftRight_eq_div_pow]; omega
  · simp [h, Nat.shiftRight_eq_div_pow]; omega


/-! ## The mode -/

/-- The first and the last word of the window. -/
def loW (P : Par) : BitVec 64 := P.ws P.wlo
def hiW (P : Par) : BitVec 64 := P.ws (P.wlo + (P.wn - 1))

/-- The two members of a two-element window with zero interior: the first bit of `loW` and the
    last bit of `hiW`. -/
def pv1 (P : Par) : Nat := 64 * P.wlo + (loW P).clz.toNat
def pv2 (P : Par) : Nat := 64 * (P.wlo + (P.wn - 1)) + (63 - (hiW P).ctz.toNat)

/-- The pair mode: the window's ends each hold one bit and the interior is zero; the second
    member is a vertex. -/
def Pair (P : Par) : Prop := Ends P ∧ (loW P).cpop.toNat = 1 ∧ (hiW P).cpop.toNat = 1 ∧ pv2 P < P.n

instance (P : Par) : Decidable (Pair P) := by unfold Pair; infer_instance

/-- The member-loop mode the routine keeps in `xmm15`: 0 general, 1 the two end words, 2 the pair,
    3 one word. -/
def modeOf (P : Par) : Nat := if P.wn < 2 then 3 else if Ends P then (if Pair P then 2 else 1) else 0

/-- The graph is symmetric below `n` (`RefineCells.Dom.symm`). -/
def Sym (P : Par) : Prop := ∀ u < P.n, ∀ v < P.n,
  isElt (fun k => P.g (u * P.m + k)) v = isElt (fun k => P.g (v * P.m + k)) u

theorem modeOf_lt (P : Par) : modeOf P < 4 := by
  unfold modeOf; split
  · omega
  · split
    · split <;> omega
    · omega

theorem ne_zero_of_cpop (x : BitVec 64) (h : x.cpop.toNat = 1) : x ≠ 0 := by
  rintro rfl; simp [BitVec.cpop_zero] at h

theorem rowCount_one (P : Par) (v : Nat) (h : P.wn = 1) :
    rowCount P v = (P.g (v * P.m + P.wlo) &&& P.ws P.wlo).cpop.toNat := by
  simp [rowCount, h, BitVec.and_comm]

theorem clz_lt (x : BitVec 64) (hx : x ≠ 0) : x.clz.toNat < 64 := by
  simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx

theorem ctz_lt (x : BitVec 64) (hx : x ≠ 0) : x.ctz.toNat < 64 := by
  simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr hx

theorem pv1_lt_pv2 (P : Par) (hp : Pair P) : pv1 P < pv2 P := by
  have := clz_lt _ (ne_zero_of_cpop _ hp.2.1)
  have := hp.1.1
  unfold pv1 pv2; omega

/-- In the pair mode a row's count is its bits at the two members. -/
theorem rowCount_pair (P : Par) (hp : Pair P) (u : Nat) :
    rowCount P u = (isElt (fun k => P.g (u * P.m + k)) (pv1 P)).toNat +
      (isElt (fun k => P.g (u * P.m + k)) (pv2 P)).toNat := by
  obtain ⟨hE, h1, h2, -⟩ := hp
  have hl := ne_zero_of_cpop _ h1
  have hh := ne_zero_of_cpop _ h2
  have hcl := clz_lt _ hl
  have hct := ctz_lt _ hh
  rw [rowCount_ends P u hE]
  unfold isElt
  rw [and_bit_lsb, and_bit_lsb]
  have e1 : pv1 P / 64 = P.wlo := by unfold pv1; omega
  have e2 : pv1 P % 64 = (loW P).clz.toNat := by unfold pv1; omega
  have e3 : pv2 P / 64 = P.wlo + (P.wn - 1) := by unfold pv2; omega
  have e4 : pv2 P % 64 = 63 - (hiW P).ctz.toNat := by unfold pv2; omega
  rw [e1, e2, e3, e4, show 63 - (63 - (hiW P).ctz.toNat) = (hiW P).ctz.toNat by omega]
  have b1 := BitVec.getLsbD_true_clz_of_ne_zero (w := 64) (by decide) hl
  have b2 := BitVec.getLsbD_true_ctz_of_ne_zero hh
  rw [show 64 - 1 - (loW P).clz.toNat = 63 - (loW P).clz.toNat by omega] at b1
  rw [show P.ws P.wlo = loW P from rfl, show P.ws (P.wlo + (P.wn - 1)) = hiW P from rfl,
    cpop_and_one _ _ h1 _ (by omega) b1, cpop_and_one _ _ h2 _ hct b2, Nat.add_assoc]

/-- With the graph symmetric, the pair mode reads bit `u` of the members' rows. -/
theorem rowCount_pair_sym (P : Par) (hp : Pair P) (hs : Sym P) (u : Nat) (hu : u < P.n) :
    rowCount P u = (P.g (pv1 P * P.m + u / 64) <<< (u % 64)).msb.toNat +
      (P.g (pv2 P * P.m + u / 64) <<< (u % 64)).msb.toNat := by
  have h12 := pv1_lt_pv2 P hp
  have h2 := hp.2.2.2
  rw [rowCount_pair P hp u, hs u hu _ (by omega), hs u hu _ h2, isElt_msb', isElt_msb']

variable [Kraken.WellFormedLayout cells]

/-! ## Blocks -/

omit [Kraken.WellFormedLayout cells] in
theorem g64 (a b : BitVec 64) :
    (!((a - b) == 0) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  rw [ge64, (sub_facts64 a b).2.2.2.2]
  by_cases h : b.toInt < a.toInt
  · simp [h, Int.le_of_lt h, Int.ne_of_gt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

omit [Kraken.WellFormedLayout cells] in
theorem g64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#64) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy; exact g64 a b

omit [Kraken.WellFormedLayout cells] in
theorem toInt_neg_ofNat (c : Nat) (h : c < 2 ^ 63) : (-BitVec.ofNat 64 c).toInt = -(c : Int) := by
  rw [BitVec.toInt_neg, toInt_ofNat64 c h, bmod64]; split <;> omega

omit [Kraken.WellFormedLayout cells] in
theorem i64_1 : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide

omit [Kraken.WellFormedLayout cells] in
theorem toInt_sub_ofNat (k wn : Nat) (hk : k < 2 ^ 62) (hwn : wn < 2 ^ 62) :
    (BitVec.ofNat 64 k - BitVec.ofNat 64 wn).toInt = (k : Int) - wn := by
  rw [BitVec.toInt_sub, toInt_ofNat64 k (by omega), toInt_ofNat64 wn (by omega), bmod64]; split <;> omega

set_option maxRecDepth 20000 in
/-- Instructions 242-245: `prev = 0`, `flag = 0`; is `wn < 2`? -/
theorem blk_scan (s : MachineData) (wn : Nat) (hwn : wn < 2 ^ 31)
    (hr14 : s.regs.r14.toBitVec = -BitVec.ofNat 64 wn) :
    At 524 s (Post (if wn < 2 then 549 else 529) { s.regs with rax := .ofBitVec 0#64 }
      { s.zmms with zmm13 := vx s.regs.r8.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hr14, BitVec.xor_self, BitVec.setWidth_zero]
      rw [g64' _ _ _ _ rfl (by decide : (18446744073709551614#64).toInt = -2), toInt_neg_ofNat wn (by omega)]
      by_cases h : wn < 2
      · rw [decide_eq_true (by omega : (-2 : Int) < -(wn : Int))]
        simp only [h, ↓reduceIte, Kraken.Effects.All]
        kfin
      · rw [decide_eq_false (by omega : ¬ (-2 : Int) < -(wn : Int))]
        simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 247: `k = 1 - wn`, the offset of word `wlo + 1` from the end of the window. -/
theorem blk_k (s : MachineData) :
    At 529 s (Post 530 { s.regs with rcx := .ofBitVec (s.regs.r14.toBitVec + 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [i64_1]
      kfin

/-- Instructions 248-249: is word `k` the last one? -/
theorem blk_icmp (s : MachineData) (k wn : Nat) (hk : k < wn) (hwn : wn < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k - BitVec.ofNat 64 wn) :
    At 530 s (Post (if wn ≤ k + 1 then 538 else 533) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      rw [ge64' _ _ _ _ rfl (by decide : (18446744073709551615#64).toInt = -1), toInt_sub_ofNat k wn (by omega) (by omega)]
      by_cases h : wn ≤ k + 1
      · rw [decide_eq_true (by omega : (-1 : Int) ≤ (k : Int) - wn)]
        simp only [h, ↓reduceIte, Kraken.Effects.All]
        kfin
      · rw [decide_eq_false (by omega : ¬ (-1 : Int) ≤ (k : Int) - wn)]
        simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 251-253: load word `k`; leave if it is not zero. -/
theorem blk_iload (s : MachineData) (W x w : BitVec 64) (hr13 : s.regs.r13.toBitVec = W)
    (hrcx : s.regs.rcx.toBitVec = x) (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (w.toNat : Int)) :
    At 533 s (Post (if w = 0#64 then 536 else 574) { s.regs with rdx := .ofBitVec w } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hrcx]; exact kread hlw
    kstep 2
    tactic =>
      knorm [BitVec.and_self]
      by_cases h : w = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_false_eq_true,
          ↓reduceIte, Kraken.Effects.All, Bool.not_false]
        kfin

/-- Instructions 254-255: next word. -/
theorem blk_inc (s : MachineData) :
    At 536 s (Post 530 { s.regs with rcx := .ofBitVec (s.regs.rcx.toBitVec + 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

omit [Kraken.WellFormedLayout cells] in
theorem addr_m8 (X : BitVec 64) : X + BitVec.ofInt 64 (Int64.toInt (-8)) = X - 8#64 := by
  rw [show BitVec.ofInt 64 (Int64.toInt (-8)) = -8#64 by decide]; bv_omega

omit [Kraken.WellFormedLayout cells] in
theorem add32_cpop2 (x y : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 x.cpop + BitVec.setWidth 32 y.cpop) =
      BitVec.ofNat 64 (y.cpop.toNat + x.cpop.toNat) := by
  have := BitVec.toNat_cpop_le x
  have := BitVec.toNat_cpop_le y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

omit [Kraken.WellFormedLayout cells] in
theorem cpop_ofNat (x : BitVec 64) : x.cpop = BitVec.ofNat 64 x.cpop.toNat := by simp

omit [Kraken.WellFormedLayout cells] in
theorem cpop_le64 (x : BitVec 64) : x.cpop.toNat ≤ 64 := BitVec.toNat_cpop_le x

omit [Kraken.WellFormedLayout cells] in
theorem cpop_cmp1 (x : BitVec 64) : (BitVec.setWidth 32 x.cpop - 1#32 == 0#32) = decide (x.cpop.toNat = 1) := by
  rw [cpop_ofNat, setWidth_ofNat _ (by have := cpop_le64 x; omega), show (1#32) = BitVec.ofNat 32 1 from rfl,
    beq_ofNat32 _ _ (by have := cpop_le64 x; omega) (by decide)]
  simp

set_option maxRecDepth 20000 in
/-- Instructions 256-260: `flag = 1`; `lo = workset[wlo]`; is `popcount(lo) = 1`? -/
theorem blk_set (s : MachineData) (W N x : BitVec 64) (hr13 : s.regs.r13.toBitVec = W)
    (hr14 : s.regs.r14.toBitVec = N) (hl : Mem.loadInt s.dmem (W + N * 8#64) 8 = some (x.toNat : Int)) :
    At 538 s (Post (if x.cpop.toNat = 1 then 544 else 574)
      { s.regs with rax := .ofBitVec 1#64, rcx := .ofBitVec x, rdx := .ofBitVec x.cpop } s.zmms s.dmem s.df) := by
  unfold At
  have hc := cpop_le64 x
  sym =>
    kstep 2
    case hread => tactic => knorm [hr13, hr14]; exact kread hl
    kstep 3
    tactic =>
      knorm [cpop_cmp1]
      by_cases h : x.cpop.toNat = 1
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 262-266: `hi = workset[wlo + wn - 1]`; is `popcount(hi) = 1`? -/
theorem blk_set2 (s : MachineData) (W y : BitVec 64) (hr13 : s.regs.r13.toBitVec = W)
    (hl : Mem.loadInt s.dmem (W - 8#64) 8 = some (y.toNat : Int)) :
    At 544 s (Post (if y.cpop.toNat = 1 then 553 else 574)
      { s.regs with rsi := .ofBitVec y, rdx := .ofBitVec y.cpop } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, addr_m8]; exact kread hl
    kstep 3
    tactic =>
      knorm [cpop_cmp1]
      by_cases h : y.cpop.toNat = 1
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        sym =>
          kstep 1
          tactic => kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 268-270: one word: keep it in `r13`; mode 3. -/
theorem blk_one (s : MachineData) (W y : BitVec 64) (hr13 : s.regs.r13.toBitVec = W)
    (hl : Mem.loadInt s.dmem (W - 8#64) 8 = some (y.toNat : Int)) :
    At 549 s (Post 574 { s.regs with r13 := .ofBitVec y, rax := .ofBitVec 3#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, addr_m8]; exact kread hl
    kstep 2
    tactic =>
      knorm []
      kfin

omit [Kraken.WellFormedLayout cells] in
theorem xor63 : ∀ t : Fin 64, BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 t.val) ^^^ 63#32) =
    BitVec.ofNat 64 (63 - t.val) := by decide

omit [Kraken.WellFormedLayout cells] in
theorem shl6c (a : Nat) : BitVec.ofNat 64 a <<< 6 = BitVec.ofNat 64 (64 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

omit [Kraken.WellFormedLayout cells] in
theorem not_neg_ofNat (wn : Nat) (h : 1 ≤ wn) (h2 : wn < 2 ^ 63) :
    ~~~(-BitVec.ofNat 64 wn) = BitVec.ofNat 64 (wn - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show wn < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show wn - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 64 - wn < 2 ^ 64 by omega)]
  omega

omit [Kraken.WellFormedLayout cells] in
theorem cf64c (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  by_cases h : a.toNat < b.toNat
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = 2 ^ 64 - b.toNat + a.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [h, decide_true, bne_iff_ne, ne_eq]
    omega
  · have : ((2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 : Nat) = a.toNat - b.toNat := by
      rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, bne_eq_false_iff_eq]
    omega

set_option maxRecDepth 20000 in
/-- Instructions 271-285: the members `v1`, `v2` of the pair; leave unless `v2 < n`. -/
theorem blk_pairv (s : MachineData) (A x y : BitVec 64) (wlo wn n : Nat) (hx : x ≠ 0) (hy : y ≠ 0)
    (hwlo : wlo < 2 ^ 31) (hwn1 : 1 ≤ wn) (hwn : wn < 2 ^ 31) (hn : n < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = x) (hrsi : s.regs.rsi.toBitVec = y) (hrdi : s.regs.rdi.toBitVec = A)
    (hr14 : s.regs.r14.toBitVec = -BitVec.ofNat 64 wn)
    (h84 : Mem.loadInt s.dmem (A + 84#64) 4 = some ((BitVec.ofNat 32 wlo).toNat : Int))
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n).toNat : Int)) :
    At 553 s (Post (if 64 * (wlo + (wn - 1)) + (63 - y.ctz.toNat) < n then 568 else 574)
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (64 * wlo + x.clz.toNat)),
          rsi := .ofBitVec (BitVec.ofNat 64 (63 - y.ctz.toNat)), rdx := .ofBitVec (BitVec.ofNat 64 n),
          r9 := .ofBitVec (BitVec.ofNat 64 (64 * (wlo + (wn - 1)) + (63 - y.ctz.toNat))) }
      s.zmms s.dmem s.df) := by
  unfold At
  obtain ⟨c1, hc1, hcl⟩ : ∃ c, c < 64 ∧ x.clz = BitVec.ofNat 64 c := ⟨x.clz.toNat, clz_lt x hx, by simp⟩
  obtain ⟨t, ht, hct⟩ : ∃ c, c < 64 ∧ y.ctz = BitVec.ofNat 64 c := ⟨y.ctz.toNat, ctz_lt y hy, by simp⟩
  have e1 : x.clz.toNat = c1 := by rw [hcl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : y.ctz.toNat = t := by rw [hct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  have ex := xor63 ⟨t, ht⟩
  simp only at ex
  have ev2 : BitVec.ofNat 64 (63 - t) + (BitVec.ofNat 64 (64 * wlo) + BitVec.ofNat 64 (64 * (wn - 1))) =
      BitVec.ofNat 64 (64 * (wlo + (wn - 1)) + (63 - t)) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  have ev1 : BitVec.ofNat 64 (64 * wlo) + BitVec.ofNat 64 c1 = BitVec.ofNat 64 (64 * wlo + c1) := by
    rw [← BitVec.ofNat_add]
  sym =>
    kstep 3
    kstep 1
    case hread => tactic => knorm [hrdi]; exact kread h84
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 4
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 2
            kstep 1
            case hread => tactic => knorm [hrdi]; exact kread h80
            kstep 2
            tactic =>
              knorm [hrcx, hrsi, hcl, hct, hr14, ex, signExtend_ofNat wlo hwlo, signExtend_ofNat n hn,
                BitVec.ofInt_natCast, not_neg_ofNat wn hwn1 (by omega), shl6c, ev1, ev2, cf64c]
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              by_cases h : 64 * (wlo + (wn - 1)) + (63 - t) < n
              · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                kfin

omit [Kraken.WellFormedLayout cells] in
theorem ofNat_toNat_mul (X Y : BitVec 64) : BitVec.ofNat 64 (X.toNat * Y.toNat) = X * Y := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

set_option maxRecDepth 20000 in
/-- Instructions 286-291: the rows of `v1` and `v2` in `r11` and `r13`; mode 2. -/
theorem blk_rows (s : MachineData) (A G : BitVec 64) (v1 v2 m : Nat)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v1) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 v2)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hrdi : s.regs.rdi.toBitVec = A)
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int)) :
    At 568 s (Post 574
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 (v1 * m)), r9 := .ofBitVec (BitVec.ofNat 64 (v2 * m)),
          rdx := .ofBitVec G, r11 := .ofBitVec (G + BitVec.ofNat 64 (8 * (v1 * m))),
          r13 := .ofBitVec (G + BitVec.ofNat 64 (8 * (v2 * m))), rax := .ofBitVec 2#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, hr9, hr12, ofNat_toNat_mul]
      sym =>
        kstep 1
        case hread => tactic => knorm [hrdi]; exact kread h0
        kstep 3
        tactic =>
          knorm [ofInt_toNat]
          kfin

/-- Instructions 293-294: keep the mode in `xmm15`; to the cell loop. -/
theorem blk_flag (s : MachineData) :
    At 574 s (Post 22 s.regs { s.zmms with zmm15 := vx s.regs.rax.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

omit [Kraken.WellFormedLayout cells] in
theorem cmp_mode (f k : Nat) (hf : f < 4) (hk : k < 4) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 f) - BitVec.ofNat 32 k == 0#32) = decide (f = k) := by
  rw [setWidth_ofNat f (by omega), beq_ofNat32 f k (by omega) (by omega)]

omit [Kraken.WellFormedLayout cells] in
theorem cmp_eq (f : Nat) (hf : f < 4) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 f) - BitVec.ofNat 32 f == 0#32) = true := by
  rw [cmp_mode f f hf hf, decide_eq_true rfl]

omit [Kraken.WellFormedLayout cells] in
theorem cmp_ne (f k : Nat) (hf : f < 4) (hk : k < 4) (h : f ≠ k) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 f) - BitVec.ofNat 32 k == 0#32) = false := by
  rw [cmp_mode f k hf hk, decide_eq_false h]

omit [Kraken.WellFormedLayout cells] in
theorem vx_small (k : Nat) (hk : k < 2 ^ 64) :
    BitVec.setWidth 512 (BitVec.setWidth 128 (BitVec.ofNat 64 k)) = BitVec.ofNat 512 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `.Lcell`, the one-word mode: `next` to `r14`, `cell1` to `rdi`; to `.LOne1`. -/
theorem blk_pick3 (s : MachineData) (hz15 : s.zmms.zmm15 = vx (BitVec.ofNat 64 3)) :
    At 41 s (Post 63
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 3), r14 := s.regs.rax, rdi := s.regs.r8 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz15, vx_low, cmp_eq 3 (by decide)]
      try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
        beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
      sym =>
        kstep 3
        tactic => kfin

/-- `.Lcell`, the pair mode: `next` to `r14`, `cell1` to `r12`; to `.LPair`. -/
theorem blk_pick2 (s : MachineData) (hz15 : s.zmms.zmm15 = vx (BitVec.ofNat 64 2)) :
    At 41 s (Post 115
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 2), r14 := s.regs.rax, r12 := s.regs.r8 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz15, vx_low, cmp_ne 2 3 (by decide) (by decide) (by decide)]
      try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
        beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
      sym =>
        kstep 2
        tactic =>
          knorm [cmp_eq 2 (by decide)]
          try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
            beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
          sym =>
            kstep 3
            tactic => kfin

/-- `.Lcell`, the two-end-word mode: `cell1` to `xmm7`, `next` to `rdi`; to `.LFast`. -/
theorem blk_pick1 (s : MachineData) (hz15 : s.zmms.zmm15 = vx (BitVec.ofNat 64 1)) :
    At 41 s (Post 183
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 1), rdi := s.regs.rax }
      { s.zmms with zmm7 := vx s.regs.r8.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz15, vx_low, cmp_ne 1 3 (by decide) (by decide) (by decide)]
      try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
        beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
      sym =>
        kstep 2
        tactic =>
          knorm [cmp_ne 1 2 (by decide) (by decide) (by decide)]
          try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
            beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
          sym =>
            kstep 3
            tactic =>
              knorm [cmp_eq 1 (by decide)]
              try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
                beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
              sym =>
                kstep 2
                tactic =>
                  kfin
                  all_goals (rw [hz15, vx_small _ (by decide)])

/-- `.Lcell`, the general mode: `cell1` to `xmm7`, `next` to `rsi`; to `.LMem`. -/
theorem blk_pick0 (s : MachineData) (hz15 : s.zmms.zmm15 = vx (BitVec.ofNat 64 0)) :
    At 41 s (Post 251
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 0), rsi := s.regs.rax }
      { s.zmms with zmm7 := vx s.regs.r8.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hz15, vx_low, cmp_ne 0 3 (by decide) (by decide) (by decide)]
      try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
        beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
      sym =>
        kstep 2
        tactic =>
          knorm [cmp_ne 0 2 (by decide) (by decide) (by decide)]
          try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
            beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
          sym =>
            kstep 3
            tactic =>
              knorm [cmp_ne 0 1 (by decide) (by decide) (by decide)]
              try simp (config := { decide := true }) only [Bool.not_true, Bool.not_false,
                beq_self_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
              sym =>
                kstep 2
                tactic =>
                  kfin
                  all_goals (rw [hz15, vx_small _ (by decide)])

omit [Kraken.WellFormedLayout cells] in
theorem sub8 (X : BitVec 64) (wn : Nat) (h1 : 1 ≤ wn) (h2 : wn < 2 ^ 63) :
    X - 8#64 = X + (BitVec.ofNat 64 (wn - 1) - BitVec.ofNat 64 wn) * 8#64 := by
  obtain ⟨k, rfl⟩ : ∃ k, wn = k + 1 := ⟨wn - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [BitVec.ofNat_add]; bv_omega

omit [Kraken.WellFormedLayout cells] in
theorem negN8 (X : BitVec 64) (wn : Nat) :
    X + -BitVec.ofNat 64 wn * 8#64 = X + (BitVec.ofNat 64 0 - BitVec.ofNat 64 wn) * 8#64 := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_sub]

/-! ## The scan for the mode -/

/-- `r11` in the cell loop: row `v1` in the pair mode, else the end of the window in `g`. -/
def Ctx.r11v (E : Ctx) : BitVec 64 :=
  if modeOf E.P = 2 then E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m))
  else E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))

/-- `r13` in the cell loop: the window word in the one-word mode, row `v2` in the pair mode,
    else the end of the window in `workset`. -/
def Ctx.r13v (E : Ctx) : BitVec 64 :=
  if modeOf E.P = 3 then E.P.ws E.P.wlo
  else if modeOf E.P = 2 then E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m))
  else E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))

omit [Kraken.WellFormedLayout cells] in
theorem regs_fix (r : Reg64s) (a b c e f X Y : UInt64) (h1 : r.r11 = X) (h2 : r.r13 = Y) :
    { r with rax := a, rcx := b, rdx := c, rsi := e, r9 := f } =
      { r with rax := a, rcx := b, rdx := c, rsi := e, r9 := f, r11 := X, r13 := Y } := by
  cases r; cases h1; cases h2; rfl

omit [Kraken.WellFormedLayout cells] in
theorem regs_fix11 (r : Reg64s) (a b c e f X Y : UInt64) (h1 : r.r11 = X) :
    { r with rax := a, rcx := b, rdx := c, rsi := e, r9 := f, r13 := Y } =
      { r with rax := a, rcx := b, rdx := c, rsi := e, r9 := f, r11 := X, r13 := Y } := by
  cases r; cases h1; rfl

omit [Kraken.WellFormedLayout cells] in
theorem mode_one (P : Par) (hE : Ends P) (hp : ¬ Pair P) : modeOf P = 1 := by
  unfold modeOf; rw [if_neg (by have := hE.1; omega), if_pos hE, if_neg hp]

omit [Kraken.WellFormedLayout cells] in
theorem mode_two (P : Par) (hp : Pair P) : modeOf P = 2 := by
  unfold modeOf; rw [if_neg (by have := hp.1.1; omega), if_pos hp.1, if_pos hp]

omit [Kraken.WellFormedLayout cells] in
theorem mode_zero (P : Par) (hwn : 2 ≤ P.wn) (hE : ¬ Ends P) : modeOf P = 0 := by
  unfold modeOf; rw [if_neg (by omega), if_neg hE]

omit [Kraken.WellFormedLayout cells] in
theorem mode_three (P : Par) (hwn : P.wn < 2) : modeOf P = 3 := by
  unfold modeOf; rw [if_pos hwn]

theorem loop_scan (P : Par) (W : BitVec 64) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (Q : MachineState → Prop) (hwn2 : 2 ≤ P.wn) (hwn : P.wn < 2 ^ 31)
    (hlw : ∀ k < P.wn, Mem.loadInt m (W + (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) * 8#64) 8 =
      some ((P.ws (P.wlo + k)).toNat : Int))
    (hr13 : r0.r13.toBitVec = W)
    (zero : ∀ (d : MachineData) (a b : UInt64), Ends P →
      d.regs = { r0 with rax := .ofBitVec 0#64, rcx := a, rdx := b } →
      d.zmms = z → d.dmem = m → d.df = df → At 538 d Q)
    (nz : ∀ (d : MachineData) (a b : UInt64), ¬ Ends P →
      d.regs = { r0 with rax := .ofBitVec 0#64, rcx := a, rdx := b } →
      d.zmms = z → d.dmem = m → d.df = df → At 574 d Q) :
    ∀ (t k : Nat) (d : MachineData) (b : UInt64), k + t = P.wn - 1 → 1 ≤ k →
      (∀ j, 0 < j → j < k → P.ws (P.wlo + j) = 0) →
      d.regs = { r0 with
        rax := .ofBitVec 0#64, rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn), rdx := b } →
      d.zmms = z → d.dmem = m → d.df = df → At 530 d Q := by
  intro t
  induction t with
  | zero =>
    intro k d b hk _ hz0 hd hz hm hdf
    refine At.seq (blk_icmp d k P.wn (by omega) hwn (by rw [hd])) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    have hE : Ends P := ⟨hwn2, fun j _ h0 h1 => hz0 j h0 (by omega)⟩
    exact zero d1 _ b hE (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
  | succ t ih =>
    intro k d b hk hk1 hz0 hd hz hm hdf
    refine At.seq (blk_icmp d k P.wn (by omega) hwn (by rw [hd])) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    refine At.seq (blk_iload d1 W (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) (P.ws (P.wlo + k))
      (by rw [hr1, hd]; exact hr13) (by rw [hr1, hd]) (by rw [hm1, hm]; exact hlw k (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    by_cases hw : P.ws (P.wlo + k) = 0#64
    · rw [if_pos hw]
      refine At.seq (blk_inc d2) ?_
      intro d3 hr3 hz3 hm3 hdf3
      refine ih (k + 1) d3 (.ofBitVec (P.ws (P.wlo + k))) (by omega) (by omega) ?_ ?_
        (by rw [hz3, hz2, hz1, hz]) (by rw [hm3, hm2, hm1, hm]) (by rw [hdf3, hdf2, hdf1, hdf])
      · intro j h0 h1
        by_cases hj : j = k
        · rw [hj]; exact hw
        · exact hz0 j h0 (by omega)
      · rw [hr3, hr2, hr1, hd]
        simp only [UInt64.toBitVec_ofBitVec]
        congr 2
        rw [BitVec.ofNat_add]; bv_omega
    · rw [if_neg hw]
      have hE : ¬ Ends P := fun hE => hw (hE.2 k (by omega) (by omega) (by omega))
      exact nz d2 _ _ hE (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm])
        (by rw [hdf2, hdf1, hdf])

/-- The exit of the scan: the mode in `rax`, `r11` and `r13` as the mode needs them. -/
abbrev ScanFin (E : Ctx) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool) (Q : MachineState → Prop) :=
  ∀ (d : MachineData) (a b c e : UInt64),
    d.regs = { r0 with
      rax := .ofBitVec (BitVec.ofNat 64 (modeOf E.P)), rcx := a, rdx := b, rsi := c, r9 := e,
      r11 := .ofBitVec E.r11v, r13 := .ofBitVec E.r13v } →
    d.zmms = z → d.dmem = m → d.df = df → At 574 d Q

/-- Instructions 256-292 with the interior of the window zero: the pair test. -/
theorem pair_tail (E : Ctx) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool) (Q : MachineState → Prop)
    (hE : Ends E.P) (hwn : E.P.wn < 2 ^ 31) (hwlo : E.P.wlo < 2 ^ 31) (hn : E.P.n < 2 ^ 31)
    (hlw : ∀ k < E.P.wn, Mem.loadInt m (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      (BitVec.ofNat 64 k - BitVec.ofNat 64 E.P.wn) * 8#64) 8 = some ((E.P.ws (E.P.wlo + k)).toNat : Int))
    (hr13 : r0.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr11 : r0.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr14 : r0.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 E.P.m)
    (hrdi : r0.rdi.toBitVec = E.A)
    (h84 : Mem.loadInt m (E.A + 84#64) 4 = some ((BitVec.ofNat 32 E.P.wlo).toNat : Int))
    (h80 : Mem.loadInt m (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int))
    (h0 : Mem.loadInt m E.A 8 = some (E.g.toNat : Int))
    (fin : ScanFin E r0 z m df Q) (d : MachineData) (a b : UInt64)
    (hd : d.regs = { r0 with rax := .ofBitVec 0#64, rcx := a, rdx := b }) (hz : d.zmms = z) (hm : d.dmem = m)
    (hdf : d.df = df) : At 538 d Q := by
  have hwn2 := hE.1
  have e11 : r0.r11 = .ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) := uint64_ext (by simpa using hr11)
  have e13 : r0.r13 = .ofBitVec (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) := uint64_ext (by simpa using hr13)
  have one : ∀ (d1 : MachineData) (c e f g : UInt64), ¬ Pair E.P →
      d1.regs = { r0 with rax := .ofBitVec 1#64, rcx := c, rdx := e, rsi := f, r9 := g } →
      d1.zmms = z → d1.dmem = m → d1.df = df → At 574 d1 Q := by
    intro d1 c e f g hp hd1 hz1 hm1 hdf1
    have hmo := mode_one E.P hE hp
    refine fin d1 c e f g ?_ hz1 hm1 hdf1
    rw [hd1, hmo, regs_fix r0 _ _ _ _ _ _ _ e11 e13]
    simp only [Ctx.r11v, Ctx.r13v, hmo]
    rfl
  have hlo : Mem.loadInt d.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) + -BitVec.ofNat 64 E.P.wn * 8#64) 8 =
      some ((loW E.P).toNat : Int) := by
    rw [hm, negN8]; have := hlw 0 (by omega); simpa [loW] using this
  refine At.seq (blk_set d _ _ (loW E.P) (by rw [hd]; exact hr13) (by rw [hd]; exact hr14) hlo) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hc1 : (loW E.P).cpop.toNat = 1
  · rw [if_pos hc1]
    have hhi : Mem.loadInt d1.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) - 8#64) 8 =
        some ((hiW E.P).toNat : Int) := by
      rw [hm1, hm, sub8 _ E.P.wn (by omega) (by omega)]; exact hlw (E.P.wn - 1) (by omega)
    refine At.seq (blk_set2 d1 _ (hiW E.P) (by rw [hr1, hd]; exact hr13) hhi) ?_
    intro d2 hr2 hz2 hm2 hdf2
    by_cases hc2 : (hiW E.P).cpop.toNat = 1
    · rw [if_pos hc2]
      have hx := ne_zero_of_cpop _ hc1
      have hy := ne_zero_of_cpop _ hc2
      refine At.seq (blk_pairv d2 E.A (loW E.P) (hiW E.P) E.P.wlo E.P.wn E.P.n hx hy hwlo (by omega) hwn hn
        (by rw [hr2, hr1]) (by rw [hr2]) (by rw [hr2, hr1, hd]; exact hrdi) (by rw [hr2, hr1, hd]; exact hr14)
        (by rw [hm2, hm1, hm]; exact h84) (by rw [hm2, hm1, hm]; exact h80)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      by_cases hv : 64 * (E.P.wlo + (E.P.wn - 1)) + (63 - (hiW E.P).ctz.toNat) < E.P.n
      · rw [if_pos hv]
        have hp : Pair E.P := ⟨hE, hc1, hc2, hv⟩
        have hmo := mode_two E.P hp
        refine At.seq (blk_rows d3 E.A E.g (pv1 E.P) (pv2 E.P) E.P.m (by rw [hr3]; rfl) (by rw [hr3]; rfl)
          (by rw [hr3, hr2, hr1, hd]; exact hr12) (by rw [hr3, hr2, hr1, hd]; exact hrdi)
          (by rw [hm3, hm2, hm1, hm]; exact h0)) ?_
        intro d4 hr4 hz4 hm4 hdf4
        refine fin d4 (.ofBitVec (BitVec.ofNat 64 (pv1 E.P * E.P.m))) (.ofBitVec E.g)
          (.ofBitVec (BitVec.ofNat 64 (63 - (hiW E.P).ctz.toNat))) (.ofBitVec (BitVec.ofNat 64 (pv2 E.P * E.P.m)))
          ?_ (by rw [hz4, hz3, hz2, hz1, hz]) (by rw [hm4, hm3, hm2, hm1, hm])
          (by rw [hdf4, hdf3, hdf2, hdf1, hdf])
        rw [hr4, hr3, hr2, hr1, hd]
        simp only [Ctx.r11v, Ctx.r13v, hmo]
        rfl
      · rw [if_neg hv]
        exact one d3 _ _ _ _ (fun hp => hv hp.2.2.2) (by rw [hr3, hr2, hr1, hd]) (by rw [hz3, hz2, hz1, hz])
          (by rw [hm3, hm2, hm1, hm]) (by rw [hdf3, hdf2, hdf1, hdf])
    · rw [if_neg hc2]
      exact one d2 _ _ _ d.regs.r9 (fun hp => hc2 hp.2.2.1) (by rw [hr2, hr1, hd]) (by rw [hz2, hz1, hz])
        (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
  · rw [if_neg hc1]
    exact one d1 _ _ d.regs.rsi d.regs.r9 (fun hp => hc1 hp.2.1) (by rw [hr1, hd]) (by rw [hz1, hz])
      (by rw [hm1, hm]) (by rw [hdf1, hdf])

/-- Instructions 242-294, from the jump at entry: decide the mode, keep it in `xmm15` with
    `prev = cell1` in `xmm13`, set `r11` and `r13` for it, and continue at the cell-loop head. -/
theorem scan_entry (E : Ctx) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (Q : MachineState → Prop) (hwn0 : 0 < E.P.wn) (hwn : E.P.wn < 2 ^ 31) (hwlo : E.P.wlo < 2 ^ 31)
    (hn : E.P.n < 2 ^ 31)
    (hlw : ∀ k < E.P.wn, Mem.loadInt m (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      (BitVec.ofNat 64 k - BitVec.ofNat 64 E.P.wn) * 8#64) 8 = some ((E.P.ws (E.P.wlo + k)).toNat : Int))
    (hr13 : r0.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr11 : r0.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr14 : r0.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hr12 : r0.r12.toBitVec = BitVec.ofNat 64 E.P.m)
    (hrdi : r0.rdi.toBitVec = E.A)
    (h84 : Mem.loadInt m (E.A + 84#64) 4 = some ((BitVec.ofNat 32 E.P.wlo).toNat : Int))
    (h80 : Mem.loadInt m (E.A + 80#64) 4 = some ((BitVec.ofNat 32 E.P.n).toNat : Int))
    (h0 : Mem.loadInt m E.A 8 = some (E.g.toNat : Int))
    (cont : ∀ (d : MachineData) (a b c e f : UInt64),
      d.regs = { r0 with
        rax := a, rcx := b, rdx := c, rsi := e, r9 := f, r11 := .ofBitVec E.r11v, r13 := .ofBitVec E.r13v } →
      d.zmms = { z with zmm13 := vx r0.r8.toBitVec, zmm15 := vx (BitVec.ofNat 64 (modeOf E.P)) } →
      d.dmem = m → d.df = df → At 22 d Q)
    (d : MachineData) (hd : d.regs = r0) (hz : d.zmms = z) (hm : d.dmem = m) (hdf : d.df = df) :
    At 524 d Q := by
  refine At.seq (blk_scan d E.P.wn hwn (by rw [hd]; exact hr14)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have e11 : r0.r11 = .ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) := uint64_ext (by simpa using hr11)
  have e13 : r0.r13 = .ofBitVec (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) := uint64_ext (by simpa using hr13)
  have fin : ScanFin E r0 { z with zmm13 := vx r0.r8.toBitVec } m df Q := by
    intro d2 a b c e hr2 hz2 hm2 hdf2
    refine At.seq (blk_flag d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine cont d3 _ a b c e (by rw [hr3, hr2]) ?_ (by rw [hm3, hm2]) (by rw [hdf3, hdf2])
    rw [hz3, hz2, hr2]
  by_cases h2 : E.P.wn < 2
  · rw [if_pos h2]
    have hmo := mode_three E.P h2
    have hl : Mem.loadInt d1.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) - 8#64) 8 =
        some ((E.P.ws E.P.wlo).toNat : Int) := by
      rw [hm1, hm, sub8 _ E.P.wn (by omega) (by omega)]
      have := hlw (E.P.wn - 1) (by omega)
      rwa [show E.P.wlo + (E.P.wn - 1) = E.P.wlo by omega] at this
    refine At.seq (blk_one d1 _ (E.P.ws E.P.wlo) (by rw [hr1, hd]; exact hr13) hl) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine fin d2 r0.rcx r0.rdx r0.rsi r0.r9 ?_ (by rw [hz2, hz1, hz, hd]) (by rw [hm2, hm1, hm])
      (by rw [hdf2, hdf1, hdf])
    rw [hr2, hr1, hd, hmo]
    rw [show ({ ({ r0 with rax := .ofBitVec 0#64 } : Reg64s) with
          r13 := .ofBitVec (E.P.ws E.P.wlo), rax := .ofBitVec 3#64 } : Reg64s) = { r0 with
          rax := .ofBitVec 3#64, rcx := r0.rcx, rdx := r0.rdx, rsi := r0.rsi, r9 := r0.r9,
          r13 := .ofBitVec (E.P.ws E.P.wlo) } from rfl,
      regs_fix11 r0 _ _ _ _ _ _ _ e11]
    simp only [Ctx.r11v, Ctx.r13v, hmo]
    rfl
  · rw [if_neg h2]
    refine At.seq (blk_k d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine loop_scan E.P _ r0 { z with zmm13 := vx r0.r8.toBitVec } m df Q (by omega) hwn hlw hr13
      (fun d3 a b hE hr3 hz3 hm3 hdf3 => pair_tail E r0 _ m df Q hE hwn hwlo hn hlw hr13 hr11 hr14 hr12 hrdi
        h84 h80 h0 fin d3 a b hr3 hz3 hm3 hdf3) ?_
      (E.P.wn - 2) 1 d2 r0.rdx (by omega) (Nat.le_refl _) (fun j h0 h1 => by omega) ?_
      (by rw [hz2, hz1, hz, hd]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
    · intro d3 a b hE hr3 hz3 hm3 hdf3
      have hmo := mode_zero E.P (by omega) hE
      refine fin d3 a b r0.rsi r0.r9 ?_ hz3 hm3 hdf3
      rw [hr3, hmo, show ({ r0 with rax := .ofBitVec 0#64, rcx := a, rdx := b } : Reg64s) =
        { r0 with rax := .ofBitVec (BitVec.ofNat 64 0), rcx := a, rdx := b, rsi := r0.rsi, r9 := r0.r9 } from rfl,
        regs_fix r0 _ _ _ _ _ _ _ e11 e13]
      simp only [Ctx.r11v, Ctx.r13v, hmo]
      rfl
    · rw [hr2, hr1, hd]
      simp only [UInt64.toBitVec_ofBitVec]
      congr 2
      rw [hr14]; bv_omega

/-- (copy `F`) the row of member `i`. -/
theorem blk_frow_F (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 183 s (Post 187
      { s.regs with rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `F`) the count of the row over the two end words. -/
theorem blk_fends_F (s : MachineData) (W R N a b c e : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hr14 : s.regs.r14.toBitVec = N) (hrdx : s.regs.rdx.toBitVec = R)
    (hla : Mem.loadInt s.dmem (W + N * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + N * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W - 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R - 8#64) 8 = some (e.toNat : Int)) :
    At 187 s (Post 194
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 ((a &&& b).cpop.toNat + (c &&& e).cpop.toNat)),
          rcx := .ofBitVec (c &&& e).cpop }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hr14]; exact kread hla
    kstep 1
    case hread => tactic => knorm [hrdx, hr14]; exact kread hlb
    kstep 2
    case hread => tactic => knorm [hr13, addr_m8]; exact kread hlc
    kstep 1
    case hread => tactic => knorm [hrdx, addr_m8]; exact kread hle
    kstep 2
    tactic =>
      knorm [ofInt_toNat, add32_cpop2]
      kfin

section countfast_F
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member over the two end words (mode 1, copy `F`). -/
theorem count_fast_F (hE : Ends E.P) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 183 194 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  have hwn2 := hE.1
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hmv : E.P.m * (st.lab i).toNat < E.P.m * E.P.n := Nat.mul_lt_mul_of_pos_left hv (by omega)
  have hmn' : E.P.m * E.P.n ≤ 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  refine At.seq (blk_frow_F d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have lw : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 = some ((E.P.ws (E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_ws _ _ _ _ hq (by omega)]
    exact h.load_ws himg _ (by omega)
  have lg : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) + (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_row _ _ _ _ _ hq (by omega) (by omega), Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_fends_F d1 (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) _ (-BitVec.ofNat 64 E.P.wn)
    (E.P.ws (E.P.wlo + 0)) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0))
    (E.P.ws (E.P.wlo + (E.P.wn - 1))) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1)))
    (by rw [hr1', hd]; exact hr13) (by rw [hr1', hd]; exact hr14) (by rw [hr1'])
    (by rw [hm1, negN8]; exact lw 0 (by omega)) (by rw [hm1, negN8]; exact lg 0 (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lw _ (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lg _ (by omega))) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.ws (E.P.wlo + 0) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0)).cpop.toNat +
      (E.P.ws (E.P.wlo + (E.P.wn - 1)) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1))).cpop.toNat =
      rowCount E.P (st.lab i).toNat := by
    rw [rowCount_ends E.P _ hE]; rfl
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx d2.regs.rcx a4 hK ?_ (by rw [hz2, hz1, hz])
    (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countfast_F

/-- (copy `E`) the row of member `i`. -/
theorem blk_frow_E (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 197 s (Post 201
      { s.regs with rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `E`) the count of the row over the two end words. -/
theorem blk_fends_E (s : MachineData) (W R N a b c e : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hr14 : s.regs.r14.toBitVec = N) (hrdx : s.regs.rdx.toBitVec = R)
    (hla : Mem.loadInt s.dmem (W + N * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + N * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W - 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R - 8#64) 8 = some (e.toNat : Int)) :
    At 201 s (Post 208
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 ((a &&& b).cpop.toNat + (c &&& e).cpop.toNat)),
          rcx := .ofBitVec (c &&& e).cpop }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hr14]; exact kread hla
    kstep 1
    case hread => tactic => knorm [hrdx, hr14]; exact kread hlb
    kstep 2
    case hread => tactic => knorm [hr13, addr_m8]; exact kread hlc
    kstep 1
    case hread => tactic => knorm [hrdx, addr_m8]; exact kread hle
    kstep 2
    tactic =>
      knorm [ofInt_toNat, add32_cpop2]
      kfin

section countfast_E
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member over the two end words (mode 1, copy `E`). -/
theorem count_fast_E (hE : Ends E.P) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 197 208 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  have hwn2 := hE.1
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hmv : E.P.m * (st.lab i).toNat < E.P.m * E.P.n := Nat.mul_lt_mul_of_pos_left hv (by omega)
  have hmn' : E.P.m * E.P.n ≤ 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  refine At.seq (blk_frow_E d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have lw : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 = some ((E.P.ws (E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_ws _ _ _ _ hq (by omega)]
    exact h.load_ws himg _ (by omega)
  have lg : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) + (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_row _ _ _ _ _ hq (by omega) (by omega), Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_fends_E d1 (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) _ (-BitVec.ofNat 64 E.P.wn)
    (E.P.ws (E.P.wlo + 0)) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0))
    (E.P.ws (E.P.wlo + (E.P.wn - 1))) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1)))
    (by rw [hr1', hd]; exact hr13) (by rw [hr1', hd]; exact hr14) (by rw [hr1'])
    (by rw [hm1, negN8]; exact lw 0 (by omega)) (by rw [hm1, negN8]; exact lg 0 (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lw _ (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lg _ (by omega))) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.ws (E.P.wlo + 0) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0)).cpop.toNat +
      (E.P.ws (E.P.wlo + (E.P.wn - 1)) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1))).cpop.toNat =
      rowCount E.P (st.lab i).toNat := by
    rw [rowCount_ends E.P _ hE]; rfl
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx d2.regs.rcx a4 hK ?_ (by rw [hz2, hz1, hz])
    (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countfast_E

/-- (copy `C`) the row of member `i`. -/
theorem blk_frow_C (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 230 s (Post 234
      { s.regs with rdx := .ofBitVec (G + BitVec.ofNat 64 (8 * (m * v))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      knorm [hr12, hr11, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      kfin

/-- (copy `C`) the count of the row over the two end words. -/
theorem blk_fends_C (s : MachineData) (W R N a b c e : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hr14 : s.regs.r14.toBitVec = N) (hrdx : s.regs.rdx.toBitVec = R)
    (hla : Mem.loadInt s.dmem (W + N * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + N * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W - 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R - 8#64) 8 = some (e.toNat : Int)) :
    At 234 s (Post 241
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 ((a &&& b).cpop.toNat + (c &&& e).cpop.toNat)),
          rcx := .ofBitVec (c &&& e).cpop }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr13, hr14]; exact kread hla
    kstep 1
    case hread => tactic => knorm [hrdx, hr14]; exact kread hlb
    kstep 2
    case hread => tactic => knorm [hr13, addr_m8]; exact kread hlc
    kstep 1
    case hread => tactic => knorm [hrdx, addr_m8]; exact kread hle
    kstep 2
    tactic =>
      knorm [ofInt_toNat, add32_cpop2]
      kfin

section countfast_C
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hcell2 hlab

/-- The count of a member over the two end words (mode 1, copy `C`). -/
theorem count_fast_C (hE : Ends E.P) :
    CountBlk E st cell2 r1 z df (fun _ di => di = r1.rdi) 230 241 := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  have hwn2 := hE.1
  intro i cnt d Q a1 a2 a3 a4 X Y hi hK hd hz hdf himg cont
  have hi : i < E.P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hi
  have hv : (st.lab i).toNat < E.P.n := by omega
  have hl : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofNat 32 (st.lab i).toNat).toNat : Int) := by
    have := h.load_int himg 0 (by simp [Ctx.regions]) st.lab rfl i (by simp [Ctx.regions]; omega)
    rw [toNat_ofNat32 _ (by omega)]
    refine this.trans ?_
    congr 1; omega
  have hmv : E.P.m * (st.lab i).toNat < E.P.m * E.P.n := Nat.mul_lt_mul_of_pos_left hv (by omega)
  have hmn' : E.P.m * E.P.n ≤ 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
    rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
  refine At.seq (blk_frow_C d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
    E.P.m (by omega) (by omega) (by omega) (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12)
    (by rw [hd]; exact hr11) hl) ?_
  intro d1 hr1' hz1 hm1 hdf1
  have lw : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 = some ((E.P.ws (E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_ws _ _ _ _ hq (by omega)]
    exact h.load_ws himg _ (by omega)
  have lg : ∀ q < E.P.wn, Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
      BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) + (BitVec.ofNat 64 q - BitVec.ofNat 64 E.P.wn) * 8#64) 8 =
      some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + q)).toNat : Int) := by
    intro q hq
    rw [addr_row _ _ _ _ _ hq (by omega) (by omega), Nat.mul_comm E.P.m]
    exact h.load_g himg _ (by omega)
  refine At.seq (blk_fends_C d1 (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) _ (-BitVec.ofNat 64 E.P.wn)
    (E.P.ws (E.P.wlo + 0)) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0))
    (E.P.ws (E.P.wlo + (E.P.wn - 1))) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1)))
    (by rw [hr1', hd]; exact hr13) (by rw [hr1', hd]; exact hr14) (by rw [hr1'])
    (by rw [hm1, negN8]; exact lw 0 (by omega)) (by rw [hm1, negN8]; exact lg 0 (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lw _ (by omega))
    (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lg _ (by omega))) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hce : (E.P.ws (E.P.wlo + 0) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0)).cpop.toNat +
      (E.P.ws (E.P.wlo + (E.P.wn - 1)) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1))).cpop.toNat =
      rowCount E.P (st.lab i).toNat := by
    rw [rowCount_ends E.P _ hE]; rfl
  rw [hce] at hr2
  refine cont d2 d2.regs.rdx d2.regs.rcx a4 hK ?_ (by rw [hz2, hz1, hz])
    (by rw [hdf2, hdf1, hdf]) (by rw [hm2, hm1])
  rw [hr2, hr1', hd]

end countfast_C

section fast
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr13 : r1.r13.toBitVec = E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
  (hr14 : r1.r14.toBitVec = -BitVec.ofNat 64 E.P.wn) (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hr11 hr13 hr14 hrbx hr9 hcell2 hlab

/-- Mode 1's count loop (`.LFast`, instructions 161-216), from the first member. -/
theorem loop_fast (hE : Ends E.P) (cell1 : Nat) (res : (Nat → Int) × Nat × Nat) (Y : UInt64)
    (contS : SameCont E st cell2 r1 z df Q (fun _ di => di = r1.rdi) 214 res Y)
    (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1
      { z with zmm14 := vx r1.rdi.toBitVec } df Q (fun _ di => di = r1.rdi) res)
    (cnt : Nat → Int) (d : MachineData) (a1 a2 a3 X : UInt64) (hc : cell1 < cell2)
    (hres : members E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0 = res) (hmax : res.2.2 ≤ E.P.n + 1)
    (hd : d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := r1.rdi, rbp := X, rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 cell1) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with count := cnt } d.dmem) : At 183 d Q :=
  loop_first h st cell2 r1 z { z with zmm14 := vx r1.rdi.toBitVec }
    df Q (fun _ di => di = r1.rdi) Y hrbx hr9 hcell2
    183 194 197 208 211 214 214 226 242 230 241 250
    (count_fast_F h st cell2 r1 z df hr10 hr12 hr11 hr13 hr14 hcell2 hlab hE)
    (count_fast_E h st cell2 r1 z df hr10 hr12 hr11 hr13 hr14 hcell2 hlab hE)
    (count_fast_C h st cell2 r1
      { z with zmm14 := vx r1.rdi.toBitVec } df hr10 hr12 hr11 hr13 hr14 hcell2 hlab hE)
    blk_ft_fast blk_et_fast blk_ei_fast (At.here 214)
    (fun s lo _ _ _ _ _ hlo hK hs hz => blk_d_fast s lo hlo z
      r1.rdi.toBitVec (by rw [hs]) hz (by rw [hs, hK]))
    blk_cs_fast blk_m_fast blk_jx_fast
    cell1 res contS contX cnt d a1 a2 a3 r1.rdi X hc rfl hres hmax hd hz hdf himg

end fast

end NautyVerified.Hybrid.CellsAsm
