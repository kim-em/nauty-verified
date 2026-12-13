import CellsLoopA

/-!
# The ends fast path of the member loop

At entry (`.Lscan`, instructions 231-249) the routine decides the ends flag once: it
is 1 if the window has at least two words and its interior words are zero
(`Ends`), else 0, and it is kept in `xmm15`. With the flag set, each count is the
sum over the two end words of the window (`.Lfast`, instructions 255-274). That is
the model's `rowCount` by `rowCount_ends`. `.Lpick` (256-260) selects the member
loop per cell; `members_any` runs either one to the end of the member loop.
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

/-- The value the routine keeps in `xmm15`. -/
def endsFlag (P : Par) : Nat := if Ends P then 1 else 0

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

theorem endsFlag_lt (P : Par) : endsFlag P < 2 := by unfold endsFlag; split <;> omega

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
/-- Instructions 232-235: `prev = 0`, `flag = 0`; is `wn < 2`? -/
theorem blk_scan (s : MachineData) (wn : Nat) (hwn : wn < 2 ^ 31)
    (hr14 : s.regs.r14.toBitVec = -BitVec.ofNat 64 wn) :
    At 231 s (Post (if wn < 2 then 247 else 236) { s.regs with rax := .ofBitVec 0#64 }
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

/-- Instruction 236: `k = 1 - wn`, the offset of word `wlo + 1` from the end of the window. -/
theorem blk_k (s : MachineData) :
    At 236 s (Post 237 { s.regs with rcx := .ofBitVec (s.regs.r14.toBitVec + 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [i64_1]
      kfin

/-- Instructions 238-239: is word `k` the last one? -/
theorem blk_icmp (s : MachineData) (k wn : Nat) (hk : k < wn) (hwn : wn < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k - BitVec.ofNat 64 wn) :
    At 237 s (Post (if wn ≤ k + 1 then 245 else 240) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 240-242: load word `k`; leave if it is not zero. -/
theorem blk_iload (s : MachineData) (W x w : BitVec 64) (hr13 : s.regs.r13.toBitVec = W)
    (hrcx : s.regs.rcx.toBitVec = x) (hlw : Mem.loadInt s.dmem (W + x * 8#64) 8 = some (w.toNat : Int)) :
    At 240 s (Post (if w = 0#64 then 243 else 247) { s.regs with rdx := .ofBitVec w } s.zmms s.dmem s.df) := by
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

/-- Instructions 243-244: next word. -/
theorem blk_inc (s : MachineData) :
    At 243 s (Post 237 { s.regs with rcx := .ofBitVec (s.regs.rcx.toBitVec + 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 246: `flag = 1`. -/
theorem blk_set (s : MachineData) :
    At 245 s (Post 247 { s.regs with rax := .ofBitVec 1#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instructions 248-249: keep the flag in `xmm15`; to the cell loop. -/
theorem blk_flag (s : MachineData) :
    At 247 s (Post 24 s.regs { s.zmms with zmm15 := vx s.regs.rax.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 251-254: park `cell1`; select the member loop by the flag. -/
theorem blk_pick (s : MachineData) (f : Nat) (hf : f < 2) (hz15 : s.zmms.zmm15 = vx (BitVec.ofNat 64 f)) :
    At 250 s (Post (if f = 0 then 46 else 255) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 f) }
      { s.zmms with zmm7 := vx s.regs.r8.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hz15, vx_low, BitVec.and_self]
      obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
      · simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [show (BitVec.ofNat 64 1 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte,
          Kraken.Effects.All, show (1 = 0) = False by decide]
        kfin

/-- Instructions 256-258: the row of member `i`. -/
theorem blk_frow (s : MachineData) (lab G : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hmv : 8 * (m * v) < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 255 s (Post 259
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

/-- Instructions 259-265: the count of the row over the two end words. -/
theorem blk_fends (s : MachineData) (W R N a b c e : BitVec 64)
    (hr13 : s.regs.r13.toBitVec = W) (hr14 : s.regs.r14.toBitVec = N) (hrdx : s.regs.rdx.toBitVec = R)
    (hla : Mem.loadInt s.dmem (W + N * 8#64) 8 = some (a.toNat : Int))
    (hlb : Mem.loadInt s.dmem (R + N * 8#64) 8 = some (b.toNat : Int))
    (hlc : Mem.loadInt s.dmem (W - 8#64) 8 = some (c.toNat : Int))
    (hle : Mem.loadInt s.dmem (R - 8#64) 8 = some (e.toNat : Int)) :
    At 259 s (Post 266
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 ((a &&& b).cpop.toNat + (c &&& e).cpop.toNat)),
          rdi := .ofBitVec (c &&& e).cpop }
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

omit [Kraken.WellFormedLayout cells] in
private theorem succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

omit [Kraken.WellFormedLayout cells] in
private theorem succ64'' (i : Nat) (h : i < 2 ^ 64) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat + 1) = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout cells] in
private theorem min_sel (lo cn : Nat) (hlo : lo < 2 ^ 32) (hcn : cn < 2 ^ 32) :
    BitVec.setWidth 64 (if decide (cn < lo) = true then BitVec.ofNat 32 cn else BitVec.ofNat 32 lo) =
      BitVec.ofNat 64 (min lo cn) := by
  by_cases h : cn < lo
  · simp only [h, decide_true, ↓reduceIte, setWidth_ofNat' cn hcn, Nat.min_eq_right (Nat.le_of_lt h)]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, setWidth_ofNat' lo hlo,
      Nat.min_eq_left (Nat.le_of_not_lt h)]

omit [Kraken.WellFormedLayout cells] in
private theorem max_sel (hi cn : Nat) (hhi : hi < 2 ^ 32) (hcn : cn < 2 ^ 32) :
    BitVec.setWidth 64 (if decide (hi < cn) = true then BitVec.ofNat 32 cn else BitVec.ofNat 32 hi) =
      BitVec.ofNat 64 (max hi cn) := by
  by_cases h : hi < cn
  · simp only [h, decide_true, ↓reduceIte, setWidth_ofNat' cn hcn, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, setWidth_ofNat' hi hhi,
      Nat.max_eq_left (Nat.le_of_not_lt h)]

/-- Instructions 266-273: store `count[i]`, update `bmin`/`bmax`, next member (as `blk_cnt`). -/
theorem blk_fcnt (s : MachineData) (C : BitVec 64) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 266 s (Post (if i + 1 ≤ j then 255 else 274)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hr8]; exact hm
    kstep 7
    tactic =>
      knorm [hrbx, hr8, hrax, hrbp, hrsi, hr9, setWidth_ofNat cn (by omega), setWidth_ofNat lo (by omega),
        setWidth_ofNat hi (by omega), succ64, succ64'' i (by omega)]
      rw [g32' _ _ _ _ rfl rfl, l32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hcn, toInt_ofNat32 _ hlo, toInt_ofNat32 _ hhi]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ hi1, toInt_ofNat64 _ hj]
      simp only [Int.ofNat_lt]
      rw [min_sel lo cn (by omega) (by omega), max_sel hi cn (by omega) (by omega)]
      by_cases h : i + 1 ≤ j
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 274: back to the end of the member loop (`.Lcounted`, instruction 67). -/
theorem blk_fexit (s : MachineData) : At 274 s (Post 67 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The scan for the flag -/

theorem loop_scan (P : Par) (W : BitVec 64) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (Q : MachineState → Prop) (hwn2 : 2 ≤ P.wn) (hwn : P.wn < 2 ^ 31)
    (hlw : ∀ k < P.wn, Mem.loadInt m (W + (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) * 8#64) 8 =
      some ((P.ws (P.wlo + k)).toNat : Int))
    (hr13 : r0.r13.toBitVec = W)
    (cont : ∀ (d : MachineData) (a b : UInt64),
      d.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 (endsFlag P)), rcx := a, rdx := b } →
      d.zmms = z → d.dmem = m → d.df = df → At 247 d Q) :
    ∀ (t k : Nat) (d : MachineData) (b : UInt64), k + t = P.wn - 1 → 1 ≤ k →
      (∀ j, 0 < j → j < k → P.ws (P.wlo + j) = 0) →
      d.regs = { r0 with
        rax := .ofBitVec 0#64, rcx := .ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn), rdx := b } →
      d.zmms = z → d.dmem = m → d.df = df → At 237 d Q := by
  intro t
  induction t with
  | zero =>
    intro k d b hk _ hz0 hd hz hm hdf
    refine At.seq (blk_icmp d k P.wn (by omega) hwn (by rw [hd])) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    refine At.seq (blk_set d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hE : Ends P := ⟨hwn2, fun j _ h0 h1 => hz0 j h0 (by omega)⟩
    refine cont d2 (.ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn)) b ?_ (by rw [hz2, hz1, hz])
      (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
    rw [hr2, hr1, hd]
    simp only [endsFlag, if_pos hE]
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
      refine cont d2 (.ofBitVec (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn)) (.ofBitVec (P.ws (P.wlo + k))) ?_
        (by rw [hz2, hz1, hz]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
      rw [hr2, hr1, hd]
      simp only [endsFlag, if_neg hE]

/-- Instructions 231-249, from the jump at entry: decide the flag, keep it in `xmm15`
    with `prev = cell1` in `xmm13`, and continue at the cell-loop head. -/
theorem scan_entry (P : Par) (W : BitVec 64) (r0 : Reg64s) (z : RegZmms) (m : DataMem) (df : Bool)
    (Q : MachineState → Prop) (hwn0 : 0 < P.wn) (hwn : P.wn < 2 ^ 31)
    (hlw : ∀ k < P.wn, Mem.loadInt m (W + (BitVec.ofNat 64 k - BitVec.ofNat 64 P.wn) * 8#64) 8 =
      some ((P.ws (P.wlo + k)).toNat : Int))
    (hr13 : r0.r13.toBitVec = W) (hr14 : r0.r14.toBitVec = -BitVec.ofNat 64 P.wn)
    (cont : ∀ (d : MachineData) (a b c : UInt64),
      d.regs = { r0 with rax := a, rcx := b, rdx := c } →
      d.zmms = { z with zmm13 := vx r0.r8.toBitVec, zmm15 := vx (BitVec.ofNat 64 (endsFlag P)) } →
      d.dmem = m → d.df = df → At 24 d Q)
    (d : MachineData) (hd : d.regs = r0) (hz : d.zmms = z) (hm : d.dmem = m) (hdf : d.df = df) :
    At 231 d Q := by
  refine At.seq (blk_scan d P.wn hwn (by rw [hd]; exact hr14)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have fin : ∀ (d2 : MachineData) (a b : UInt64),
      d2.regs = { r0 with rax := .ofBitVec (BitVec.ofNat 64 (endsFlag P)), rcx := a, rdx := b } →
      d2.zmms = { z with zmm13 := vx r0.r8.toBitVec } → d2.dmem = m → d2.df = df → At 247 d2 Q := by
    intro d2 a b hr2 hz2 hm2 hdf2
    refine At.seq (blk_flag d2) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine cont d3 _ a b (by rw [hr3, hr2]) ?_ (by rw [hm3, hm2]) (by rw [hdf3, hdf2])
    rw [hz3, hz2, hr2]
  by_cases h2 : P.wn < 2
  · rw [if_pos h2]
    have hE : ¬ Ends P := fun hE => by have := hE.1; omega
    refine fin d1 r0.rcx r0.rdx ?_ (by rw [hz1, hz, hd]) (by rw [hm1, hm]) (by rw [hdf1, hdf])
    rw [hr1, hd]
    simp only [endsFlag, if_neg hE]
  · rw [if_neg h2]
    refine At.seq (blk_k d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine loop_scan P W r0 { z with zmm13 := vx r0.r8.toBitVec } m df Q (by omega) hwn hlw hr13 fin
      (P.wn - 2) 1 d2 r0.rdx (by omega) (Nat.le_refl _) (fun j h0 h1 => by omega) ?_
      (by rw [hz2, hz1, hz, hd]) (by rw [hm2, hm1, hm]) (by rw [hdf2, hdf1, hdf])
    rw [hr2, hr1, hd]
    simp only [UInt64.toBitVec_ofBitVec]
    congr 2
    rw [hr14]; bv_omega

/-! ## The member loop on the two end words -/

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

/-- Instructions 255-274, as `loop_member` when the flag is set. -/
theorem loop_fast (hE : Ends E.P) (res : (Nat → Int) × Nat × Nat)
    (cont : ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64),
      d.regs = { r1 with
        rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
        rsi := .ofBitVec (BitVec.ofNat 64 res.2.2), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At 67 d Q) :
    ∀ (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ E.P.n + 1 → mx ≤ 64 * E.P.wn →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem → At 255 d Q := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hwn0 := h.wn_pos
  have hnle := h.n_le
  have hmlt := h.m_lt
  have hwn2 := hE.1
  intro k
  induction k with
  | zero => intro i cnt mn mx d a1 a2 a3 a4 _ hk; omega
  | succ k ih =>
    intro i cnt mn mx d a1 a2 a3 a4 hk _ hmn hmx hres hd hz hdf himg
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
    refine At.seq (blk_frow d E.lab (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) i (st.lab i).toNat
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
    refine At.seq (blk_fends d1 (E.ws + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn))) _ (-BitVec.ofNat 64 E.P.wn)
      (E.P.ws (E.P.wlo + 0)) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0))
      (E.P.ws (E.P.wlo + (E.P.wn - 1))) (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1)))
      (by rw [hr1', hd]; exact hr13) (by rw [hr1', hd]; exact hr14) (by rw [hr1'])
      (by rw [hm1, negN8]; exact lw 0 (by omega)) (by rw [hm1, negN8]; exact lg 0 (by omega))
      (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lw _ (by omega))
      (by rw [hm1, sub8 _ _ hwn0 (by omega)]; exact lg _ (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hrc := rowCount_le E.P (st.lab i).toNat
    have hce : (E.P.ws (E.P.wlo + 0) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + 0)).cpop.toNat +
        (E.P.ws (E.P.wlo + (E.P.wn - 1)) &&& E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo + (E.P.wn - 1))).cpop.toNat =
        rowCount E.P (st.lab i).toNat := by
      rw [rowCount_ends E.P _ hE]; rfl
    rw [hce] at hr2
    have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
    have hmapped : (Mem.loadInt d2.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4).isSome := by
      rw [hm2, hm1, hl3]; rfl
    refine At.seq (blk_fcnt d2 E.count (rowCount E.P (st.lab i).toNat) i mn mx cell2 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [hr2]) (by rw [hr2, hr1', hd]; exact hrbx) (by rw [hr2, hr1', hd])
      (by rw [hr2, hr1', hd]) (by rw [hr2, hr1', hd]) (by rw [hr2, hr1', hd]; exact hr9) hmapped) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have himg3 : E.Img { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } d3.dmem := by
      have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
        (rowCount E.P (st.lab i).toNat : Int) { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } rfl
      rw [BitVec.ofInt_natCast] at this
      rw [hm3, hm2, hm1]
      exact this
    have hres' : members E.P st.lab k (i + 1) (upd cnt i (rowCount E.P (st.lab i).toNat))
        (min mn (rowCount E.P (st.lab i).toNat)) (max mx (rowCount E.P (st.lab i).toNat)) = res := hres
    by_cases hc : i + 1 ≤ cell2
    · rw [if_pos hc]
      exact ih (i + 1) _ _ _ d3 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
          BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) a2
        (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) d2.regs.rdi (by omega) (by omega) (by omega)
        (by omega) hres' (by rw [hr3, hr2, hr1', hd]) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf])
        himg3
    · rw [if_neg hc]
      have hk0 : k = 0 := by omega
      subst hk0
      have hi2 : i + 1 = cell2 + 1 := by omega
      subst hres'
      refine At.seq (blk_fexit d3) ?_
      intro d4 hr4 hz4 hm4 hdf4
      refine cont d4 (.ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
          BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)))) a2
        (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) d2.regs.rdi ?_ (by rw [hz4, hz3, hz2, hz1, hz])
        (by rw [hdf4, hdf3, hdf2, hdf1, hdf]) (by rw [hm4]; exact himg3)
      rw [hr4, hr3, hr2, hr1', hd, hi2]
      rfl

end fast

end NautyVerified.Hybrid.CellsAsm
