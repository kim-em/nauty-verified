import CellsEnds

/-!
# The pair and one-word member loops

In the pair mode (`Pair`, mode 2) the window holds two vertices `v1 < v2`, and `r11`, `r13`
point at their rows. With the graph symmetric (`Sym`), member `u` meets the window in bit `u`
of those rows (`rowCount_pair_sym`): `.Lpair` (instructions 324-343) adds the sign bits of
`row[u >> 6] << (u & 63)`. In the one-word mode (`wn = 1`, mode 3) `r13` holds the window word
and `.Lone1` (instructions 344-358) counts `row[wlo] & word` (`rowCount_one`).
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000

variable [Kraken.WellFormedLayout cells]

/-! ## Blocks of the pair loop -/

omit [Kraken.WellFormedLayout cells] in
theorem ushr6_32 (u : Nat) (hu : u < 2 ^ 32) :
    (BitVec.ofNat 32 u).ushiftRight 6 = BitVec.ofNat 32 (u / 64) := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 32 u) >>> 6).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 20000 in
/-- Instructions 324-328: `u = lab[i]`, `w = u >> 6`, the words `row1[w]` and `row2[w]`. -/
theorem blk_pwords (s : MachineData) (lab R1 R2 y1 y2 : BitVec 64) (i u : Nat) (hu : u < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr11 : s.regs.r11.toBitVec = R1) (hr13 : s.regs.r13.toBitVec = R2)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 u).toNat : Int))
    (hl1 : Mem.loadInt s.dmem (R1 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y1.toNat : Int))
    (hl2 : Mem.loadInt s.dmem (R2 + BitVec.ofNat 64 (8 * (u / 64))) 8 = some (y2.toNat : Int)) :
    At 323 s (Post 329
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 u), rdx := .ofBitVec (BitVec.ofNat 64 (u / 64)),
          rax := .ofBitVec y1, rdi := .ofBitVec y2 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      have e : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.ofNat 32 u))))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat' u (by omega), setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      have e2 : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 u)))).ushiftRight 6) = BitVec.ofNat 64 (u / 64) := by
        rw [setWidth_ofNat u (by omega), setWidth_ofNat' u (by omega),
          setWidth_ofNat u (by omega), ushr6_32 u (by omega), setWidth_ofNat' _ (by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, e]; exact kread hl1
        kstep 1
        case hread => tactic => knorm [hr13, e]; exact kread hl2
        kstep 0
        tactic =>
          knorm [e, e2, setWidth_ofNat' u (by omega), ofInt_toNat]
          kfin

omit [Kraken.WellFormedLayout cells] in
theorem cntcl (c : Nat) : (BitVec.setWidth 8 (BitVec.ofNat 64 c)).toNat &&& 63 = c % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 64)]

/-- Instruction 329: `row1[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shla (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrax : s.regs.rax.toBitVec = y) :
    At 329 s (Post 330 { s.regs with rax := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrax, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- Instruction 330: `row2[w] << (u & 63)` by `shl %cl`. -/
theorem blk_shld (s : MachineData) (y : BitVec 64) (p : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p)
    (hrdi : s.regs.rdi.toBitVec = y) :
    At 330 s (Post 331 { s.regs with rdi := .ofBitVec (y <<< (p % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdi, cntcl]
      have hlt : p % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize p % 64 = c at *
      by_cases h0 : c = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
        kfin
      · simp only [show (c == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : c = 1
            · simp only [show (c == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (c == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

omit [Kraken.WellFormedLayout cells] in
theorem add_msb (x y : Bool) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat) + BitVec.setWidth 32 (BitVec.ofNat 64 y.toNat)) =
      BitVec.ofNat 64 (x.toNat + y.toNat) := by
  cases x <;> cases y <;> decide

set_option maxRecDepth 20000 in
/-- Instructions 331-333: the two sign bits, added. -/
theorem blk_pmsb (s : MachineData) (a b : BitVec 64) (hrax : s.regs.rax.toBitVec = a)
    (hrdi : s.regs.rdi.toBitVec = b) :
    At 331 s (Post 334
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (a.msb.toNat + b.msb.toNat)), rdi := .ofBitVec (BitVec.ofNat 64 b.msb.toNat) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        tactic =>
          simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true,
            Kraken.Effects.All]
          intro f3 f4
          sym =>
            kstep 1
            tactic =>
              knorm [hrax, hrdi, shr63, add_msb]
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

/-- Instructions 334-341: store `count[i]`, update `bmin`/`bmax`, next member (as `blk_cnt`). -/
theorem blk_pcnt (s : MachineData) (C : BitVec 64) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 334 s (Post (if i + 1 ≤ j then 323 else 342)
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

/-- Instructions 349-356: store `count[i]`, update `bmin`/`bmax`, next member (as `blk_cnt`). -/
theorem blk_ocnt (s : MachineData) (C : BitVec 64) (cn i lo hi j : Nat) (hcn : cn < 2 ^ 31)
    (hlo : lo < 2 ^ 31) (hhi : hi < 2 ^ 31) (hi1 : i + 1 < 2 ^ 63) (hj : j < 2 ^ 63)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 cn) (hrbx : s.regs.rbx.toBitVec = C)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 hi) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j)
    (hm : (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 349 s (Post (if i + 1 ≤ j then 343 else 357)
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

/-- Instruction 342: back to the end of the member loop (`.Lcounted`, instruction 78). -/
theorem blk_pexit (s : MachineData) : At 342 s (Post 78 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 357: back to the end of the member loop (`.Lcounted`, instruction 78). -/
theorem blk_oexit (s : MachineData) : At 357 s (Post 78 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Blocks of the one-word loop -/

set_option maxRecDepth 20000 in
/-- Instructions 344-346: the word `wlo` of member `i`'s row. -/
theorem blk_orow (s : MachineData) (lab G y : BitVec 64) (i v m : Nat) (hv : v < 2 ^ 31) (hm : m < 2 ^ 32)
    (hr10 : s.regs.r10.toBitVec = lab) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = G)
    (hld : Mem.loadInt s.dmem (lab + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hly : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (m * v)) - 8#64) 8 = some (y.toNat : Int)) :
    At 343 s (Post 347
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (m * v)), rax := .ofBitVec y }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr8]; exact kread hld
    kstep 1
    tactic =>
      knorm [hr10, hr12, BitVec.ofInt_natCast, signExtend_ofNat v hv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11, addr_m8]; exact kread hly
        kstep 0
        tactic =>
          knorm [ofInt_toNat]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 347-348: the count `popcount(row[wlo] & word)`. -/
theorem blk_oand (s : MachineData) (y W : BitVec 64) (hrax : s.regs.rax.toBitVec = y)
    (hr13 : s.regs.r13.toBitVec = W) :
    At 347 s (Post 349 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (y &&& W).cpop.toNat) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr13]
      kfin

/-! ## The loops -/

omit [Kraken.WellFormedLayout cells] in
theorem addr_add8 (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 (8 * x) + BitVec.ofNat 64 (8 * y) = b + BitVec.ofNat 64 (8 * (x + y)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

omit [Kraken.WellFormedLayout cells] in
theorem addr_one (b : BitVec 64) (wlo K : Nat) :
    b + BitVec.ofNat 64 (8 * (wlo + 1)) + BitVec.ofNat 64 (8 * K) - 8#64 = b + BitVec.ofNat 64 (8 * (K + wlo)) := by
  rw [show 8 * (wlo + 1) = 8 * wlo + 8 by omega, BitVec.ofNat_add, show 8 * (K + wlo) = 8 * K + 8 * wlo by omega,
    BitVec.ofNat_add]
  bv_omega

section pair
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab)
  (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hrbx hr9 hcell2 hlab

/-- Instructions 324-343, as `loop_member` in the pair mode. -/
theorem loop_pair (hp : Pair E.P) (hs : Sym E.P)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)))
    (hr13 : r1.r13.toBitVec = E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)))
    (res : (Nat → Int) × Nat × Nat)
    (cont : ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64),
      d.regs = { r1 with
        rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
        rsi := .ofBitVec (BitVec.ofNat 64 res.2.2), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At 78 d Q) :
    ∀ (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ E.P.n + 1 → mx ≤ 64 * E.P.wn →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem → At 323 d Q := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hnle := h.n_le
  have hmlt := h.m_lt
  have h12 := pv1_lt_pv2 E.P hp
  have h2n := hp.2.2.2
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
    generalize hu : (st.lab i).toNat = u at hv hl
    have hw : u / 64 < E.P.m := by omega
    have hrow : ∀ v < E.P.n, v * E.P.m + u / 64 < E.P.m * E.P.n := by
      intro v hv'
      have : v * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
        rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv'
      omega
    have hl1' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv1 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
        some ((E.P.g (pv1 E.P * E.P.m + u / 64)).toNat : Int) := by
      rw [addr_add8]; exact h.load_g himg _ (hrow _ (by omega))
    have hl2' : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (pv2 E.P * E.P.m)) + BitVec.ofNat 64 (8 * (u / 64))) 8 =
        some ((E.P.g (pv2 E.P * E.P.m + u / 64)).toNat : Int) := by
      rw [addr_add8]; exact h.load_g himg _ (hrow _ h2n)
    refine At.seq (blk_pwords d E.lab _ _ _ _ i u (by omega) (by rw [hd]; exact hr10) (by rw [hd])
      (by rw [hd]; exact hr11) (by rw [hd]; exact hr13) hl hl1' hl2') ?_
    intro d1 hr1' hz1 hm1 hdf1
    refine At.seq (blk_shla d1 _ u (by rw [hr1']) (by rw [hr1'])) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_shld d2 _ u (by rw [hr2, hr1']) (by rw [hr2, hr1'])) ?_
    intro d2' hr2' hz2' hm2' hdf2'
    refine At.seq (blk_pmsb d2' _ _ (by rw [hr2', hr2]) (by rw [hr2'])) ?_
    intro d2'' hr2'' hz2'' hm2'' hdf2''
    have hce := (rowCount_pair_sym E.P hp hs u hv).symm
    rw [← hu] at hce
    rw [hu] at hce
    have hrc := rowCount_le E.P u
    have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
    have hmapped : (Mem.loadInt d2''.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4).isSome := by
      rw [hm2'', hm2', hm2, hm1, hl3]; rfl
    have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; omega
    refine At.seq (blk_pcnt d2'' E.count (rowCount E.P u) i mn mx cell2 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by rw [hr2'', hce]) (by rw [hr2'', hr2', hr2, hr1', hd]; exact hrbx)
      (by rw [hr2'', hr2', hr2, hr1', hd]) (by rw [hr2'', hr2', hr2, hr1', hd]) (by rw [hr2'', hr2', hr2, hr1', hd])
      (by rw [hr2'', hr2', hr2, hr1', hd]; exact hr9) hmapped) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have himg3 : E.Img { st with count := upd cnt i (rowCount E.P u) } d3.dmem := by
      have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
        (rowCount E.P u : Int) { st with count := upd cnt i (rowCount E.P u) } rfl
      rw [BitVec.ofInt_natCast] at this
      rw [hm3, hm2'', hm2', hm2, hm1]
      exact this
    have hres' : members E.P st.lab k (i + 1) (upd cnt i (rowCount E.P u))
        (min mn (rowCount E.P u)) (max mx (rowCount E.P u)) = res := by rw [← hu]; exact hres
    by_cases hc : i + 1 ≤ cell2
    · rw [if_pos hc]
      exact ih (i + 1) _ _ _ d3 _ _ _ _ (by omega) (by omega) (by omega)
        (by omega) hres' (by rw [hr3, hr2'', hr2', hr2, hr1', hd]) (by rw [hz3, hz2'', hz2', hz2, hz1, hz])
        (by rw [hdf3, hdf2'', hdf2', hdf2, hdf1, hdf]) himg3
    · rw [if_neg hc]
      have hk0 : k = 0 := by omega
      subst hk0
      have hi2 : i + 1 = cell2 + 1 := by omega
      subst hres'
      refine At.seq (blk_pexit d3) ?_
      intro d4 hr4 hz4 hm4 hdf4
      refine cont d4 d4.regs.rdx d4.regs.rcx d4.regs.rax d4.regs.rdi ?_ (by rw [hz4, hz3, hz2'', hz2', hz2, hz1, hz])
        (by rw [hdf4, hdf3, hdf2'', hdf2', hdf2, hdf1, hdf]) (by rw [hm4]; exact himg3)
      rw [hr4, hr3, hr2'', hr2', hr2, hr1', hd, hi2]
      rfl

end pair

section one
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms)
  (df : Bool) (Q : MachineState → Prop)
  (hr10 : r1.r10.toBitVec = E.lab) (hr12 : r1.r12.toBitVec = BitVec.ofNat 64 E.P.m)
  (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (hlab : ∀ j < E.P.n, 0 ≤ st.lab j ∧ st.lab j < E.P.n)
include h hr10 hr12 hrbx hr9 hcell2 hlab

/-- Instructions 344-358, as `loop_member` in the one-word mode. -/
theorem loop_one (hw1 : E.P.wn = 1)
    (hr11 : r1.r11.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)))
    (hr13 : r1.r13.toBitVec = E.P.ws E.P.wlo)
    (res : (Nat → Int) × Nat × Nat)
    (cont : ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64),
      d.regs = { r1 with
        rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
        rsi := .ofBitVec (BitVec.ofNat 64 res.2.2), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At 78 d Q) :
    ∀ (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ E.P.n + 1 → mx ≤ 64 * E.P.wn →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem → At 343 d Q := by
  have hn31 := h.n_lt
  have hm25 := h.m_lt'
  have hwin := h.window
  have hnle := h.n_le
  have hmlt := h.m_lt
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
    have hrow : (st.lab i).toNat * E.P.m + E.P.m ≤ E.P.m * E.P.n := by
      rw [Nat.mul_comm E.P.m E.P.n, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv
    have hly : Mem.loadInt d.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.wlo + E.P.wn)) +
        BitVec.ofNat 64 (8 * (E.P.m * (st.lab i).toNat)) - 8#64) 8 =
        some ((E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)).toNat : Int) := by
      rw [hw1, addr_one, Nat.mul_comm E.P.m]
      exact h.load_g himg _ (by omega)
    refine At.seq (blk_orow d E.lab _ _ i (st.lab i).toNat E.P.m (by omega) (by omega)
      (by rw [hd]; exact hr10) (by rw [hd]) (by rw [hd]; exact hr12) (by rw [hd]; exact hr11) hl hly) ?_
    intro d1 hr1' hz1 hm1 hdf1
    refine At.seq (blk_oand d1 (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo)) (E.P.ws E.P.wlo) (by rw [hr1'])
      (by rw [hr1', hd]; exact hr13)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hce : (E.P.g ((st.lab i).toNat * E.P.m + E.P.wlo) &&& E.P.ws E.P.wlo).cpop.toNat =
        rowCount E.P (st.lab i).toNat := (rowCount_one E.P _ hw1).symm
    rw [hce] at hr2
    have hrc := rowCount_le E.P (st.lab i).toNat
    have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
    have hmapped : (Mem.loadInt d2.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4).isSome := by
      rw [hm2, hm1, hl3]; rfl
    have hwn : 64 * E.P.wn < 2 ^ 31 := by omega
    refine At.seq (blk_ocnt d2 E.count (rowCount E.P (st.lab i).toNat) i mn mx cell2 (by omega) (by omega)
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
      exact ih (i + 1) _ _ _ d3 _ a2 _ a4 (by omega) (by omega) (by omega)
        (by omega) hres' (by rw [hr3, hr2, hr1', hd]) (by rw [hz3, hz2, hz1, hz]) (by rw [hdf3, hdf2, hdf1, hdf])
        himg3
    · rw [if_neg hc]
      have hk0 : k = 0 := by omega
      subst hk0
      have hi2 : i + 1 = cell2 + 1 := by omega
      subst hres'
      refine At.seq (blk_oexit d3) ?_
      intro d4 hr4 hz4 hm4 hdf4
      refine cont d4 d4.regs.rdx d4.regs.rcx d4.regs.rax d4.regs.rdi ?_ (by rw [hz4, hz3, hz2, hz1, hz])
        (by rw [hdf4, hdf3, hdf2, hdf1, hdf]) (by rw [hm4]; exact himg3)
      rw [hr4, hr3, hr2, hr1', hd, hi2]
      rfl

end one

end NautyVerified.Hybrid.CellsAsm
