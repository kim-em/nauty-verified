import BcBlocksC

/-!
# Blocks of `bestcell_core`: the window path

Instructions 124-224: `EMPTYSET(workset, m)` (`.Lclr`), `ADDELEMENT` of the cell's elements
(`.Lfill`, the mask by `shr %cl`), the window scans `.Llo`/`.Lhi`, the window set-up, the
size count `.Lsize`, the row loop `.Lwv1` with the word loop `.Lword` and the test by
`setne`/`cmove`, the one-word row loop `.Lw1v1`, and `bucket[v2] += c2` with the restores of
`rdi`, `r9` (from `xmm7`) and `r13`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem beq_m1 (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 18446744073709551615#64 == 0#64) = decide (a + 1 = b) := by
  have key : BitVec.ofNat 64 a - BitVec.ofNat 64 b - 18446744073709551615#64 = 0#64 ↔ a + 1 = b := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    · intro e; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  by_cases h : a + 1 = b
  · simp [h, key.mpr h]
  · have : ¬ (BitVec.ofNat 64 a - BitVec.ofNat 64 b - 18446744073709551615#64 = 0#64) := fun e => h (key.mp e)
    simp [h, this]

theorem setcc_eq (C S : BitVec 64) :
    (if (C - S == 0#64) = true then (0 : BitVec 64) else (0#64).replaceLow (BitVec.ofNat 8 (!C == 0#64).toNat)) =
      (if C = 0#64 ∨ C = S then 0#32 else 1#32).setWidth 64 := by
  by_cases hs : C = S
  · subst hs; simp
  · have e : (C - S == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hs
      have := congrArg (· + S) h
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this; exact this
    rw [e]
    by_cases h0 : C = 0#64
    · subst h0; simp; decide
    · have hn : ¬ (C = 0#64 ∨ C = S) := fun h => h.elim h0 hs
      rw [beq_eq_false_iff_ne.mpr h0, if_neg hn]; rfl

variable [Kraken.WellFormedLayout bc]

/-- Instructions 125-128 (`.Lwin`): park `nnt` in `xmm7`, `r9d = level`, `rsi = workset`, `i = 0`. -/
theorem blk_win (s : MachineData) (A WS : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (WS.toNat : Int)) :
    At 124 s (Post 129
      { s.regs with
          r9 := .ofBitVec (s.regs.rcx.toBitVec.setWidth 32 |>.setWidth 64), rsi := .ofBitVec WS,
          r11 := .ofBitVec 0 }
      { s.zmms with zmm7 := vx s.regs.r9.toBitVec } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    case hread => tactic => knorm [hA]; exact kread h32
    kstep 1
    tactic =>
      knorm [ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 130-133 (`.Lclr`): `workset[i] = 0`, `++i`; continue if `i < m`. -/
theorem blk_clr (s : MachineData) (WS : BitVec 64) (i t : Nat) (hi : i + 1 < 2 ^ 62) (ht : t < 2 ^ 62)
    (hrsi : s.regs.rsi.toBitVec = WS) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t)
    (hm : (Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * i)) 8).isSome) :
    At 129 s (Post (if i + 1 < t then 129 else 134) { s.regs with r11 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (WS + BitVec.ofNat 64 (8 * i)) 8 0) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hr11]; exact hm
    kstep 3
    tactic =>
      knorm [hrsi, hr11, hr12, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < t
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 134-135: `r15 = lab`, `r11 = NV_BIT(0)`. -/
theorem blk_fill0 (s : MachineData) (A LAB : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int)) :
    At 134 s (Post 136 { s.regs with r15 := .ofBitVec LAB, r11 := .ofBitVec 9223372036854775808#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    tactic =>
      knorm [ofInt_toNat]
      kfin

/-- Instructions 137-138: `rbx = lab[j]`, `ecx = lab[j]`. -/
theorem blk_fillA (s : MachineData) (LAB : BitVec 64) (j a : Nat) (ha : a < 2 ^ 31)
    (hr15 : s.regs.r15.toBitVec = LAB) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hla : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * j)) 4 = some ((BitVec.ofNat 32 a).toNat : Int)) :
    At 136 s (Post 139 { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 a), rcx := .ofBitVec (BitVec.ofNat 64 a) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr15, hrax]; exact kread hla
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat a ha, sw_ofNat, setWidth_ofNat' a (by omega)]
      kfin

/-- Instructions 139-140: `rbp = NV_BIT(lab[j])`, by `shr %cl`. -/
theorem blk_shrF (s : MachineData) (a : Nat) (ha : a < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = 9223372036854775808#64) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 a) :
    At 139 s (Post 141 { s.regs with rbp := .ofBitVec (bit a) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr11, hrcx, sw_ofNat, setWidth_ofNat' a (by omega), cnt6' a]
      have hlt : a % 64 < 64 := Nat.mod_lt _ (by decide)
      by_cases h0 : a % 64 = 0
      · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
        rw [← bit_eq0' a h0]
        kfin
      · simp only [show (a % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : a % 64 = 1
            · simp only [show (a % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin
            · simp only [show (a % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic =>
                  knorm [← bit_eq' a]
                  kfin

/-- Instructions 141-145: `workset[SETWD(a)] |= NV_BIT(a)`, `++j`; continue while `ptn[j - 1] > level`. -/
theorem blk_fillB (s : MachineData) (WS PT B : BitVec 64) (lv x : BitVec 32) (w : BitVec 64) (j a : Nat)
    (ha : a < 2 ^ 31) (hj : j + 1 < 2 ^ 62)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 a) (hrbp : s.regs.rbp.toBitVec = B)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec = PT) (hr9 : s.regs.r9.toBitVec = lv.setWidth 64)
    (hw : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * (a / 64))) 8 = some (w.toNat : Int))
    (hp : Mem.loadInt (Mem.storeInt s.dmem (WS + BitVec.ofNat 64 (8 * (a / 64))) 8 (w ||| B).toInt)
      (PT + BitVec.ofNat 64 (4 * j)) 4 = some (x.toNat : Int)) :
    At 141 s (Post (if lv.toInt < x.toInt then 136 else 146)
      { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (a / 64)), rax := .ofBitVec (BitVec.ofNat 64 (j + 1)) }
      s.zmms (Mem.storeInt s.dmem (WS + BitVec.ofNat 64 (8 * (a / 64))) 8 (w ||| B).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]; rfl
  have ea : PT + BitVec.ofNat 64 (4 * (j + 1)) + BitVec.ofInt 64 (-4 : Int64).toInt = PT + BitVec.ofNat 64 (4 * j) := by
    rw [show BitVec.ofInt 64 (-4 : Int64).toInt = -4#64 by decide, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 1) + -4#64 = 0#64 by decide, BitVec.add_zero]
  sym =>
    kstep 1
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intro f1 f2
      sym =>
        kstep 1
        case hread => tactic => knorm [hrbx, hrsi, ushr6 a (by omega)]; exact kread hw
        kstep 0
        case mapped => tactic => knorm [hrbx, hrsi, ushr6 a (by omega)]; rw [hw]; rfl
        kstep 2
        case hread => tactic =>
          knorm [hrax, hrdx, hrbx, hrsi, hrbp, ushr6 a (by omega), e, e', ea]
          exact kread hp
        kstep 0
        tactic =>
          khide hS
          sym =>
            kstep 1
            tactic =>
              rw [← hS]
              knorm [hrbx, hrsi, hrbp, hr9, ushr6 a (by omega), e, e', ofInt_toNat32, sw32_64']
              rw [g32' _ _ _ _ rfl rfl]
              by_cases h : lv.toInt < x.toInt
              · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
                kfin

/-- Instruction 146: `wlo = 0`. -/
theorem blk_lo0 (s : MachineData) :
    At 146 s (Post 147 { s.regs with rbx := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 148-150 (`.Llo`): leave if `workset[wlo] ≠ 0`. -/
theorem blk_lo (s : MachineData) (WS x : BitVec 64) (i : Nat)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i)
    (hw : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * i)) 8 = some (x.toNat : Int)) :
    At 147 s (Post (if x = 0#64 then 151 else 153) { s.regs with rax := .ofBitVec x } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrbx]; exact kread hw
    kstep 2
    tactic =>
      knorm [ofInt_toNat, BitVec.and_self]
      by_cases h : x = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 151-152: `++wlo`, back to `.Llo`. -/
theorem blk_lonext (s : MachineData) :
    At 151 s (Post 147 { s.regs with rbx := .ofBitVec (s.regs.rbx.toBitVec + 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instruction 154: `wn = m`. -/
theorem blk_hi0 (s : MachineData) :
    At 153 s (Post 155 { s.regs with rbp := s.regs.r12 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 156-158 (`.Lhi`): leave if `workset[wn - 1] ≠ 0`. -/
theorem blk_hi (s : MachineData) (WS x : BitVec 64) (j : Nat) (hj : 1 ≤ j)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 j)
    (hw : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * (j - 1))) 8 = some (x.toNat : Int)) :
    At 155 s (Post (if x = 0#64 then 159 else 161) { s.regs with rax := .ofBitVec x } s.zmms s.dmem s.df) := by
  unfold At
  have ea : WS + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 (-8 : Int64).toInt = WS + BitVec.ofNat 64 (8 * (j - 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show BitVec.ofInt 64 (-8 : Int64).toInt = -8#64 by decide, Nat.add_sub_cancel, Nat.mul_add, BitVec.ofNat_add,
      BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 (8 * 1) + -8#64 = 0#64 by decide, BitVec.add_zero]
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrbp, ea]; exact kread hw
    kstep 2
    tactic =>
      knorm [ofInt_toNat, BitVec.and_self]
      by_cases h : x = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 159-160: `--wn`, back to `.Lhi`. -/
theorem blk_hinext (s : MachineData) :
    At 159 s (Post 155 { s.regs with rbp := .ofBitVec (s.regs.rbp.toBitVec - 1#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 162-170 (`.Lwindow`): `rsi = workset + wn`, `r11 = g + wn`, `rbx = wlo - wn`,
    `c2 = 0`, `k = -v2`, `r13 = 0`; the one-word path if `wn = wlo + 1`. -/
theorem blk_window (s : MachineData) (WS G : BitVec 64) (wlo wn v : Nat) (hlo : wlo < 2 ^ 62) (hn : wn < 2 ^ 62)
    (hrsi : s.regs.rsi.toBitVec = WS) (hr13 : s.regs.r13.toBitVec = G)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 wlo) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 wn)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 v) :
    At 161 s (Post (if wlo + 1 = wn then 202 else 171)
      { s.regs with
          rsi := .ofBitVec (WS + BitVec.ofNat 64 (8 * wn)), r11 := .ofBitVec (G + BitVec.ofNat 64 (8 * wn)),
          rbx := .ofBitVec (BitVec.ofNat 64 wlo - BitVec.ofNat 64 wn), r15 := .ofBitVec 0,
          rcx := .ofBitVec (-BitVec.ofNat 64 v), r13 := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 9
    tactic =>
      knorm [hrsi, hr13, hrbx, hrbp, hr8, BitVec.xor_self, BitVec.setWidth_zero]
      rw [beq_m1 wlo wn hlo hn]
      by_cases h : wlo + 1 = wn
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 171-172: `j = wlo - wn`, `size = 0`. -/
theorem blk_w2 (s : MachineData) :
    At 171 s (Post 173 { s.regs with r9 := s.regs.rbx, rbp := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 174-178 (`.Lsize`): `size += popcount(workset[wn + j])`, `++j`; continue while `j ≠ 0`. -/
theorem blk_size (s : MachineData) (WSN J S x : BitVec 64)
    (hrsi : s.regs.rsi.toBitVec = WSN) (hr9 : s.regs.r9.toBitVec = J) (hrbp : s.regs.rbp.toBitVec = S)
    (hw : Mem.loadInt s.dmem (WSN + J * 8#64) 8 = some (x.toNat : Int)) :
    At 173 s (Post (if J + 1 = 0#64 then 179 else 173)
      { s.regs with rax := .ofBitVec x.cpop, rbp := .ofBitVec (S + x.cpop), r9 := .ofBitVec (J + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr9]; exact kread hw
    kstep 4
    tactic =>
      knorm [ofInt_toNat, hrbp, hr9]
      by_cases h : J + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 180-184: the row `r = workperm[nnt + v1]` (at `r10 + 4k`), `rax = g + wn + r * m`,
    `j = wlo - wn`, `cnt = 0`. -/
theorem blk_row (s : MachineData) (R10 K GN JB : BitVec 64) (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m) (hr11 : s.regs.r11.toBitVec = GN)
    (hrbx : s.regs.rbx.toBitVec = JB)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int)) :
    At 179 s (Post 185
      { s.regs with
          rax := .ofBitVec (GN + BitVec.ofNat 64 (8 * (r * m))), r9 := .ofBitVec JB, rdx := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  have hmr : BitVec.ofNat 64 ((BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 r).toNat) =
      BitVec.ofNat 64 (r * m) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrcx]; exact kread hx
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat r hr, hr12, hmr]
      sym =>
        kstep 3
        tactic =>
          knorm [hr11, hrbx, BitVec.xor_self, BitVec.setWidth_zero]
          kfin

/-- Instructions 186-191 (`.Lword`): `cnt += popcount(workset[wn + j] & row[wn + j])`, `++j`;
    continue while `j ≠ 0`. -/
theorem blk_word (s : MachineData) (WSN RW J C x y : BitVec 64)
    (hrsi : s.regs.rsi.toBitVec = WSN) (hrax : s.regs.rax.toBitVec = RW) (hr9 : s.regs.r9.toBitVec = J)
    (hrdx : s.regs.rdx.toBitVec = C)
    (hx : Mem.loadInt s.dmem (WSN + J * 8#64) 8 = some (x.toNat : Int))
    (hy : Mem.loadInt s.dmem (RW + J * 8#64) 8 = some (y.toNat : Int)) :
    At 185 s (Post (if J + 1 = 0#64 then 192 else 185)
      { s.regs with rdi := .ofBitVec (x &&& y).cpop, rdx := .ofBitVec (C + (x &&& y).cpop), r9 := .ofBitVec (J + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr9]; exact kread hx
    kstep 1
    case hread => tactic => knorm [hrax, hr9]; exact kread hy
    kstep 4
    tactic =>
      knorm [ofInt_toNat, hrdx, hr9]
      by_cases h : J + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 192-200: `d = cnt != 0 && cnt != size` (by `setne`, `cmove`), `bucket[v1] += d`,
    `c2 += d`, `++k`; continue while `k ≠ 0`. -/
theorem blk_wtest (s : MachineData) (R14 K C S : BitVec 64) (y : BitVec 32)
    (hrdx : s.regs.rdx.toBitVec = C) (hrbp : s.regs.rbp.toBitVec = S) (hr13 : s.regs.r13.toBitVec = 0)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    let d : BitVec 32 := if C = 0#64 ∨ C = S then 0#32 else 1#32
    At 192 s (Post (if K + 1 = 0#64 then 201 else 179)
      { s.regs with
          rax := .ofBitVec (d.setWidth 64), rcx := .ofBitVec (K + 1),
          r15 := .ofBitVec ((d + s.regs.r15.toBitVec.setWidth 32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (d + y).toInt) s.df) := by
  intro d
  unfold At
  sym =>
    kstep 5
    tactic =>
      knorm [hrdx, hrbp, hr13, BitVec.xor_self, BitVec.setWidth_zero, BitVec.and_self]
      simp only [setcc_eq]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr14, hrcx]; exact kread hy
        kstep 0
        case mapped => tactic => knorm [hr14, hrcx]; rw [hy]; rfl
        kstep 3
        tactic =>
          knorm [hrcx, hr14, sw32_64']
          by_cases h : K + 1 = 0#64
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instruction 201: `jmp .Lwdone`. -/
theorem blk_j201 (s : MachineData) : At 201 s (Post 219 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 203-204 (`.Lw1`, `wn = wlo + 1`): `rsi = w = workset[wlo]`, `r11 = g + wlo`. -/
theorem blk_w1 (s : MachineData) (WS G x : BitVec 64) (wlo : Nat)
    (hrsi : s.regs.rsi.toBitVec = WS + BitVec.ofNat 64 (8 * (wlo + 1)))
    (hr11 : s.regs.r11.toBitVec = G + BitVec.ofNat 64 (8 * (wlo + 1)))
    (hw : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * wlo)) 8 = some (x.toNat : Int)) :
    At 202 s (Post 205 { s.regs with rsi := .ofBitVec x, r11 := .ofBitVec (G + BitVec.ofNat 64 (8 * wlo)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have ea : ∀ B : BitVec 64, B + BitVec.ofNat 64 (8 * (wlo + 1)) + BitVec.ofInt 64 (-8 : Int64).toInt =
      B + BitVec.ofNat 64 (8 * wlo) := by
    intro B
    rw [show BitVec.ofInt 64 (-8 : Int64).toInt = -8#64 by decide, Nat.mul_add, BitVec.ofNat_add,
      BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 (8 * 1) + -8#64 = 0#64 by decide, BitVec.add_zero]
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, ea]; exact kread hw
    kstep 1
    tactic =>
      knorm [ofInt_toNat, hr11, ea]
      kfin

/-- Instructions 206-218 (`.Lw1v1`): the row `r`, `s1 = row[wlo] & w`, `d = s1 != 0 && s1 != w`,
    `bucket[v1] += d`, `c2 += d`, `++k`; continue while `k ≠ 0`. -/
theorem blk_w1v1 (s : MachineData) (R10 R14 GW W K g : BitVec 64) (y : BitVec 32) (r m : Nat)
    (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hr11 : s.regs.r11.toBitVec = GW) (hrsi : s.regs.rsi.toBitVec = W) (hr13 : s.regs.r13.toBitVec = 0)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hg : Mem.loadInt s.dmem (GW + BitVec.ofNat 64 (8 * (r * m))) 8 = some (g.toNat : Int))
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    let d : BitVec 32 := if (g &&& W) = 0#64 ∨ (g &&& W) = W then 0#32 else 1#32
    At 205 s (Post (if K + 1 = 0#64 then 219 else 205)
      { s.regs with
          rax := .ofBitVec (g &&& W), rdx := .ofBitVec (d.setWidth 64), rcx := .ofBitVec (K + 1),
          r15 := .ofBitVec ((d + s.regs.r15.toBitVec.setWidth 32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (d + y).toInt) s.df) := by
  intro d
  unfold At
  have hmr : BitVec.ofNat 64 ((BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 r).toNat) =
      BitVec.ofNat 64 (r * m) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrcx]; exact kread hx
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat r hr, hr12, hmr]
      sym =>
        kstep 1
        case hread => tactic => knorm [hr11]; exact kread hg
        kstep 6
        tactic =>
          knorm [ofInt_toNat, hrsi, hr13, BitVec.xor_self, BitVec.setWidth_zero, BitVec.and_self]
          simp only [setcc_eq]
          sym =>
            kstep 1
            case hread => tactic => knorm [hr14, hrcx]; exact kread hy
            kstep 0
            case mapped => tactic => knorm [hr14, hrcx]; rw [hy]; rfl
            kstep 3
            tactic =>
              knorm [hrcx, hr14, sw32_64']
              by_cases h : K + 1 = 0#64
              · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                kfin

/-- Instructions 220-224 (`.Lwdone`): `bucket[v2] += c2`, `rdi = struct`, `r9 = nnt`, `r13 = g`,
    to `.Lnext` (119). -/
theorem blk_wdone (s : MachineData) (R14 A N G : BitVec 64) (y : BitVec 32) (hr14 : s.regs.r14.toBitVec = R14)
    (hz6 : s.zmms.zmm6 = vx A) (hz7 : s.zmms.zmm7 = vx N)
    (hy : Mem.loadInt s.dmem R14 4 = some (y.toNat : Int))
    (hg : Mem.loadInt (Mem.storeInt s.dmem R14 4 (s.regs.r15.toBitVec.setWidth 32 + y).toInt) A 8 =
      some (G.toNat : Int)) :
    At 219 s (Post 119
      { s.regs with rdi := .ofBitVec A, r9 := .ofBitVec N, r13 := .ofBitVec G }
      s.zmms (Mem.storeInt s.dmem R14 4 (s.regs.r15.toBitVec.setWidth 32 + y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14]; exact kread hy
    kstep 3
    case hread => tactic => knorm [hr14, hz6, vx_low]; exact kread hg
    kstep 1
    tactic =>
      knorm [hr14, hz6, hz7, vx_low, ofInt_toNat]
      kfin

end NautyVerified.Hybrid.BcAsm
