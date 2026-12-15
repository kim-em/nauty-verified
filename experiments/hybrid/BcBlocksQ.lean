import BcBlocksC

/-!
# Blocks of `bestcell_core`: the branch forms of the pair loops

`.Lq2` (instructions 135-188, two words) and `.Lq1` (189-233, one word): a parity test of
`k = v1 - v2`, a peeled iteration if the count is odd, then two iterations per round. Each
iteration is a body block that ends in the test of `d` (`jne` to an out-of-line stub) and the stub
`incl bucket[v1]; incl c2`. The second iteration of a round reads at `4(%r10,%rcx,4)` and bumps
`4(%r14,%rcx,4)` (operand form `disp(b,i,4)`).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout bc]

/-- Instructions 136-137 (`.Lq2`): to `.Lq2e` if the count `-k` is even. -/
theorem blk_q2t (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 135 s (Post (if K &&& 1#64 = 0#64 then 151 else 138) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      by_cases h : K &&& 1#64 = 0#64
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 138-147: the peeled iteration of `.Lq2`; `.Lq2h0` if the two bits differ. -/
theorem blk_q2b0 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 138 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 148 else 177)
      { s.regs with rax := .ofBitVec (wb &&& MB).cpop, rdx := .ofBitVec (wa &&& MA).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 3
        case hread => tactic => knorm [hr11]; exact kread hwb
        kstep 4
        tactic =>
          knorm [hrbx, hrbp]
          by_cases h : (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 149-150 (`.Lq2n0`): `++k`; `.Lpdone` if `k = 0`. -/
theorem blk_q2n0 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 148 s (Post (if K + 1 = 0#64 then 125 else 151) { s.regs with rcx := .ofBitVec (K + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      by_cases h : K + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 152-161 (`.Lq2e`): the first iteration of a round; `.Lq2h1` if the bits differ. -/
theorem blk_q2b1 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 151 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 162 else 181)
      { s.regs with rax := .ofBitVec (wb &&& MB).cpop, rdx := .ofBitVec (wa &&& MA).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 3
        case hread => tactic => knorm [hr11]; exact kread hwb
        kstep 4
        tactic =>
          knorm [hrbx, hrbp]
          by_cases h : (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 163-172 (`.Lq2n1`): the second iteration, at `k + 1`; `.Lq2h2` if the bits differ. -/
theorem blk_q2b2 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64 + 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 162 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 173 else 185)
      { s.regs with rax := .ofBitVec (wb &&& MB).cpop, rdx := .ofBitVec (wa &&& MA).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 3
        case hread => tactic => knorm [hr11]; exact kread hwb
        kstep 4
        tactic =>
          knorm [hrbx, hrbp]
          by_cases h : (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 174-175 (`.Lq2n2`): `k += 2`; back to `.Lq2e` if `k ≠ 0`. -/
theorem blk_q2n2 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 173 s (Post (if K + 2 = 0#64 then 176 else 151) { s.regs with rcx := .ofBitVec (K + 2) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, show 2#64 + K = K + 2 from BitVec.add_comm _ _]
      by_cases h : K + 2 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 176: `jmp .Lpdone`. -/
theorem blk_j176 (s : MachineData) : At 176 s (Post 125 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 178-180 (`.Lq2h0`): `++bucket[v1]`, `++c2`. -/
theorem blk_q2h0 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 177 s (Post 148
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

/-- Instructions 182-184 (`.Lq2h1`): `++bucket[v1]`, `++c2`. -/
theorem blk_q2h1 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 181 s (Post 162
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

/-- Instructions 186-188 (`.Lq2h2`): `++bucket[v1 + 1]` (at `4(%r14,%rcx,4)`), `++c2`. -/
theorem blk_q2h2 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64 + 4#64) 4 = some (y.toNat : Int)) :
    At 185 s (Post 173
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64 + 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

/-- Instructions 190-191 (`.Lq1`): to `.Lq1e` if the count `-k` is even. -/
theorem blk_q1t (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 189 s (Post (if K &&& 1#64 = 0#64 then 202 else 192) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      by_cases h : K &&& 1#64 = 0#64
      · simp only [h, beq_self_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 192-198: the peeled iteration of `.Lq1`; `.Lq1h0` if the parity is odd. -/
theorem blk_q1b0 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 192 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 199 else 222)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (r * m)), rdx := .ofBitVec (wa &&& MM).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 4
        tactic =>
          knorm [hrbx]
          by_cases h : (wa &&& MM).cpop &&& 1#64 = 0#64
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 200-201 (`.Lq1n0`): `++k`; `.Lpdone` if `k = 0`. -/
theorem blk_q1n0 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 199 s (Post (if K + 1 = 0#64 then 125 else 202) { s.regs with rcx := .ofBitVec (K + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx]
      by_cases h : K + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 203-209 (`.Lq1e`): the first iteration of a round. -/
theorem blk_q1b1 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 202 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 210 else 226)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (r * m)), rdx := .ofBitVec (wa &&& MM).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 4
        tactic =>
          knorm [hrbx]
          by_cases h : (wa &&& MM).cpop &&& 1#64 = 0#64
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 211-217 (`.Lq1n1`): the second iteration, at `k + 1`. -/
theorem blk_q1b2 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64 + 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 210 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 218 else 230)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (r * m)), rdx := .ofBitVec (wa &&& MM).cpop }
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
        kstep 1
        case hread => tactic => knorm [hrsi]; exact kread hwa
        kstep 4
        tactic =>
          knorm [hrbx]
          by_cases h : (wa &&& MM).cpop &&& 1#64 = 0#64
          · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 219-220 (`.Lq1n2`): `k += 2`; back to `.Lq1e` if `k ≠ 0`. -/
theorem blk_q1n2 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 218 s (Post (if K + 2 = 0#64 then 221 else 202) { s.regs with rcx := .ofBitVec (K + 2) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, show 2#64 + K = K + 2 from BitVec.add_comm _ _]
      by_cases h : K + 2 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 221: `jmp .Lpdone`. -/
theorem blk_j221 (s : MachineData) : At 221 s (Post 125 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 223-225 (`.Lq1h0`): `++bucket[v1]`, `++c2`. -/
theorem blk_q1h0 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 222 s (Post 199
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

/-- Instructions 227-229 (`.Lq1h1`): `++bucket[v1]`, `++c2`. -/
theorem blk_q1h1 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 226 s (Post 210
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

/-- Instructions 231-233 (`.Lq1h2`): `++bucket[v1 + 1]`, `++c2`. -/
theorem blk_q1h2 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64 + 4#64) 4 = some (y.toNat : Int)) :
    At 230 s (Post 218
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64 + 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrcx]; exact kread hy
    kstep 0
    case mapped => tactic =>
      knorm [hr14, hrcx, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide]; rw [hy]; rfl
    kstep 2
    tactic =>
      knorm [hr14, hrcx]
      kfin

end NautyVerified.Hybrid.BcAsm
