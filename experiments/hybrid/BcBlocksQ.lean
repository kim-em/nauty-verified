import BcBlocksC

/-!
# Blocks of `bestcell_core`: the branch forms of the pair loops

`.Lq2` (instructions 161-214, two words) and `.Lq1` (189-233, one word): a parity test of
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

/-- Instructions 162-163 (`.Lq2`): to `.Lq2e` if the count `-k` is even. -/
theorem blk_q2t (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 161 s (Post (if K &&& 1#64 = 0#64 then 177 else 164) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 164-173: the peeled iteration of `.Lq2`; `.Lq2h0` if the two bits differ. -/
theorem blk_q2b0 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 164 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 174 else 203)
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

/-- Instructions 175-176 (`.Lq2n0`): `++k`; `.Lpdone` if `k = 0`. -/
theorem blk_q2n0 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 174 s (Post (if K + 1 = 0#64 then 151 else 177) { s.regs with rcx := .ofBitVec (K + 1) }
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

/-- Instructions 178-187 (`.Lq2e`): the first iteration of a round; `.Lq2h1` if the bits differ. -/
theorem blk_q2b1 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 177 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 188 else 207)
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

/-- Instructions 189-198 (`.Lq2n1`): the second iteration, at `k + 1`; `.Lq2h2` if the bits differ. -/
theorem blk_q2b2 (s : MachineData) (R10 PA PB MA MB K : BitVec 64) (wa wb : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hr11 : s.regs.r11.toBitVec = PB) (hrbx : s.regs.rbx.toBitVec = MA)
    (hrbp : s.regs.rbp.toBitVec = MB) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64 + 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int))
    (hwb : Mem.loadInt s.dmem (PB + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wb.toNat : Int)) :
    At 188 s (Post (if (wa &&& MA).cpop.setWidth 32 - (wb &&& MB).cpop.setWidth 32 = 0#32 then 199 else 211)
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

/-- Instructions 200-201 (`.Lq2n2`): `k += 2`; back to `.Lq2e` if `k ≠ 0`. -/
theorem blk_q2n2 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 199 s (Post (if K + 2 = 0#64 then 202 else 177) { s.regs with rcx := .ofBitVec (K + 2) }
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

/-- Instruction 202: `jmp .Lpdone`. -/
theorem blk_j176 (s : MachineData) : At 202 s (Post 151 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 204-206 (`.Lq2h0`): `++bucket[v1]`, `++c2`. -/
theorem blk_q2h0 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 203 s (Post 174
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

/-- Instructions 208-210 (`.Lq2h1`): `++bucket[v1]`, `++c2`. -/
theorem blk_q2h1 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 207 s (Post 188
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

/-- Instructions 212-214 (`.Lq2h2`): `++bucket[v1 + 1]` (at `4(%r14,%rcx,4)`), `++c2`. -/
theorem blk_q2h2 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64 + 4#64) 4 = some (y.toNat : Int)) :
    At 211 s (Post 199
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

/-- Instructions 216-217 (`.Lq1`): to `.Lq1e` if the count `-k` is even. -/
theorem blk_q1t (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 215 s (Post (if K &&& 1#64 = 0#64 then 228 else 218) s.regs s.zmms s.dmem s.df) := by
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

/-- Instructions 218-224: the peeled iteration of `.Lq1`; `.Lq1h0` if the parity is odd. -/
theorem blk_q1b0 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 218 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 225 else 248)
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

/-- Instructions 226-227 (`.Lq1n0`): `++k`; `.Lpdone` if `k = 0`. -/
theorem blk_q1n0 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 225 s (Post (if K + 1 = 0#64 then 151 else 228) { s.regs with rcx := .ofBitVec (K + 1) }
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

/-- Instructions 229-235 (`.Lq1e`): the first iteration of a round. -/
theorem blk_q1b1 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 228 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 236 else 252)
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

/-- Instructions 237-243 (`.Lq1n1`): the second iteration, at `k + 1`. -/
theorem blk_q1b2 (s : MachineData) (R10 PA MM K : BitVec 64) (wa : BitVec 64)
    (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hrcx : s.regs.rcx.toBitVec = K)
    (hrsi : s.regs.rsi.toBitVec = PA) (hrbx : s.regs.rbx.toBitVec = MM)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64 + 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hwa : Mem.loadInt s.dmem (PA + BitVec.ofNat 64 (8 * (r * m))) 8 = some (wa.toNat : Int)) :
    At 236 s (Post (if (wa &&& MM).cpop &&& 1#64 = 0#64 then 244 else 256)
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

/-- Instructions 245-246 (`.Lq1n2`): `k += 2`; back to `.Lq1e` if `k ≠ 0`. -/
theorem blk_q1n2 (s : MachineData) (K : BitVec 64) (hrcx : s.regs.rcx.toBitVec = K) :
    At 244 s (Post (if K + 2 = 0#64 then 247 else 228) { s.regs with rcx := .ofBitVec (K + 2) }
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

/-- Instruction 247: `jmp .Lpdone`. -/
theorem blk_j221 (s : MachineData) : At 247 s (Post 151 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 249-251 (`.Lq1h0`): `++bucket[v1]`, `++c2`. -/
theorem blk_q1h0 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 248 s (Post 225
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

/-- Instructions 253-255 (`.Lq1h1`): `++bucket[v1]`, `++c2`. -/
theorem blk_q1h1 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 252 s (Post 236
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

/-- Instructions 257-259 (`.Lq1h2`): `++bucket[v1 + 1]`, `++c2`. -/
theorem blk_q1h2 (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hrcx : s.regs.rcx.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64 + 4#64) 4 = some (y.toNat : Int)) :
    At 256 s (Post 244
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
