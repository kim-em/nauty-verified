import BcBlocksC

/-!
# Blocks of `bestcell_core`: the vertex scan of a multiword window

Instructions 308-362: the choice between the word loops (`.Lwords`) and the vertex scan by
`2k - nw` (taken as an arbitrary branch: both are proved against the model), the scan's set-up
(`x0 = lab[s]`, `SETWD(x0)`, `NV_BIT(x0)`), and per row `.Lvv1`: the test of `x0` in the row
(`testq reg, mem`), then `.Lvout`/`.Lvin` over `j = s+1 .. e`, with `ISELEMENT(row, lab[j])` as the
sign of `row[SETWD(lab[j])] << SETBT(lab[j])` (`shlq %cl`), the bump `.Lvd` and `.Lvn`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

theorem and63 (y : Nat) (hy : y < 2 ^ 64) : (BitVec.ofNat 64 y).toNat &&& 63 = y % 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem ofInt_one : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide

theorem ei (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]

variable [Kraken.WellFormedLayout bc]

/-- Sequencing a block that ends at one of two points with what follows each. -/
theorem At.seq_or {pc K1 K2 : Nat} {s : MachineData} {r : UInt64 → Reg64s} {z : RegZmms} {m : DataMem}
    {df : Bool} {P : MachineState → Prop}
    (h1 : At pc s (fun st => ∃ D, Post K1 (r D) z m df st ∨ Post K2 (r D) z m df st))
    (h2 : ∀ D (d : MachineData), d.regs = r D → d.zmms = z → d.dmem = m → d.df = df → At K1 d P)
    (h3 : ∀ D (d : MachineData), d.regs = r D → d.zmms = z → d.dmem = m → d.df = df → At K2 d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨D, ⟨hpc, hr, hz, hm, hdf⟩ | ⟨hpc, hr, hz, hm, hdf⟩⟩
  · simp only at hpc hr hz hm hdf
    subst hpc
    exact h2 D d hr hz hm hdf
  · simp only at hpc hr hz hm hdf
    subst hpc
    exact h3 D d hr hz hm hdf

/-- Instructions 308-315: `rdi = struct`, `rax = s = workperm[v2]`, `rdx = 2 k - nw`; `.Lwords` or the
    vertex scan (either branch is proved against the model). -/
theorem blk_wsel (s : MachineData) (A WP : BitVec 64) (v i : Nat) (hi : i < 2 ^ 31)
    (hz6 : s.zmms.zmm6 = vx A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 v)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (WP.toNat : Int))
    (hw : Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 i).toNat : Int)) :
    At 308 s (fun st => ∃ D : UInt64,
      Post 363 { s.regs with rdi := .ofBitVec A, rax := .ofBitVec (BitVec.ofNat 64 i), rdx := D } s.zmms s.dmem s.df st ∨
      Post 316 { s.regs with rdi := .ofBitVec A, rax := .ofBitVec (BitVec.ofNat 64 i), rdx := D } s.zmms s.dmem s.df st) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hz6, vx_low]; exact kread h24
    kstep 1
    case hread => tactic => knorm [ofInt_toNat, hr8]; exact kread hw
    kstep 4
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz6, vx_low, ofInt_toNat, ofInt_toNat32, signExtend_ofNat i hi]
          split
          · simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨_, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
          · simp only [Kraken.Effects.All]
            exact Eventually.done _ ⟨_, .inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Instructions 316-324: `r11 = k = -v2`, `r13 = g`, `rsi = lab + e + 1`, `rcx = x0 = lab[s]`,
    `rbx = s + 1 - (e + 1)`, `rbp = SETWD(x0)`. -/
theorem blk_vsetA (s : MachineData) (A G LAB : BitVec 64) (i e1 x0 : Nat) (hi : i < 2 ^ 31) (hx : x0 < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 e1)
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 x0).toNat : Int)) :
    At 316 s (Post 325
      { s.regs with
          r11 := s.regs.rcx, r13 := .ofBitVec G, rdx := .ofBitVec LAB,
          rsi := .ofBitVec (LAB + BitVec.ofNat 64 (4 * e1)), rcx := .ofBitVec (BitVec.ofNat 64 x0),
          rbx := .ofBitVec (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 e1),
          rbp := .ofBitVec (BitVec.ofNat 64 (x0 / 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 2
    case hread => tactic => knorm [ofInt_toNat, hrax]; exact kread hl
    kstep 4
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intros
      sym =>
        kstep 0
        tactic =>
          knorm [ofInt_toNat, ofInt_toNat32, signExtend_ofNat x0 hx, hrax, hr9, ushr6 x0 (by omega), ofInt_one, ei]
          kfin

/-- Instructions 325-326: `rdi = NV_BIT(x0)`, by `shr %cl`. -/
theorem blk_vshr (s : MachineData) (a : Nat) (ha : a < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 a) :
    At 325 s (Post 327 { s.regs with rdi := .ofBitVec (bit a) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrcx, sw_ofNat, setWidth_ofNat' a (by omega), cnt6' a]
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

/-- Instructions 328-333 (`.Lvv1`): the row `ROW = g + r m` of `r = workperm[nnt + v1]`, `j = s + 1`,
    `.Lvin` if `x0` is in the row. -/
theorem blk_vv1 (s : MachineData) (R10 K G JB W0 M g : BitVec 64) (r m : Nat) (hr : r < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = R10) (hr11 : s.regs.r11.toBitVec = K) (hr13 : s.regs.r13.toBitVec = G)
    (hrbx : s.regs.rbx.toBitVec = JB) (hrbp : s.regs.rbp.toBitVec = W0) (hrdi : s.regs.rdi.toBitVec = M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 m)
    (hx : Mem.loadInt s.dmem (R10 + K * 4#64) 4 = some ((BitVec.ofNat 32 r).toNat : Int))
    (hg : Mem.loadInt s.dmem (G + BitVec.ofNat 64 (8 * (r * m)) + W0 * 8#64) 8 = some (g.toNat : Int)) :
    At 327 s (Post (if g &&& M = 0#64 then 334 else 345)
      { s.regs with rax := .ofBitVec (G + BitVec.ofNat 64 (8 * (r * m))), r9 := .ofBitVec JB }
      s.zmms s.dmem s.df) := by
  unfold At
  have hmr : BitVec.ofNat 64 ((BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 r).toNat) =
      BitVec.ofNat 64 (r * m) := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hr11]; exact kread hx
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat r hr, hr12, hmr]
      sym =>
        kstep 3
        case hread => tactic => knorm [hr13, hrbp]; exact kread hg
        kstep 0
        tactic =>
          khide hS
          sym =>
            kstep 1
            tactic =>
              rw [← hS]
              knorm [hr13, hrbp, hrdi, hrbx]
              by_cases hc : g &&& M = 0#64
              · simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
                kfin
              · simp only [hc, beq_eq_false_iff_ne.mpr hc, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
                kfin

/-- Instructions 335-339 (`.Lvout`): `rdx = row[SETWD(lab[j])] << SETBT(lab[j])`. -/
theorem blk_voutA (s : MachineData) (LS J ROW w : BitVec 64) (x : Nat) (hx : x < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = LS) (hr9 : s.regs.r9.toBitVec = J) (hrax : s.regs.rax.toBitVec = ROW)
    (hl : Mem.loadInt s.dmem (LS + J * 4#64) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (ROW + BitVec.ofNat 64 (8 * (x / 64))) 8 = some (w.toNat : Int)) :
    At 334 s (Post 340 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 x), rdx := .ofBitVec (w <<< (x % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr9]; exact kread hl
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intros
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hrax, ofInt_toNat32, signExtend_ofNat x hx, ushr6 x (by omega)]; exact kread hw
        kstep 1
        tactic =>
          knorm [ofInt_toNat32, signExtend_ofNat x hx, sw_ofNat, setWidth_ofNat' x (by omega), cnt6' x,
            and63 x (by omega)]
          have hlt : x % 64 < 64 := Nat.mod_lt _ (by decide)
          by_cases h0 : x % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
            kfin
          · simp only [show (x % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : x % 64 = 1
                · simp only [show (x % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 0
                    tactic => kfin
                · simp only [show (x % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true,
                    ↓reduceIte]
                  sym =>
                    kstep 0
                    tactic => kfin

/-- Instructions 340-341: `.Lvd` if `lab[j]` is in the row. -/
theorem blk_vouts (s : MachineData) (x : BitVec 64) (hrdx : s.regs.rdx.toBitVec = x) :
    At 340 s (Post (if x.msb then 356 else 342) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, BitVec.and_self]
          cases h : x.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

/-- Instructions 342-343: `++j`; back to `.Lvout` if `j ≠ e + 1`. -/
theorem blk_voutn (s : MachineData) (K : BitVec 64) (hreg : s.regs.r9.toBitVec = K) :
    At 342 s (Post (if K + 1 = 0#64 then 344 else 334) { s.regs with r9 := .ofBitVec (K + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hreg]
      by_cases h : K + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 344: a jump to 333. -/
theorem blk_j318 (s : MachineData) : At 344 s (Post 359 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 346-350 (`.Lvin`): `rdx = row[SETWD(lab[j])] << SETBT(lab[j])`. -/
theorem blk_vinA (s : MachineData) (LS J ROW w : BitVec 64) (x : Nat) (hx : x < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = LS) (hr9 : s.regs.r9.toBitVec = J) (hrax : s.regs.rax.toBitVec = ROW)
    (hl : Mem.loadInt s.dmem (LS + J * 4#64) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (ROW + BitVec.ofNat 64 (8 * (x / 64))) 8 = some (w.toNat : Int)) :
    At 345 s (Post 351 { s.regs with rcx := .ofBitVec (BitVec.ofNat 64 x), rdx := .ofBitVec (w <<< (x % 64)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hr9]; exact kread hl
    kstep 2
    tactic =>
      simp (config := { decide := true, zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All]
      intros
      sym =>
        kstep 1
        case hread => tactic =>
          knorm [hrax, ofInt_toNat32, signExtend_ofNat x hx, ushr6 x (by omega)]; exact kread hw
        kstep 1
        tactic =>
          knorm [ofInt_toNat32, signExtend_ofNat x hx, sw_ofNat, setWidth_ofNat' x (by omega), cnt6' x,
            and63 x (by omega)]
          have hlt : x % 64 < 64 := Nat.mod_lt _ (by decide)
          by_cases h0 : x % 64 = 0
          · simp only [h0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.shiftLeft_zero]
            kfin
          · simp only [show (x % 64 == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
            sym =>
              kstep 0
              tactic =>
                simp only [hlt, ↓reduceIte]
                by_cases h1 : x % 64 = 1
                · simp only [show (x % 64 == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
                  sym =>
                    kstep 0
                    tactic => kfin
                · simp only [show (x % 64 == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true,
                    ↓reduceIte]
                  sym =>
                    kstep 0
                    tactic => kfin

/-- Instructions 351-352: `.Lvd` unless `lab[j]` is in the row. -/
theorem blk_vins (s : MachineData) (x : BitVec 64) (hrdx : s.regs.rdx.toBitVec = x) :
    At 351 s (Post (if x.msb then 353 else 356) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, BitVec.and_self]
          cases h : x.msb
          · simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true]
            kfin
          · simp only [↓reduceIte, Kraken.Effects.All, Bool.not_false, Bool.not_true, Bool.false_eq_true]
            kfin

/-- Instructions 353-354: `++j`; back to `.Lvin` if `j ≠ e + 1`. -/
theorem blk_vinn (s : MachineData) (K : BitVec 64) (hreg : s.regs.r9.toBitVec = K) :
    At 353 s (Post (if K + 1 = 0#64 then 355 else 345) { s.regs with r9 := .ofBitVec (K + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hreg]
      by_cases h : K + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 355: a jump to 333. -/
theorem blk_j329 (s : MachineData) : At 355 s (Post 359 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

/-- Instructions 357-358 (`.Lvd`): `++bucket[v1]`, `++c2`. -/
theorem blk_vd (s : MachineData) (R14 K : BitVec 64) (y : BitVec 32)
    (hr14 : s.regs.r14.toBitVec = R14) (hr11 : s.regs.r11.toBitVec = K)
    (hy : Mem.loadInt s.dmem (R14 + K * 4#64) 4 = some (y.toNat : Int)) :
    At 356 s (Post 359
      { s.regs with r15 := .ofBitVec ((s.regs.r15.toBitVec.setWidth 32 + 1#32).setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (R14 + K * 4#64) 4 (y + 1#32).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hr11]; exact kread hy
    kstep 0
    case mapped => tactic => knorm [hr14, hr11]; rw [hy]; rfl
    kstep 1
    tactic =>
      knorm [hr14, hr11]
      kfin

/-- Instructions 360-361 (`.Lvn`): `++k`; back to `.Lvv1` if `k ≠ 0`. -/
theorem blk_vn (s : MachineData) (K : BitVec 64) (hreg : s.regs.r11.toBitVec = K) :
    At 359 s (Post (if K + 1 = 0#64 then 362 else 327) { s.regs with r11 := .ofBitVec (K + 1) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hreg]
      by_cases h : K + 1 = 0#64
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 362: a jump to 413. -/
theorem blk_j336 (s : MachineData) : At 362 s (Post 439 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

end NautyVerified.Hybrid.BcAsm
