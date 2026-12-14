import RcBlocksB

/-!
# Blocks of `refine_core`: after the `refine_trivial` call to the `refine_cells` call

As `RcBlocksB`: each lemma runs one straight-line block (up to its branch) and states the exact
machine data it ends in. Instruction numbers are directive indices in `coreProgram` (and so in
`rc`), from `core.idx`. The continuations after the two calls (173, 233) start with `subq $8, %rsp`
(the callee's `ret` popped the slot the `call` pushed) and go back to the loop head `R26` (106).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (bit mash)
set_option linter.deprecated false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

/-- `-8(%rsi,%rdx,8)` with `rdx = k ≥ 1`. -/
theorem rc_addr_m8 (P : BitVec 64) (k : Nat) (h1 : 1 ≤ k) :
    P + BitVec.ofNat 64 (8 * k) + BitVec.ofInt 64 (-8 : Int64).toInt = P + BitVec.ofNat 64 (8 * (k - 1)) := by
  rw [show BitVec.ofInt 64 (-8 : Int64).toInt = 0#64 - 8#64 by decide]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  bv_omega

theorem rc_pred64 (k : Nat) (h1 : 1 ≤ k) : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; bv_omega

theorem rc_pred64' (k : Nat) (h1 : 1 ≤ k) : BitVec.ofNat 64 k - 1 = BitVec.ofNat 64 (k - 1) := rc_pred64 k h1

theorem rc_sub64 (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem rc_l64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    ((a - b).msb != ((a - b).toInt != x - y)) = decide (x < y) := by
  subst hx hy; exact l64 a b

variable [Kraken.WellFormedLayout rc]

/-- Instructions 173-176 (after `call refine_trivial`): `rsp -= 8`, `longcode = rax`,
    `hint = triv.hint`, back to `R26` (106). -/
theorem blk_rt (s : MachineData) (A : BitVec 64) (h : Nat) (hh : h < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h400 : Mem.loadInt s.dmem (A + 400#64) 4 = some ((BitVec.ofNat 32 h).toNat : Int)) :
    At 173 s (Post 106
      { s.regs with
          rsp := .ofBitVec (s.regs.rsp.toBitVec - 8#64), rbp := s.regs.rax, r12 := .ofBitVec (BitVec.ofNat 64 h) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h400
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat h hh]
      kfin

/-- Instructions 178-184 (`R25`, a nontrivial cell): park `split1`, `split2` in `r10`, `r11`;
    `workset`, `m`; `j = 0`; to `R27` (188). -/
theorem blk_nt (s : MachineData) (A WS : BitVec 64) (m : Nat) (hm : m < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (WS.toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int)) :
    At 177 s (Post 188
      { s.regs with
          r10 := s.regs.rcx, r11 := s.regs.rdx, rsi := .ofBitVec WS, r8 := .ofBitVec (BitVec.ofNat 64 m),
          rax := .ofBitVec 0#64, r9 := .ofBitVec 0#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h48
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h76
    kstep 3
    tactic =>
      knorm [ofInt_toNat32, ofInt_toNat, signExtend_ofNat m hm, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 189-190 (`R27`): `j < m` goes to `R28` (185). -/
theorem blk_ezt (s : MachineData) (j m : Nat) (hj : j < 2 ^ 31) (hm : m < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m) :
    At 188 s (Post (if j < m then 185 else 191) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr9, hr8]
      rw [rc_l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : j < m
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 186-190 (`R28`): `workset[j] = 0` (`EMPTYSET`), `++j`, `j < m` goes back to 185. -/
theorem blk_ez (s : MachineData) (WS : BitVec 64) (j m : Nat) (hj : j + 1 < 2 ^ 31) (hm : m < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrax : s.regs.rax.toBitVec = 0#64)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 j) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 m)
    (hmap : (Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * j)) 8).isSome) :
    At 185 s (Post (if j + 1 < m then 185 else 191) { s.regs with r9 := .ofBitVec (BitVec.ofNat 64 (j + 1)) }
      s.zmms (Mem.storeInt s.dmem (WS + BitVec.ofNat 64 (8 * j)) 8 (0#64).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrsi, hr9]; exact hmap
    kstep 3
    tactic =>
      knorm [hrsi, hrax, hr9, hr8, rc_succ64, rc_succ64', rc_succ64'' j (by omega)]
      rw [rc_l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : j + 1 < m
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 191-193: `lab`, `1 << 63`, `i = split1`. -/
theorem blk_add0 (s : MachineData) (A LAB : BitVec 64) (hrbx : s.regs.rbx.toBitVec = A)
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int)) :
    At 191 s (Post 194
      { s.regs with rdi := .ofBitVec LAB, r8 := .ofBitVec 9223372036854775808#64, r9 := s.regs.r10 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h8
    kstep 2
    tactic =>
      knorm [ofInt_toNat]
      kfin

/-- Instructions 195-198 (`R29`): `v = lab[i]`, `SETWD(v)`, `1 << 63`. -/
theorem blk_add1 (s : MachineData) (LAB : BitVec 64) (i v : Nat) (hv : v < 2 ^ 31)
    (hrdi : s.regs.rdi.toBitVec = LAB) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 i)
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int)) :
    At 194 s (Post 199
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 v), rax := .ofBitVec (BitVec.ofNat 64 (v / 64)), rdx := s.regs.r8 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hr9]; exact kread hl
    kstep 2
    tactic =>
      simp (config := { zetaDelta := true }) only [↓reduceIte, Bool.false_eq_true, Kraken.Effects.All,
        BitVec.reduceSetWidth, BitVec.reduceToNat, Nat.reduceAnd, Nat.reduceBEq, Nat.reduceSub, BitVec.reduceOfNat,
        BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      intro f1 f2
      knorm [ofInt_toNat32, signExtend_ofNat v hv, BitVec.toNat_ofNat, Nat.mod_mod,
        Nat.mod_eq_of_lt (show v < 18446744073709551616 by omega), rc_sar6 v (by omega)]
      sym =>
        kstep 1
        tactic =>
          knorm []
          kfin

/-- Instruction 199: `rdx >> (rcx & 63)` by `shr %cl`. -/
theorem blk_shr199 (s : MachineData) (v : BitVec 64) (c : Nat) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrdx : s.regs.rdx.toBitVec = v) :
    At 199 s (Post 200 { s.regs with rdx := .ofBitVec (v >>> (c % 64)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrcx, hrdx, rc_cnt6]
      have hlt : c % 64 < 64 := Nat.mod_lt _ (by decide)
      generalize c % 64 = k at *
      by_cases h0 : k = 0
      · subst h0
        simp only [Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All, BitVec.ushiftRight_zero]
        kfin
      · simp only [show (k == 0) = false from beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        sym =>
          kstep 0
          tactic =>
            simp only [hlt, ↓reduceIte]
            by_cases h1 : k = 1
            · simp only [show (k == 1) = true from beq_iff_eq.mpr h1, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl
            · simp only [show (k == 1) = false from beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
              sym =>
                kstep 0
                tactic => kfin; all_goals rfl

/-- Instructions 200-203: `workset[w] |= b` (`ADDELEMENT`), `++i`, `i ≤ split2` goes back to `R29` (194). -/
theorem blk_add2 (s : MachineData) (WS b u : BitVec 64) (w i e : Nat) (hi : i + 1 < 2 ^ 31) (he : e < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 w)
    (hrdx : s.regs.rdx.toBitVec = b)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 i) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 e)
    (hu : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * w)) 8 = some (u.toNat : Int)) :
    At 200 s (Post (if i + 1 ≤ e then 194 else 204) { s.regs with r9 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (WS + BitVec.ofNat 64 (8 * w)) 8 (u ||| b).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrax]; exact kread hu
    kstep 0
    case mapped => tactic => knorm [hrsi, hrax]; rw [hu]; rfl
    kstep 3
    tactic =>
      knorm [hrsi, hrax, hrdx, hr9, hr11, rc_succ64, rc_succ64', rc_succ64'' i (by omega)]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 ≤ e
      · simp only [h, decide_true, Int.ofNat_le, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instruction 204: `wlo = 0`. -/
theorem blk_wlo0 (s : MachineData) :
    At 204 s (Post 205 { s.regs with rax := .ofBitVec 0#64 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 206-207 (`R31`), a nonzero word: to `R30` (210). -/
theorem blk_wlo_hit (s : MachineData) (WS y : BitVec 64) (a : Nat) (hy : y ≠ 0)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hl : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * a)) 8 = some (y.toNat : Int)) :
    At 205 s (Post 210 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrax]; exact kread hl
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [BitVec.sub_zero]
          simp only [show (y == 0#64) = false from beq_eq_false_iff_ne.mpr hy, Bool.not_false, ↓reduceIte,
            Kraken.Effects.All]
          kfin

/-- Instructions 206-209 (`R31`), a zero word: `++wlo`, back to 205. -/
theorem blk_wlo_miss (s : MachineData) (WS : BitVec 64) (a : Nat) (ha : a < 2 ^ 63)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hl : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * a)) 8 = some ((0#64).toNat : Int)) :
    At 205 s (Post 205 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (a + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrax]; exact kread hl
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [BitVec.sub_zero]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          sym =>
            kstep 2
            tactic =>
              knorm [hrax, rc_succ64, rc_succ64', rc_succ64'' a (by omega)]
              kfin

/-- Instructions 210-211 (`R30`): `wn = m`. -/
theorem blk_wn0 (s : MachineData) (A : BitVec 64) (m : Nat) (hm : m < 2 ^ 31) (hrbx : s.regs.rbx.toBitVec = A)
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int)) :
    At 210 s (Post 212 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 m) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h76
    kstep 0
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat m hm]
      kfin

/-- Instructions 213-214 (`R33`), a nonzero word `workset[k-1]`: to `R32` (217). -/
theorem blk_wn_hit (s : MachineData) (WS y : BitVec 64) (k : Nat) (hk : 1 ≤ k) (hy : y ≠ 0)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hl : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * (k - 1))) 8 = some (y.toNat : Int)) :
    At 212 s (Post 217 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrdx, rc_addr_m8 WS k hk]; exact kread hl
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [BitVec.sub_zero]
          simp only [show (y == 0#64) = false from beq_eq_false_iff_ne.mpr hy, Bool.not_false, ↓reduceIte,
            Kraken.Effects.All]
          kfin

/-- Instructions 213-216 (`R33`), a zero word `workset[k-1]`: `--wn`, back to 212. -/
theorem blk_wn_miss (s : MachineData) (WS : BitVec 64) (k : Nat) (hk : 1 ≤ k)
    (hrsi : s.regs.rsi.toBitVec = WS) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hl : Mem.loadInt s.dmem (WS + BitVec.ofNat 64 (8 * (k - 1))) 8 = some ((0#64).toNat : Int)) :
    At 212 s (Post 212 { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (k - 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi, hrdx, rc_addr_m8 WS k hk]; exact kread hl
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [BitVec.sub_zero]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          sym =>
            kstep 2
            tactic =>
              knorm [hrdx, rc_pred64 k hk, rc_pred64' k hk]
              kfin

/-- Instructions 218-231 (`R32`): `wn -= wlo`, `longcode = MASH(longcode, split2 - split1 + 1)`, the
    cells struct's varying fields (`wlo` 300, `wn` 304, `hint` 308, `maxpos` 312, `longcode` 320),
    `rdi = &cells`, `rsp += 8` (the `call` pushes it back). -/
theorem blk_cells (s : MachineData) (A : BitVec 64) (a k c d h mp L : Nat) (hak : a ≤ k) (hk : k < 2 ^ 31)
    (hcd : c ≤ d) (hd : d < 2 ^ 31) (hh : h < 2 ^ 32) (hmp : mp < 2 ^ 32) (hL : L < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 c) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 d)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 h) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 mp)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h300 : (Mem.loadInt s.dmem (A + 300#64) 4).isSome) (h304 : (Mem.loadInt s.dmem (A + 304#64) 4).isSome)
    (h308 : (Mem.loadInt s.dmem (A + 308#64) 4).isSome) (h312 : (Mem.loadInt s.dmem (A + 312#64) 4).isSome)
    (h320 : (Mem.loadInt s.dmem (A + 320#64) 8).isSome) :
    At 217 s (Post 232
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 (k - a)), rcx := .ofBitVec (BitVec.ofNat 64 (d - c + 1)),
          rbp := .ofBitVec (BitVec.ofNat 64 (mash L (d - c + 1))),
          rdi := .ofBitVec (A + 216#64), rsp := .ofBitVec (s.regs.rsp.toBitVec + 8#64) }
      s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem
        (A + 300#64) 4 (BitVec.ofNat 32 a).toInt) (A + 304#64) 4 (BitVec.ofNat 32 (k - a)).toInt)
        (A + 308#64) 4 (BitVec.ofNat 32 h).toInt) (A + 312#64) 4 (BitVec.ofNat 32 mp).toInt)
        (A + 320#64) 8 (BitVec.ofNat 64 (mash L (d - c + 1))).toInt) s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hrax, hrdx, hr10, hr11, hrbp, rc_sub64 k a hak (by omega), rc_sub64 d c hcd (by omega),
        rc_succ64, rc_succ64', rc_succ64'' (d - c) (by omega), rc_mash_bv L (d - c + 1) hL (by omega)]
      sym =>
        kstep 1
        kstep 1
        case mapped => tactic => knorm [hrbx]; exact isSome_store _ _ _ (by decide) h304
        kstep 1
        case mapped => tactic => knorm [hrbx]; exact isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide) h308)
        kstep 1
        case mapped => tactic =>
          knorm [hrbx]
          exact isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide) h312))
        kstep 1
        case mapped => tactic =>
          knorm [hrbx]
          exact isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide)
            (isSome_store _ _ _ (by decide) (isSome_store _ _ _ (by decide) h320)))
        kstep 2
        tactic =>
          knorm [hrbx, hrax, hr12, hr13, setWidth_ofNat a (by omega), setWidth_ofNat (k - a) (by omega),
            setWidth_ofNat h hh, setWidth_ofNat mp hmp,
            (rfl : BitVec.ofInt 64 (Int64.toInt 300) = 300#64), (rfl : BitVec.ofInt 64 (Int64.toInt 304) = 304#64),
            (rfl : BitVec.ofInt 64 (Int64.toInt 308) = 308#64), (rfl : BitVec.ofInt 64 (Int64.toInt 312) = 312#64),
            (rfl : BitVec.ofInt 64 (Int64.toInt 320) = 320#64)]
          kfin
          all_goals rfl

/-- Instructions 233-237 (after `call refine_cells`): `rsp -= 8`, `longcode = rax`,
    `hint = cells.hint`, `maxpos = cells.maxpos`, back to `R26` (106). -/
theorem blk_rc (s : MachineData) (A : BitVec 64) (h mp : Nat) (hh : h < 2 ^ 31) (hmp : mp < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h308 : Mem.loadInt s.dmem (A + 308#64) 4 = some ((BitVec.ofNat 32 h).toNat : Int))
    (h312 : Mem.loadInt s.dmem (A + 312#64) 4 = some ((BitVec.ofNat 32 mp).toNat : Int)) :
    At 233 s (Post 106
      { s.regs with
          rsp := .ofBitVec (s.regs.rsp.toBitVec - 8#64), rbp := s.regs.rax, r12 := .ofBitVec (BitVec.ofNat 64 h),
          r13 := .ofBitVec (BitVec.ofNat 64 mp) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h308
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h312
    kstep 1
    tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat h hh, signExtend_ofNat mp hmp]
      kfin

end NautyVerified.Hybrid.RcAsm
