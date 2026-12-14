import BsBlocksA

/-!
# Blocks of `bestcell_sg_core`: the cell loop

The cell loop's head and the degree test (`.Lcl`, 79-91), the row set-up (92-98), the
neighbour loop before the first hit (`.Lnb0`, 99-107), the first hit (`.Lfirst`, 108-114),
the run-length neighbour loop (`.Lnb`, 115-137) with its new-cell paths (`.LnewA`, `.LnewB`,
138-155), the flush (`.Lflush`, 156-158), the stack loop (`.Lstk0`, `.Lstk`, 159-174), the
best update (175-182), the result (183-185) and the return (186-193).
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem g64 (a b : BitVec 64) :
    (!((a - b) == 0) && ((a - b).msb == ((a - b).toInt != a.toInt - b.toInt))) =
      decide (b.toInt < a.toInt) := by
  rw [ge64, (sub_facts64 a b).2.2.2.2]
  by_cases h : b.toInt < a.toInt
  · simp [h, Int.le_of_lt h, Int.ne_of_gt h]
  · by_cases h' : a.toInt = b.toInt <;> simp [h, h'] <;> omega

theorem g64' (a b : BitVec 64) (x y : Int) (hx : a.toInt = x) (hy : b.toInt = y) :
    (!((a - b) == 0#64) && ((a - b).msb == ((a - b).toInt != x - y))) = decide (y < x) := by
  subst hx hy; exact g64 a b

theorem beq_sub64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this; omega
    simp [h, this]

theorem dec_ofNat (r : Nat) (hr : 1 ≤ r) : BitVec.ofNat 64 r - 1#64 = BitVec.ofNat 64 (r - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem dec_ofNat' (r : Nat) (hr : 1 ≤ r) : BitVec.ofNat 64 r - 1 = BitVec.ofNat 64 (r - 1) := dec_ofNat r hr

theorem toInt_ofInt64 (c : Int) (h1 : -2 ^ 63 ≤ c) (h2 : c < 2 ^ 63) : (BitVec.ofInt 64 c).toInt = c := by
  rw [BitVec.toInt_ofInt, bmod64]; split <;> omega

/-- The flags of `dec` on a small positive value: no sign, no overflow. -/
theorem dec_flags (r : Nat) (hr : 1 ≤ r) (hr' : r < 2 ^ 62) :
    (BitVec.ofNat 64 (r - 1)).msb = false ∧
      ((BitVec.ofNat 64 (r - 1)).toInt != (BitVec.ofNat 64 r).toInt - 1) = false := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.msb_eq_decide]; simp; omega
  · rw [toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]; simp; omega

variable [Kraken.WellFormedLayout bs]

/-- Instructions 80-81: the cell loop ends at `i = nnt`. -/
theorem blk_cl1 (s : MachineData) (i t : Nat) (hi : i < 2 ^ 62) (ht : t < 2 ^ 62)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t) :
    At 79 s (Post (if i < t then 82 else 183) s.regs s.zmms s.dmem s.df) := by
  unfold At
  have hc : ((t : Int) ≤ (i : Int)) ↔ ¬ (i < t) := by omega
  sym =>
    kstep 2
    tactic =>
      knorm [hr13, hr12]
      rw [ge64, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i < t
      · simp only [h, hc, decide_false, not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, hc, decide_true, not_false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 82-83: the cell loop ends once `maxcnt ≥ nnt`. -/
theorem blk_cl2 (s : MachineData) (mc : Int) (t : Nat) (hm1 : -1 ≤ mc) (hm2 : mc < 2 ^ 62) (ht : t < 2 ^ 62)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofInt 64 mc) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 t) :
    At 82 s (Post (if mc < t then 84 else 183) s.regs s.zmms s.dmem s.df) := by
  unfold At
  have hc : ((t : Int) ≤ mc) ↔ ¬ (mc < t) := by omega
  sym =>
    kstep 2
    tactic =>
      knorm [hr14, hr12]
      rw [ge64, toInt_ofInt64 _ (by omega) (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : mc < t
      · simp only [h, hc, decide_false, not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, hc, decide_true, not_false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 84-91: `k = lab[START[i]]`, `di = d[k]`; skip the cell if `di ≤ maxcnt`. -/
theorem blk_cstart (s : MachineData) (A ST LB DD : BitVec 64) (i st k di : Nat) (mc : Int)
    (hst : st < 2 ^ 31) (hk : k < 2 ^ 31) (hdi : di < 2 ^ 31) (hm1 : -1 ≤ mc) (hm2 : mc < 2 ^ 62)
    (hA : s.regs.rdi.toBitVec = A) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofInt 64 mc)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ST.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (LB.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (DD.toNat : Int))
    (hs : Mem.loadInt s.dmem (ST + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 st).toNat : Int))
    (hl : Mem.loadInt s.dmem (LB + BitVec.ofNat 64 (4 * st)) 4 = some ((BitVec.ofNat 32 k).toNat : Int))
    (hd : Mem.loadInt s.dmem (DD + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofNat 32 di).toNat : Int)) :
    At 84 s (Post (if (di : Int) ≤ mc then 180 else 92)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 k), rdx := .ofBitVec (BitVec.ofNat 64 di) }
      s.zmms s.dmem s.df) := by
  unfold At
  have hc : ((di : Int) ≤ mc) ↔ ((di : Int) ≤ mc) := Iff.rfl
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    case hread => tactic => knorm [hr13, ofInt_toNat]; exact kread hs
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [ofInt_toNat, ofInt_toNat32, signExtend_ofNat st hst]; exact kread hl
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 1
    case hread => tactic => knorm [ofInt_toNat, ofInt_toNat32, signExtend_ofNat k hk]; exact kread hd
    kstep 2
    tactic =>
      knorm [hr14, ofInt_toNat, ofInt_toNat32, signExtend_ofNat k hk, signExtend_ofNat di hdi]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofInt64 _ (by omega) (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : (di : Int) ≤ mc
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

set_option maxRecDepth 20000 in
/-- Instructions 92-98: `ep = e + v[k]`, `hitcells = 0`; to the stack loop if `di = 0`. -/
theorem blk_row (s : MachineData) (A V EE VK : BitVec 64) (k di : Nat) (hdi : di < 2 ^ 62)
    (hA : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 di)
    (h0 : Mem.loadInt s.dmem A 8 = some (V.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (EE.toNat : Int))
    (hv : Mem.loadInt s.dmem (V + BitVec.ofNat 64 (8 * k)) 8 = some (VK.toNat : Int)) :
    At 92 s (Post (if di = 0 then 159 else 99)
      { s.regs with rax := .ofBitVec EE, rsi := .ofBitVec (EE + VK * 4#64), rbx := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  have hmsb : (BitVec.ofNat 64 di).msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 1
    case hread => tactic => knorm [hrax, ofInt_toNat]; exact kread hv
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 3
    tactic =>
      knorm [hrdx, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero, BitVec.and_self, beq0_64 di (by omega), hmsb]
      sym =>
        kstep 1
        tactic =>
          by_cases h : di = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.or_true, bne_self_eq_false]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.or_false, bne_self_eq_false,
              Bool.false_eq_true]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 100-104: `k = NNTCELL[*ep++]`; to `.Lfirst` if `k ≠ n`. -/
theorem blk_nb0 (s : MachineData) (P NC : BitVec 64) (x c n : Nat) (hx : x < 2 ^ 31) (hc : c < 2 ^ 31)
    (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P) (hr8 : s.regs.r8.toBitVec = NC) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem P 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (NC + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 99 s (Post (if c = n then 105 else 108)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 c), rsi := .ofBitVec (P + 4#64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; exact kread he
    kstep 2
    case hread => tactic => knorm [hr8, ofInt_toNat32, signExtend_ofNat x hx]; exact kread hw
    kstep 2
    tactic =>
      knorm [hrcx, hrsi, ofInt_toNat32, signExtend_ofNat c hc, beq_sub64 c n (by omega) (by omega)]
      by_cases h : c = n
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

set_option maxRecDepth 20000 in
/-- `--di` with a branch on the new `di > 0` (instructions 105-106, 135-136: `jg`) or on
    `di ≤ 0` (113-114, 124-125: `jle`). -/
theorem blk_dec (K T F : Nat) (hK : (K = 105 ∧ T = 99 ∧ F = 107) ∨ (K = 113 ∧ T = 115 ∧ F = 156) ∨
      (K = 123 ∧ T = 126 ∧ F = 156))
    (s : MachineData) (r : Nat) (hr : 1 ≤ r) (hr' : r < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 r) :
    At K s (Post (if r - 1 = 0 then F else T) { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (r - 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    tactic =>
      knorm [hrdx, dec_ofNat r hr, dec_ofNat' r hr, beq0_64 (r - 1) (by omega), dec_flags r hr hr']
      sym =>
        kstep 1
        tactic =>
          by_cases h : r - 1 = 0
          · simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, decide_true, decide_false,
              Bool.not_true, Bool.false_and, Bool.or_true, Bool.true_and, Bool.not_false, Bool.or_false,
              bne_self_eq_false]
            kfin
          · simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, decide_true, decide_false,
              Bool.not_true, Bool.false_and, Bool.or_true, Bool.true_and, Bool.not_false, Bool.or_false,
              bne_self_eq_false]
            kfin

set_option maxRecDepth 20000 in
/-- Instructions 109-112: `stack[0] = k`, `hitcells = 1`, `cur = k`, `run = 1`. -/
theorem blk_first (s : MachineData) (SK : BitVec 64) (c : Nat)
    (hr10 : s.regs.r10.toBitVec = SK) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hm : (Mem.loadInt s.dmem SK 4).isSome) :
    At 108 s (Post 113
      { s.regs with rbx := .ofBitVec 1, rbp := .ofBitVec (BitVec.ofNat 64 c), rdi := .ofBitVec 1 } s.zmms
      (Mem.storeInt s.dmem SK 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hr10, hrax, sw_ofNat]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 116-119 (and 126-129): `k = NNTCELL[ep[0]]` (or `ep[1]`); on if `k = n`. -/
theorem blk_nbk (K o T F : Nat) (hK : (K = 115 ∧ o = 0 ∧ T = 123 ∧ F = 120) ∨ (K = 126 ∧ o = 4 ∧ T = 133 ∧ F = 130))
    (s : MachineData) (P NC : BitVec 64) (x c n : Nat) (hx : x < 2 ^ 31) (hc : c < 2 ^ 31)
    (hn : n < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = P) (hr8 : s.regs.r8.toBitVec = NC) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n)
    (he : Mem.loadInt s.dmem (P + BitVec.ofNat 64 o) 4 = some ((BitVec.ofNat 32 x).toNat : Int))
    (hw : Mem.loadInt s.dmem (NC + BitVec.ofNat 64 (4 * x)) 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At K s (Post (if c = n then T else F) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 c) } s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hrsi]; first | exact kread he | (rw [BitVec.add_zero] at he; exact kread he)
    kstep 1
    case hread => tactic => knorm [hr8, ofInt_toNat32, signExtend_ofNat x hx]; exact kread hw
    kstep 2
    tactic =>
      knorm [hrcx, hrsi, ofInt_toNat32, signExtend_ofNat c hc, beq_sub64 c n (by omega) (by omega)]
      by_cases h : c = n
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 120-121 (and 130-131): a hit of `cur`? -/
theorem blk_cur (K T F : Nat) (hK : (K = 120 ∧ T = 122 ∧ F = 138) ∨ (K = 130 ∧ T = 132 ∧ F = 147))
    (s : MachineData) (c u : Nat) (hc : c < 2 ^ 31) (hu : u < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 u) :
    At K s (Post (if c = u then T else F) s.regs s.zmms s.dmem s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hrbp, beq_sub64 c u (by omega) (by omega)]
      by_cases h : c = u
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 122 (and 132): `++run`. -/
theorem blk_inc (K : Nat) (hK : K = 122 ∨ K = 132) (s : MachineData) (q : Nat) (hq : q + 1 < 2 ^ 32)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 q) :
    At K s (Post (K + 1) { s.regs with rdi := .ofBitVec (BitVec.ofNat 64 (q + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 32 q + 1#32 = BitVec.ofNat 32 (q + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 32 q + 1 = BitVec.ofNat 32 (q + 1) := by rw [BitVec.ofNat_add]; rfl
  rcases hK with rfl | rfl
  all_goals
  sym =>
    kstep 1
    tactic =>
      knorm [hrdi, sw_ofNat, e, e', setWidth_ofNat' _ hq]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 134-136: `ep += 2`, `--di`; on while `di > 0`. -/
theorem blk_decB (s : MachineData) (r : Nat) (hr : 1 ≤ r) (hr' : r < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 r) :
    At 133 s (Post (if r - 1 = 0 then 137 else 115)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (r - 1)), rsi := .ofBitVec (s.regs.rsi.toBitVec + 8#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrdx, dec_ofNat r hr, dec_ofNat' r hr, beq0_64 (r - 1) (by omega), dec_flags r hr hr']
      sym =>
       kstep 1
       tactic =>
        by_cases h : r - 1 = 0
        · simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, decide_true, decide_false, Bool.not_true,
            Bool.false_and, Bool.or_true, Bool.true_and, Bool.not_false, Bool.or_false, bne_self_eq_false]
          kfin
        · simp only [h, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true, decide_true, decide_false, Bool.not_true,
            Bool.false_and, Bool.or_true, Bool.true_and, Bool.not_false, Bool.or_false, bne_self_eq_false]
          kfin

set_option maxRecDepth 20000 in
/-- Instructions 139-143 (and 148-152): `HITS[cur] += run`, `cur = k`, `run = 1`; on to the push if
    `HITS[k] = 0`. -/
theorem blk_new (K T F : Nat) (hK : (K = 138 ∧ T = 123 ∧ F = 144) ∨ (K = 147 ∧ T = 133 ∧ F = 153))
    (s : MachineData) (HT : BitVec 64) (y z : BitVec 32) (c u q : Nat) (hq : q < 2 ^ 32)
    (hr9 : s.regs.r9.toBitVec = HT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 u) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 q)
    (hy : Mem.loadInt s.dmem (HT + BitVec.ofNat 64 (4 * u)) 4 = some (y.toNat : Int))
    (hz : Mem.loadInt (Mem.storeInt s.dmem (HT + BitVec.ofNat 64 (4 * u)) 4 (BitVec.ofNat 32 q + y).toInt)
      (HT + BitVec.ofNat 64 (4 * c)) 4 = some (z.toNat : Int)) :
    At K s (Post (if z = 0#32 then F else T)
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 c), rdi := .ofBitVec 1 } s.zmms
      (Mem.storeInt s.dmem (HT + BitVec.ofNat 64 (4 * u)) 4 (BitVec.ofNat 32 q + y).toInt) s.df) := by
  unfold At
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrbp]; exact kread hy
    kstep 0
    case mapped => tactic => knorm [hr9, hrbp]; rw [hy]; rfl
    kstep 3
    case hread => tactic => knorm [hr9, hrbp, hrax, hrdi, sw_ofNat, ofInt_toNat32]; exact kread hz
    kstep 0
    tactic =>
      knorm [hr9, hrbp, hrax, hrdi, sw_ofNat, ofInt_toNat32, BitVec.sub_zero]
      by_cases h : z = 0#32
      · simp only [h, beq_self_eq_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        sym =>
          kstep 1
          tactic => kfin
      · simp only [h, beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        sym =>
          kstep 1
          tactic => kfin

set_option maxRecDepth 20000 in
/-- Instructions 144-146 (and 153-155): `stack[hitcells++] = k`, back into the loop. -/
theorem blk_push (K T : Nat) (hK : (K = 144 ∧ T = 123) ∨ (K = 153 ∧ T = 133))
    (s : MachineData) (SK : BitVec 64) (c h : Nat) (hh : h + 1 < 2 ^ 64)
    (hr10 : s.regs.r10.toBitVec = SK) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 h)
    (hm : (Mem.loadInt s.dmem (SK + BitVec.ofNat 64 (4 * h)) 4).isSome) :
    At K s (Post T { s.regs with rbx := .ofBitVec (BitVec.ofNat 64 (h + 1)) } s.zmms
      (Mem.storeInt s.dmem (SK + BitVec.ofNat 64 (4 * h)) 4 (BitVec.ofNat 32 c).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 h + 1 = BitVec.ofNat 64 (h + 1) := by rw [BitVec.ofNat_add]; rfl
  rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr10, hrbx]; exact hm
    kstep 2
    tactic =>
      knorm [hr10, hrbx, hrax, sw_ofNat, e, e']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 157-158: `HITS[cur] += run`, the struct pointer back into `rdi`. -/
theorem blk_flush (s : MachineData) (HT A : BitVec 64) (y : BitVec 32) (u q : Nat)
    (hr9 : s.regs.r9.toBitVec = HT) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 u)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 q) (hz6 : s.zmms.zmm6 = vx A)
    (hy : Mem.loadInt s.dmem (HT + BitVec.ofNat 64 (4 * u)) 4 = some (y.toNat : Int)) :
    At 156 s (Post 159 { s.regs with rdi := .ofBitVec A } s.zmms
      (Mem.storeInt s.dmem (HT + BitVec.ofNat 64 (4 * u)) 4 (BitVec.ofNat 32 q + y).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr9, hrbp]; exact kread hy
    kstep 0
    case mapped => tactic => knorm [hr9, hrbp]; rw [hy]; rfl
    kstep 1
    tactic =>
      knorm [hr9, hrbp, hrdi, sw_ofNat, hz6, vx_low]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 160-162: `cnt = 0`; past the stack loop if `hitcells = 0`. -/
theorem blk_stk0 (s : MachineData) (h : Nat) (hh : h < 2 ^ 62) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 h) :
    At 159 s (Post (if h = 0 then 175 else 163) { s.regs with rbp := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  have hmsb : (BitVec.ofNat 64 h).msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  sym =>
    kstep 2
    tactic =>
      knorm [hrbx, BitVec.xor_self, BitVec.setWidth_zero, BitVec.and_self, beq0_64 h (by omega), hmsb]
      sym =>
        kstep 1
        tactic =>
          by_cases hz : h = 0
          · simp only [hz, decide_true, ↓reduceIte, Kraken.Effects.All, Bool.or_true, bne_self_eq_false]
            kfin
          · simp only [hz, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.or_false, bne_self_eq_false,
              Bool.false_eq_true]
            kfin

/-- Instruction 163: `h = 0`. -/
theorem blk_stkinit (s : MachineData) : At 163 s (Post 164 { s.regs with rsi := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 165-168: `k = stack[h]`; count `k` unless `HITS[k] ≥ SIZE[k]`. -/
theorem blk_stk (s : MachineData) (SK HT SZ : BitVec 64) (y z : BitVec 32) (h c : Nat) (hc : c < 2 ^ 31)
    (hr10 : s.regs.r10.toBitVec = SK) (hr9 : s.regs.r9.toBitVec = HT) (hr11 : s.regs.r11.toBitVec = SZ)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 h)
    (hk : Mem.loadInt s.dmem (SK + BitVec.ofNat 64 (4 * h)) 4 = some ((BitVec.ofNat 32 c).toNat : Int))
    (hy : Mem.loadInt s.dmem (HT + BitVec.ofNat 64 (4 * c)) 4 = some (y.toNat : Int))
    (hz : Mem.loadInt s.dmem (SZ + BitVec.ofNat 64 (4 * c)) 4 = some (z.toNat : Int)) :
    At 164 s (Post (if z.toInt ≤ y.toInt then 170 else 169)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 c), rdx := .ofBitVec (y.setWidth 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr10, hrsi]; exact kread hk
    kstep 1
    case hread => tactic => knorm [hr9, ofInt_toNat32, signExtend_ofNat c hc]; exact kread hy
    kstep 1
    case hread => tactic => knorm [hr11, ofInt_toNat32, signExtend_ofNat c hc]; exact kread hz
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [ofInt_toNat32, signExtend_ofNat c hc, sw32_64']
          rw [ge32' _ _ _ _ rfl rfl]
          by_cases h : z.toInt ≤ y.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instruction 169: `++cnt`. -/
theorem blk_cnt (s : MachineData) (q : Nat) (hq : q + 1 < 2 ^ 64) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 q) :
    At 169 s (Post 170 { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 (q + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 q + 1#64 = BitVec.ofNat 64 (q + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 q + 1 = BitVec.ofNat 64 (q + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    tactic =>
      knorm [hrbp, e, e']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 171-174: `HITS[k] = 0`, `++h`; on while `h < hitcells`. -/
theorem blk_stkz (s : MachineData) (HT : BitVec 64) (c h hc : Nat) (hh : h + 1 < 2 ^ 62) (hhc : hc < 2 ^ 62)
    (hr9 : s.regs.r9.toBitVec = HT) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 h) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 hc)
    (hm : (Mem.loadInt s.dmem (HT + BitVec.ofNat 64 (4 * c)) 4).isSome) :
    At 170 s (Post (if h + 1 < hc then 164 else 175) { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 (h + 1)) }
      s.zmms (Mem.storeInt s.dmem (HT + BitVec.ofNat 64 (4 * c)) 4 (0#32).toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 h + 1 = BitVec.ofNat 64 (h + 1) := by rw [BitVec.ofNat_add]; rfl
  have hc' : (((h + 1 : Nat) : Int) < (hc : Int)) ↔ (h + 1 < hc) := by omega
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr9, hrax]; exact hm
    kstep 3
    tactic =>
      knorm [hr9, hrax, hrsi, hrbx, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : h + 1 < hc
      · simp only [h, hc', decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, hc', decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 176-177: a new best if `cnt > maxcnt`. -/
theorem blk_cmp (s : MachineData) (q : Nat) (mc : Int) (hq : q < 2 ^ 62) (hm1 : -1 ≤ mc) (hm2 : mc < 2 ^ 62)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 q) (hr14 : s.regs.r14.toBitVec = BitVec.ofInt 64 mc) :
    At 175 s (Post (if (q : Int) ≤ mc then 180 else 178) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrbp, hr14]
      rw [le64' _ _ _ _ rfl rfl, toInt_ofInt64 _ (by omega) (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : (q : Int) ≤ mc
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 178-179: `j = i`, `maxcnt = cnt`. -/
theorem blk_upd (s : MachineData) :
    At 178 s (Post 180 { s.regs with r15 := s.regs.r13, r14 := s.regs.rbp } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 181-182: `++i`, back to `.Lcl`. -/
theorem blk_clnext (s : MachineData) (i : Nat) (hi : i + 1 < 2 ^ 64) (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 i) :
    At 180 s (Post 79 { s.regs with r13 := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 2
    tactic =>
      knorm [hr13, e, e']
      kfin

set_option maxRecDepth 20000 in
/-- Instructions 184-185: `rax = START[j]`. -/
theorem blk_res (s : MachineData) (A ST : BitVec 64) (x : BitVec 32) (j : Nat)
    (hA : s.regs.rdi.toBitVec = A) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 j)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ST.toNat : Int))
    (hx : Mem.loadInt s.dmem (ST + BitVec.ofNat 64 (4 * j)) 4 = some (x.toNat : Int)) :
    At 183 s (Post 186 { s.regs with rax := .ofBitVec (x.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    case hread => tactic => knorm [hr15, ofInt_toNat]; exact kread hx
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- Instructions 187-193: restore the callee-saved registers and return. -/
theorem blk_ret (s : MachineData) (b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hz0 : s.zmms.zmm0 = vx b0) (hz1 : s.zmms.zmm1 = vx b1)
    (hz2 : s.zmms.zmm2 = vx b2) (hz3 : s.zmms.zmm3 = vx b3) (hz4 : s.zmms.zmm4 = vx b4)
    (hz5 : s.zmms.zmm5 = vx b5)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 186 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rbx := .ofBitVec b0, rbp := .ofBitVec b1, r12 := .ofBitVec b2,
            r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hz0, hz1, hz2, hz3, hz4, hz5, vx_low]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

end NautyVerified.Hybrid.BsAsm
