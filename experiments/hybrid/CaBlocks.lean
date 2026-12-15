import CaStep

/-!
# Blocks of `cheapautom`

Each lemma runs one straight-line block (up to its branch) and states the exact machine data it
ends in. Instruction numbers are positions in `caBody` (labels count; the entry label is not
part of `caBody`): `9` `.L14` (the singleton scan, 4 at a time), `26` `.L9` (the tail, one at a
time), `34`/`36`/`38` `.L13`/`.L12`/`.L11` (a nontrivial cell found at offset 3/2/1), `40`
`.L10` (a nontrivial cell starts at `rax`), `42` `.L15` (its inner loop), `55` `.L16` (after a
closed nontrivial cell), `61` `.L7` (`return 0`), `63` `.L8` (`ret`).
-/

namespace NautyVerified.Hybrid.CaAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem sw32_64' (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toNat_ofNat64 (a : Nat) (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem succ64 (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

theorem succ64' (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]

/-- The address `OFF(%rdi,%rax,4)` for `rax = i` and `OFF = 4k`. -/
theorem addr_off (A : BitVec 64) (i k : Nat) (d : _root_.Int64) (hd : BitVec.ofInt 64 d.toInt = BitVec.ofNat 64 (4 * k)) :
    A + BitVec.ofNat 64 (4 * i) + BitVec.ofInt 64 d.toInt = A + BitVec.ofNat 64 (4 * (i + k)) := by
  rw [hd, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- `zf` after `cmpq` of two small naturals. -/
theorem sub_beq0 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro e
      apply h
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      simp at this
      omega
    simp [this, h]

/-- `ja` after `cmpq` of two small naturals: unsigned `a > b`. -/
theorem ja64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!((BitVec.ofNat 64 a - BitVec.ofNat 64 b).unsigned !=
        (BitVec.ofNat 64 a).unsigned - (BitVec.ofNat 64 b).unsigned) &&
      !(BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0#64)) = decide (b < a) := by
  rw [sub_beq0 a b ha hb]
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : b < a
  · have e1 : ((2 ^ 64 - b + a) % 2 ^ 64 : Nat) = a - b := by omega
    simp only [e1, h, decide_true, show ¬ a = b by omega, decide_false]
    simp; omega
  · by_cases h' : a = b
    · subst h'; simp
    · have e1 : ((2 ^ 64 - b + a) % 2 ^ 64 : Nat) = 2 ^ 64 - b + a := by omega
      simp only [e1, h, h', decide_false]
      simp; omega

theorem sw_ofNat (i : Nat) : (BitVec.ofNat 64 i).setWidth 32 = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

theorem sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  have e : BitVec.ofNat 32 a = BitVec.ofNat 32 (a - b) + BitVec.ofNat 32 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_sub_cancel]

theorem succ32 (i : Nat) : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.ofNat_add]

theorem succ32' (i : Nat) : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by
  rw [BitVec.ofNat_add]; rfl

variable [Kraken.WellFormedLayout ca]

/-- Instructions 0-1: `digraph`? -/
theorem blk_dg (s : MachineData) (dg : BitVec 32) (hdx : s.regs.rdx.toBitVec.setWidth 32 = dg) :
    At 0 s (Post (if dg = 0 then 2 else 61) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hdx, BitVec.and_self]
      by_cases h : dg = 0
      · simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, show (dg == 0#32) = false from beq_eq_false_iff_ne.mpr h, Bool.not_false, ↓reduceIte,
          Kraken.Effects.All]
        kfin

/-- `jle` after `testl`: `sf || zf` is `x <= 0` (signed). -/
theorem le0_32 (nb : BitVec 32) : (nb.msb || nb == 0#32) = decide (nb.toInt ≤ 0) := by
  rw [BitVec.msb_eq_toInt]
  by_cases h : nb = 0#32
  · subst h; decide
  · have hz : (nb == 0#32) = false := by simpa using h
    have : nb.toInt ≠ 0 := fun e => h (BitVec.eq_of_toInt_eq (by simpa using e))
    rw [hz, Bool.or_false, decide_eq_decide]; omega

/-- Instructions 2-4: `eax = 1`; `n <= 0`? -/
theorem blk_n (s : MachineData) (nb : BitVec 32) (hcx : s.regs.rcx.toBitVec.setWidth 32 = nb) :
    At 2 s (Post (if nb.toInt ≤ 0 then 63 else 5) { s.regs with rax := .ofBitVec 1#64 } s.zmms s.dmem s.df) := by
  have key := le0_32 nb
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hcx, BitVec.and_self]
      generalize nb.msb = b at *
      sym =>
        kstep 1
        tactic =>
          simp only [show (b != false) = b by cases b <;> rfl, key]
          by_cases h : nb.toInt ≤ 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 5-8: `rcx = n` (zero-extended), `i = ex = nnt = 0`. -/
theorem blk_init (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    At 5 s (Post 9
      { s.regs with
          rcx := .ofBitVec (BitVec.ofNat 64 n), rax := .ofBitVec 0, r8 := .ofBitVec 0, r9 := .ofBitVec 0 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    tactic =>
      knorm [hcx, BitVec.xor_self, BitVec.setWidth_zero, setWidth_ofNat' n (by omega)]
      kfin

/-- Instructions 62-64 (`.L7`): `return 0`. -/
theorem blk_ret0 (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 61 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rax := .ofBitVec 0, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instruction 64 (`.L8`): `ret`. -/
theorem blk_ret (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 63 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions 24-25: `return 1`. -/
theorem blk_ret1a (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 24 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rax := .ofBitVec 1#64, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions 32-33: `return 1`. -/
theorem blk_ret1b (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 32 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rax := .ofBitVec 1#64, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions 59-60: `return 1`. -/
theorem blk_ret1c (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 59 s (fun u => u.pc = ra ∧
      u.data.regs = { s.regs with rax := .ofBitVec 1#64, rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions 14-15 (`cmpl %esi, OFF(%rdi,%rax,4)`; `jg`): `ptn[i + 0] > level`? -/
theorem blk_c0 (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 4 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (i + 0))) 4 = some (x.toNat : Int)) :
    At 13 s (Post (if lv.toInt < x.toInt then 40 else 15) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrax]; exact kread (by rw [← hld]; simp)
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 16-17 (`cmpl %esi, OFF(%rdi,%rax,4)`; `jg`): `ptn[i + 1] > level`? -/
theorem blk_c1 (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 4 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (i + 1))) 4 = some (x.toNat : Int)) :
    At 15 s (Post (if lv.toInt < x.toInt then 38 else 17) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrax]; exact kread (by rw [← hld, addr_off A i 1 4 (by decide)])
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 18-19 (`cmpl %esi, OFF(%rdi,%rax,4)`; `jg`): `ptn[i + 2] > level`? -/
theorem blk_c2 (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 4 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (i + 2))) 4 = some (x.toNat : Int)) :
    At 17 s (Post (if lv.toInt < x.toInt then 36 else 19) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrax]; exact kread (by rw [← hld, addr_off A i 2 8 (by decide)])
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 20-21 (`cmpl %esi, OFF(%rdi,%rax,4)`; `jg`): `ptn[i + 3] > level`? -/
theorem blk_c3 (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 4 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (i + 3))) 4 = some (x.toNat : Int)) :
    At 19 s (Post (if lv.toInt < x.toInt then 34 else 21) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrax]; exact kread (by rw [← hld, addr_off A i 3 12 (by decide)])
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 10-12 (`.L14`): `rdx = i + 4`; fewer than 4 left (`i + 4 > n`, unsigned)? -/
theorem blk_sing (s : MachineData) (i n : Nat) (hi : i + 4 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 9 s (Post (if n < i + 4 then 26 else 13) { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (i + 4)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hrcx, show BitVec.ofNat 64 i + BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 (i + 4) by
        rw [BitVec.ofNat_add]; rfl]
      rw [ja64 _ _ (by omega) (by omega)]
      by_cases h : n < i + 4
      · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 22-24: `i += 4`; `i != n`? -/
theorem blk_adv (s : MachineData) (i n : Nat) (hi : i + 4 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 4)) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 21 s (Post (if i + 4 = n then 24 else 9) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 4)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrdx, hrcx]
      rw [sub_beq0 _ _ (by omega) (by omega)]
      by_cases h : i + 4 = n
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 27-28 (`.L9`) (`cmpl %esi, OFF(%rdi,%rax,4)`; `jg`): `ptn[i + 0] > level`? -/
theorem blk_tail (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (i : Nat) (hi : i + 1 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (i + 0))) 4 = some (x.toNat : Int)) :
    At 26 s (Post (if lv.toInt < x.toInt then 40 else 29) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdi, hrax]; exact kread (by rw [← hld]; simp)
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin


/-- Instructions 29-31: `++i`; `i != n`? -/
theorem blk_tnext (s : MachineData) (i n : Nat) (hi : i + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 29 s (Post (if i + 1 = n then 32 else 26) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hrcx, succ64, succ64', toNat_ofNat64 i (by omega)]
      rw [sub_beq0 _ _ (by omega) (by omega)]
      by_cases h : i + 1 = n
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instruction 35 (`.L13`): `++i`. -/
theorem blk_inc34 (s : MachineData) (i : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) :
    At 34 s (Post 36 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, succ64, succ64']
      kfin

/-- Instruction 37 (`.L12`): `++i`. -/
theorem blk_inc36 (s : MachineData) (i : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) :
    At 36 s (Post 38 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, succ64, succ64']
      kfin

/-- Instruction 39 (`.L11`): `++i`. -/
theorem blk_inc38 (s : MachineData) (i : Nat) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) :
    At 38 s (Post 40 { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [hrax, succ64, succ64']
      kfin

/-- Instruction 41 (`.L10`): `start = i`. -/
theorem blk_nt (s : MachineData) :
    At 40 s (Post 42 { s.regs with rdx := s.regs.rax } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      kfin

/-- Instructions 43-45 (`.L15`): `++j`; `ptn[j] > level`? -/
theorem blk_in (s : MachineData) (A : BitVec 64) (lv x : BitVec 32) (j : Nat) (hj : j + 1 < 2 ^ 62)
    (hrdi : s.regs.rdi.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = lv)
    (hld : Mem.loadInt s.dmem (A + BitVec.ofNat 64 (4 * (j + 1))) 4 = some (x.toNat : Int)) :
    At 42 s (Post (if lv.toInt < x.toInt then 42 else 46) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (j + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case hread => tactic => knorm [hrdi, hrax, succ64, succ64', toNat_ofNat64 j (by omega)]; exact kread hld
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hrsi, hrax, succ64, succ64', ofInt_toNat32]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 46-52: `ex += end - start`, `++nnt`; `ex - nnt <= 1`? -/
theorem blk_end (s : MachineData) (e st ex nnt : Nat) (hst : st ≤ e) (hex : ex + (e - st) < 2 ^ 31)
    (hnn : nnt + 1 ≤ ex + (e - st)) (he : e < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 e) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 st)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 ex) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 nnt) :
    At 46 s (Post (if ex + (e - st) - (nnt + 1) ≤ 1 then 55 else 53)
      { s.regs with
          r8 := .ofBitVec (BitVec.ofNat 64 (ex + (e - st))), r9 := .ofBitVec (BitVec.ofNat 64 (nnt + 1)),
          rdx := .ofBitVec (BitVec.ofNat 64 (ex + (e - st) - (nnt + 1))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 7
    tactic =>
      knorm [hrax, hrdx, hr8, hr9]
      have e1 : BitVec.ofNat 32 e + BitVec.ofNat 32 ex = BitVec.ofNat 32 (e + ex) := (BitVec.ofNat_add _ _).symm
      have e2 := sub32 (e + ex) st (by omega) (by omega)
      have e3 := sub32 (e + ex - st) (nnt + 1) (by omega) (by omega)
      simp only [sw_ofNat, sw32_64', succ32, e1, e2, e3]
      have e4 := sub32 (ex + (e - st)) (nnt + 1) (by omega) (by omega)
      have hv : e + ex - st - (nnt + 1) = ex + (e - st) - (nnt + 1) := by omega
      have hv' : e + ex - st = ex + (e - st) := by omega
      simp only [succ32', hv, hv']
      simp only [e4]
      rw [le32' _ _ _ 1 rfl (by decide), toInt_ofNat32 _ (by omega)]
      by_cases h : ex + (e - st) - (nnt + 1) ≤ 1
      · simp only [show ((ex + (e - st) - (nnt + 1) : Nat) : Int) ≤ 1 by omega, decide_true,
          ↓reduceIte, Kraken.Effects.All, h]
        kfin
      · simp only [show ¬ ((ex + (e - st) - (nnt + 1) : Nat) : Int) ≤ 1 by omega, decide_false,
          ↓reduceIte, Kraken.Effects.All, h, Bool.false_eq_true]
        kfin

/-- Instructions 53-54: `ex > 4`? -/
theorem blk_4 (s : MachineData) (x : Nat) (hx : x < 2 ^ 31) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 x) :
    At 53 s (Post (if 4 < x then 61 else 55) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8]
      rw [sw_ofNat, g32' _ _ _ 4 rfl (by decide), toInt_ofNat32 _ hx]
      by_cases h : 4 < x
      · simp only [show (4 : Int) < x by omega, decide_true, ↓reduceIte, Kraken.Effects.All, h]
        kfin
      · simp only [show ¬ (4 : Int) < x by omega, decide_false, ↓reduceIte, Kraken.Effects.All, h,
          Bool.false_eq_true]
        kfin

/-- Instructions 56-58 (`.L16`): `i = end + 1`; `i != n`? -/
theorem blk_ok (s : MachineData) (e n : Nat) (he : e + 1 < 2 ^ 62) (hn : n < 2 ^ 62)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 e) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n) :
    At 55 s (Post (if e + 1 = n then 59 else 9) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (e + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      knorm [hrax, hrcx, succ64, succ64', toNat_ofNat64 e (by omega)]
      rw [sub_beq0 _ _ (by omega) (by omega)]
      by_cases h : e + 1 = n
      · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

end NautyVerified.Hybrid.CaAsm
