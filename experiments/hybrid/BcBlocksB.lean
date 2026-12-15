import BcBlocksA

/-!
# Blocks of `bestcell_core`: the clear, the cache, the `v2` loop head and the argmax

Instructions 37-71 (`bucket[0 .. nnt) = 0`, `workperm[nnt + i] = lab[workperm[i]]`, the
`v2` loop set-up, its test and the path choice) and 225-241 (the first argmax).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout bc]

/-- Instructions 38-42: `xmm8 = xmm9 = -1` (the branch forms first), `r14 = bucket`, `i = 0`. -/
theorem blk_cells (s : MachineData) (A BK : BitVec 64) (hA : s.regs.rdi.toBitVec = A)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (BK.toNat : Int)) :
    At 37 s (Post 43 { s.regs with rax := .ofBitVec 0, r14 := .ofBitVec BK }
      { s.zmms with zmm8 := vx 18446744073709551615#64, zmm9 := vx 18446744073709551615#64 } s.dmem s.df) := by
  unfold At
  sym =>
    kstep 4
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    tactic =>
      knorm [ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 44-47: `bucket[i] = 0`, `++i`; continue if `i < nnt`. -/
theorem blk_zero (s : MachineData) (BK : BitVec 64) (i t : Nat) (hi : i + 1 < 2 ^ 62) (ht : t < 2 ^ 62)
    (hr14 : s.regs.r14.toBitVec = BK) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t)
    (hm : (Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 43 s (Post (if i + 1 < t then 43 else 48) { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (BK + BitVec.ofNat 64 (4 * i)) 4 0) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    case mapped => tactic => knorm [hr14, hrax]; exact hm
    kstep 3
    tactic =>
      knorm [hr14, hrax, hr9, e, e']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < t
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 48-50: `r15 = lab`, `r10 = workperm + nnt`, `i = 0`. -/
theorem blk_lab (s : MachineData) (A LAB WP : BitVec 64) (t : Nat) (hA : s.regs.rdi.toBitVec = A)
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (hr11 : s.regs.r11.toBitVec = WP) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t) :
    At 48 s (Post 51
      { s.regs with
          rax := .ofBitVec 0, r15 := .ofBitVec LAB, r10 := .ofBitVec (WP + BitVec.ofNat 64 (4 * t)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h8
    kstep 2
    tactic =>
      knorm [hr11, hr9, ofInt_toNat, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 52-57: `workperm[nnt + i] = lab[workperm[i]]`, `++i`; continue if `i < nnt`. -/
theorem blk_cache (s : MachineData) (WP LAB : BitVec 64) (i t v : Nat) (y : BitVec 32) (hi : i + 1 < 2 ^ 62)
    (ht : t < 2 ^ 62) (hv : v < 2 ^ 31)
    (hr11 : s.regs.r11.toBitVec = WP) (hr15 : s.regs.r15.toBitVec = LAB)
    (hr10 : s.regs.r10.toBitVec = WP + BitVec.ofNat 64 (4 * t))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t)
    (hw : Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofNat 32 v).toNat : Int))
    (hl : Mem.loadInt s.dmem (LAB + BitVec.ofNat 64 (4 * v)) 4 = some (y.toNat : Int))
    (hm : (Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 51 s (Post (if i + 1 < t then 51 else 58)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (i + 1)), rcx := .ofBitVec (y.setWidth 64) }
      s.zmms (Mem.storeInt s.dmem (WP + BitVec.ofNat 64 (4 * t) + BitVec.ofNat 64 (4 * i)) 4 y.toInt) s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    case hread => tactic => knorm [hr11, hrax]; exact kread hw
    kstep 1
    case hread => tactic => knorm [hr15, ofInt_toNat32, signExtend_ofNat v hv]; exact kread hl
    kstep 1
    case mapped => tactic => knorm [hr10, hrax]; exact hm
    kstep 3
    tactic =>
      knorm [hr10, hrax, hr9, e, e', ofInt_toNat32, sw32_64']
      rw [l64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : i + 1 < t
      · simp only [h, decide_true, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_lt, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 58-62: `r12 = m`, `r13 = g`, `v2 = 1`, `r10 += 4`, `r14 += 4`. -/
theorem blk_v2init (s : MachineData) (A G : BitVec 64) (m : Nat) (hm : m < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A)
    (h52 : Mem.loadInt s.dmem (A + 52#64) 4 = some ((BitVec.ofNat 32 m).toNat : Int))
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int)) :
    At 58 s (Post 63
      { s.regs with
          r12 := .ofBitVec (BitVec.ofNat 64 m), r13 := .ofBitVec G, r8 := .ofBitVec 1#64,
          r10 := .ofBitVec (s.regs.r10.toBitVec + 4#64), r14 := .ofBitVec (s.regs.r14.toBitVec + 4#64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h52
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h0
    kstep 3
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, signExtend_ofNat m hm]
      kfin


/-- Instructions 64-65: leave the `v2` loop if `v2 ≥ nnt`. -/
theorem blk_v2 (s : MachineData) (v t : Nat) (hv : v < 2 ^ 62) (ht : t < 2 ^ 62)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 v) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t) :
    At 63 s (Post (if t ≤ v then 419 else 66) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hr8, hr9]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : t ≤ v
      · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 66-71: `s = workperm[v2]`; the window path if `ptn[s + 1] > level`. -/
theorem blk_round (s : MachineData) (A WP PT : BitVec 64) (lv x : BitVec 32) (v i : Nat) (hi : i < 2 ^ 31)
    (hA : s.regs.rdi.toBitVec = A) (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 v)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (WP.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 4 = some (lv.toNat : Int))
    (hw : Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * v)) 4 = some ((BitVec.ofNat 32 i).toNat : Int))
    (hp : Mem.loadInt s.dmem (PT + BitVec.ofNat 64 (4 * (i + 1))) 4 = some (x.toNat : Int)) :
    At 66 s (Post (if lv.toInt < x.toInt then 234 else 72)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 i), rdx := .ofBitVec PT, rcx := .ofBitVec (lv.setWidth 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  have ea : PT + BitVec.ofNat 64 (4 * i) + 4#64 = PT + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hr8]; exact kread hw
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h16
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h48
    kstep 1
    case hread => tactic =>
      knorm [ofInt_toNat32, signExtend_ofNat i hi, show BitVec.ofInt 64 (4 : Int64).toInt = 4#64 by decide, ea]
      exact kread hp
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [ofInt_toNat, ofInt_toNat32, sw32_64', signExtend_ofNat i hi]
          rw [g32' _ _ _ _ rfl rfl]
          by_cases h : lv.toInt < x.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-! ## The argmax -/

/-- Instructions 420-423: `r14 = bucket`, `v1 = 0`, `best = bucket[0]`, `i = 1`. -/
theorem blk_best (s : MachineData) (A BK : BitVec 64) (x : BitVec 32) (hA : s.regs.rdi.toBitVec = A)
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (BK.toNat : Int))
    (hb : Mem.loadInt s.dmem BK 4 = some (x.toNat : Int)) :
    At 419 s (Post 424
      { s.regs with
          r14 := .ofBitVec BK, rcx := .ofBitVec 0, rdx := .ofBitVec (x.setWidth 64), rax := .ofBitVec 1#64 }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h40
    kstep 1
    kstep 1
    case hread => tactic => knorm [ofInt_toNat]; exact kread hb
    kstep 1
    tactic =>
      knorm [ofInt_toNat, ofInt_toNat32, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

/-- Instructions 425-426: leave the argmax if `i ≥ nnt`. -/
theorem blk_maxtest (s : MachineData) (i t : Nat) (hi : i < 2 ^ 62) (ht : t < 2 ^ 62)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 t) :
    At 424 s (Post (if t ≤ i then 433 else 427) s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm [hrax, hr9]
      rw [ge64' _ _ _ _ rfl rfl, toInt_ofNat64 _ (by omega), toInt_ofNat64 _ (by omega)]
      by_cases h : t ≤ i
      · simp only [h, decide_true, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 427-432: if `bucket[i] > best`, `v1 = i` and `best = bucket[i]`; `++i`. -/
theorem blk_maxbody (s : MachineData) (BK : BitVec 64) (b y : BitVec 32) (i : Nat) (hi : i + 1 < 2 ^ 62)
    (hr14 : s.regs.r14.toBitVec = BK) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrdx : s.regs.rdx.toBitVec = b.setWidth 64)
    (hy : Mem.loadInt s.dmem (BK + BitVec.ofNat 64 (4 * i)) 4 = some (y.toNat : Int)) :
    At 427 s (Post 424
      { s.regs with
          rsi := .ofBitVec (y.setWidth 64),
          rcx := if b.toInt < y.toInt then .ofBitVec (BitVec.ofNat 64 i) else s.regs.rcx,
          rdx := .ofBitVec ((if b.toInt < y.toInt then y else b).setWidth 64),
          rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  have e : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have e' : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  sym =>
    kstep 1
    case hread => tactic => knorm [hr14, hrax]; exact kread hy
    kstep 5
    tactic =>
      knorm [hrax, hrdx, e, e', ofInt_toNat32, sw32_64']
      rw [g32' _ _ _ _ rfl rfl]
      by_cases h : b.toInt < y.toInt
      · simp only [h, decide_true, ↓reduceIte]
        kfin
      · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]
        kfin

/-- Instructions 434-435: the result `workperm[v1]`. -/
theorem blk_found (s : MachineData) (A WP : BitVec 64) (x : BitVec 32) (v : Nat)
    (hA : s.regs.rdi.toBitVec = A) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (WP.toNat : Int))
    (hw : Mem.loadInt s.dmem (WP + BitVec.ofNat 64 (4 * v)) 4 = some (x.toNat : Int)) :
    At 433 s (Post 436 { s.regs with rax := .ofBitVec (x.signExtend 64) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hA]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hrcx]; exact kread hw
    kstep 0
    tactic =>
      knorm [ofInt_toNat32]
      kfin

end NautyVerified.Hybrid.BcAsm
