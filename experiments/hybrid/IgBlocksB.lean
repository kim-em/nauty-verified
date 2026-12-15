import IgBlocksA

/-!
# Blocks of `isautom_sg_core`: `RESETMARKS1` and the pointers of the row

`84` `L11` (load `marksz`), `90` `L17` (the clearing loop, from the top), `94` `L16`
(`val = 1`), `36` (the row's pointers and the parity of `di`).
-/

namespace NautyVerified.Hybrid.IgAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- A register restored from its parking place in an `xmm` register. -/
theorem unpark (x : BitVec 64) : BitVec.setWidth 64 (BitVec.ofNat 128 (BitVec.toNat (vx x))) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [vx, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem beq64 (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k == 0#64) = decide (k = 0) := by
  by_cases h : k = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 k ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this; simp at this; omega
    simp [this, h]

theorem m2 : BitVec.ofInt 64 (Int64.toInt (-2)) = 18446744073709551614#64 := by decide +kernel

theorem addr_m2 (M : BitVec 64) (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 62) :
    M + BitVec.ofNat 64 (2 * k) + BitVec.ofInt 64 (Int64.toInt (-2)) = M + BitVec.ofNat 64 (2 * (k - 1)) := by
  rw [m2, show 2 * k = 2 * (k - 1) + 2 by omega, BitVec.ofNat_add]
  bv_omega

theorem dec1 (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 64) : BitVec.ofNat 64 k - 1 = BitVec.ofNat 64 (k - 1) := by
  rw [show k = (k - 1) + 1 by omega, BitVec.ofNat_add, Nat.add_sub_cancel]
  bv_omega

theorem and1 (c : Nat) (hc : c < 2 ^ 64) : (BitVec.ofNat 64 c &&& 1#64 == 0#64) = decide (c % 2 = 0) := by
  have e : BitVec.ofNat 64 c &&& 1#64 = BitVec.ofNat 64 (c % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      show (1 % 2 ^ 64 : Nat) = 1 from rfl, Nat.and_one_is_mod, BitVec.toNat_ofNat]
    omega
  rw [e, beq64 _ (by omega)]

theorem beq32 (k : Nat) (hk : k < 2 ^ 32) : (BitVec.ofNat 32 k == 0#32) = decide (k = 0) := by
  by_cases h : k = 0
  · subst h; rfl
  · have : BitVec.ofNat 32 k ≠ 0#32 := by
      intro e; have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at this; simp at this; omega
    simp [this, h]

theorem dec32 (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) : BitVec.ofNat 32 k - 1 = BitVec.ofNat 32 (k - 1) := by
  rw [show k = (k - 1) + 1 by omega, BitVec.ofNat_add, Nat.add_sub_cancel]
  bv_omega

theorem sub2_32 (k : Nat) (hk1 : 2 ≤ k) (hk : k < 2 ^ 32) : BitVec.ofNat 32 k - 2#32 = BitVec.ofNat 32 (k - 2) := by
  rw [show k = (k - 2) + 2 by omega, BitVec.ofNat_add, Nat.add_sub_cancel]
  bv_omega

theorem ofNat16_u64 (x : UInt64) : BitVec.ofNat 16 x.toNat = x.toBitVec.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq; simp

variable [Kraken.WellFormedLayout ig]

/-- Instructions 85-89 (`L11`): `rdx = marksz`, `rsi = 0`; `marksz = 0`? -/
theorem blk_rst (s : MachineData) (A : BitVec 64) (k : Nat) (hk : k < 2 ^ 63) (hz6 : s.zmms.zmm6 = vx A)
    (hld : Mem.loadInt s.dmem (A + 40#64) 8 = some ((BitVec.ofNat 64 k).toNat : Int)) :
    At 84 s (Post (if k = 0 then 94 else 90)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 k), rsi := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hz6, vx_low]; exact kread hld
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hz6, vx_low, ofInt_toNat, BitVec.and_self, BitVec.xor_self, BitVec.setWidth_zero]
          rw [beq64 k (by omega)]
          by_cases h : k = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 91-93 (`L17`): `mark[k-1] = 0`, `--k`; `k = 0`? -/
theorem blk_clr (s : MachineData) (M : BitVec 64) (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 62)
    (hrbx : s.regs.rbx.toBitVec = M) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hrsi : s.regs.rsi.toBitVec = 0)
    (hmap : (Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * (k - 1))) 2).isSome) :
    At 90 s (Post (if k - 1 = 0 then 94 else 90)
      { s.regs with rdx := .ofBitVec (BitVec.ofNat 64 (k - 1)) } s.zmms
      (Mem.storeInt s.dmem (M + BitVec.ofNat 64 (2 * (k - 1))) 2 (0#16).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrbx, hrdx]; rw [addr_m2 M k hk1 (by omega)]; exact hmap
    kstep 1
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          have hsi : s.regs.rsi.toNat = 0 := by rw [← UInt64.toNat_toBitVec, hrsi]; rfl
          knorm [hrbx, hrdx, hsi, addr_m2 M k hk1 (by omega), dec1 k hk1 (by omega)]
          rw [beq64 (k - 1) (by omega)]
          by_cases h : k - 1 = 0
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

/-- Instructions 95-96 (`L16`): `val = 1`. -/
theorem blk_one (s : MachineData) :
    At 94 s (Post 33 { s.regs with r13 := .ofBitVec 1 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    tactic =>
      knorm []
      kfin

/-- Instructions 36-42: `rdx = e + v[i]`, `rsi = e + v[pi]`, `r14 = di`; `di` odd? -/
theorem blk_ptrs (s : MachineData) (V Ee : BitVec 64) (i pi vi vpi c : Nat)
    (hc : c < 2 ^ 31)
    (hr8 : s.regs.r8.toBitVec = V) (hr10 : s.regs.r10.toBitVec = Ee)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 i) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pi)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hli : Mem.loadInt s.dmem (V + BitVec.ofNat 64 (8 * i)) 8 = some ((BitVec.ofNat 64 vi).toNat : Int))
    (hlp : Mem.loadInt s.dmem (V + BitVec.ofNat 64 (8 * pi)) 8 = some ((BitVec.ofNat 64 vpi).toNat : Int)) :
    At 36 s (Post (if c % 2 = 0 then 49 else 43)
      { s.regs with
          rdx := .ofBitVec (Ee + BitVec.ofNat 64 (4 * vi)), rsi := .ofBitVec (Ee + BitVec.ofNat 64 (4 * vpi)),
          r14 := .ofBitVec (BitVec.ofNat 64 c) } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hr8, hr15]; exact kread hli
    kstep 2
    case hread => tactic => knorm [hr8, hrax]; exact kread hlp
    kstep 3
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hr8, hr10, hr15, hrax, hrcx, ofInt_toNat, setWidth_ofNat c (by omega),
            setWidth_ofNat' c (by omega)]
          rw [and1 c (by omega)]
          by_cases h : c % 2 = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 43-48: the odd first mark `mark[p[e[q]]] = val`; `--c = 0`? -/
theorem blk_m1 (s : MachineData) (Q Pp M : BitVec 64) (T : BitVec 16) (ex px c : Nat)
    (hex : ex < 2 ^ 31) (hpx : px < 2 ^ 31) (hc1 : 1 ≤ c) (hc : c < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = Q) (hr11 : s.regs.r11.toBitVec = Pp) (hrbx : s.regs.rbx.toBitVec = M)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hT : s.regs.r13.toBitVec.setWidth 16 = T)
    (hle : Mem.loadInt s.dmem Q 4 = some ((BitVec.ofNat 32 ex).toNat : Int))
    (hlp : Mem.loadInt s.dmem (Pp + BitVec.ofNat 64 (4 * ex)) 4 = some ((BitVec.ofNat 32 px).toNat : Int))
    (hmap : (Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * px)) 2).isSome) :
    At 43 s (Post (if c - 1 = 0 then 59 else 49)
      { s.regs with
          rdi := .ofBitVec (BitVec.ofNat 64 px), rdx := .ofBitVec (Q + 4), rcx := .ofBitVec (BitVec.ofNat 64 (c - 1)) }
      s.zmms (Mem.storeInt s.dmem (M + BitVec.ofNat 64 (2 * px)) 2 T.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdx]; exact kread hle
    kstep 1
    case hread => tactic => knorm [hr11, ofInt_toNat32, signExtend_ofNat ex hex]; exact kread hlp
    kstep 1
    case mapped => tactic => knorm [hrbx, ofInt_toNat32, signExtend_ofNat px hpx]; exact hmap
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hr11, hrbx, hrcx, ofInt_toNat32, signExtend_ofNat px hpx, signExtend_ofNat ex hex,
            setWidth_ofNat c (by omega), dec32 c hc1 (by omega), ofNat16_u64, hT, setWidth_ofNat' (c - 1) (by omega)]
          rw [beq32 (c - 1) (by omega)]
          by_cases h : c - 1 = 0
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- Instructions 50-58 (`L12`): two marks `mark[p[e[q]]] = mark[p[e[q+1]]] = val`; `(c -= 2) = 0`? -/
theorem blk_m2 (s : MachineData) (Q Pp M : BitVec 64) (T : BitVec 16) (ex0 ex1 px0 px1 c : Nat)
    (hex0 : ex0 < 2 ^ 31) (hex1 : ex1 < 2 ^ 31) (hpx0 : px0 < 2 ^ 31) (hpx1 : px1 < 2 ^ 31)
    (hc2 : 2 ≤ c) (hc : c < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = Q) (hr11 : s.regs.r11.toBitVec = Pp) (hrbx : s.regs.rbx.toBitVec = M)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hT : s.regs.r13.toBitVec.setWidth 16 = T)
    (hle0 : Mem.loadInt s.dmem Q 4 = some ((BitVec.ofNat 32 ex0).toNat : Int))
    (hle1 : Mem.loadInt s.dmem (Q + 4#64) 4 = some ((BitVec.ofNat 32 ex1).toNat : Int))
    (hlp0 : Mem.loadInt s.dmem (Pp + BitVec.ofNat 64 (4 * ex0)) 4 = some ((BitVec.ofNat 32 px0).toNat : Int))
    (hlp1 : Mem.loadInt s.dmem (Pp + BitVec.ofNat 64 (4 * ex1)) 4 = some ((BitVec.ofNat 32 px1).toNat : Int))
    (hmap0 : (Mem.loadInt s.dmem (M + BitVec.ofNat 64 (2 * px0)) 2).isSome)
    (hmap1 : (Mem.loadInt (Mem.storeInt s.dmem (M + BitVec.ofNat 64 (2 * px0)) 2 T.toInt)
      (M + BitVec.ofNat 64 (2 * px1)) 2).isSome) :
    At 49 s (Post (if c - 2 = 0 then 59 else 49)
      { s.regs with
          rdi := .ofBitVec (BitVec.ofNat 64 px0), rax := .ofBitVec (BitVec.ofNat 64 px1),
          rdx := .ofBitVec (Q + 8), rcx := .ofBitVec (BitVec.ofNat 64 (c - 2)) }
      s.zmms (Mem.storeInt (Mem.storeInt s.dmem (M + BitVec.ofNat 64 (2 * px0)) 2 T.toInt)
        (M + BitVec.ofNat 64 (2 * px1)) 2 T.toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrdx]; exact kread hle0
    kstep 1
    case hread => tactic => knorm [hrdx]; exact kread hle1
    kstep 1
    case hread => tactic => knorm [hr11, ofInt_toNat32, signExtend_ofNat ex0 hex0]; exact kread hlp0
    kstep 1
    case hread => tactic => knorm [hr11, ofInt_toNat32, signExtend_ofNat ex1 hex1]; exact kread hlp1
    kstep 1
    case mapped => tactic => knorm [hrbx, ofInt_toNat32, signExtend_ofNat px0 hpx0]; exact hmap0
    kstep 1
    case mapped => tactic =>
      knorm [hrbx, ofInt_toNat32, signExtend_ofNat px0 hpx0, signExtend_ofNat px1 hpx1, ofNat16_u64, hT]
      exact hmap1
    kstep 2
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrdx, hr11, hrbx, hrcx, ofInt_toNat32, signExtend_ofNat px0 hpx0, signExtend_ofNat ex0 hex0,
            signExtend_ofNat px1 hpx1, signExtend_ofNat ex1 hex1,
            setWidth_ofNat c (by omega), sub2_32 c hc2 (by omega), ofNat16_u64, hT,
            setWidth_ofNat' (c - 2) (by omega)]
          rw [beq32 (c - 2) (by omega)]
          by_cases h : c - 2 = 0
          · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
            kfin

end NautyVerified.Hybrid.IgAsm
