import RcBlocksA

/-!
# Blocks of `refine_core`: the inner structs' constant fields

Instructions 68-105, in four pieces (`blk_in1` .. `blk_in4`): each field of `nv_ref` is
copied to `struct nv_cells` (`A + 216`) and `struct nv_triv` (`A + 328`); then
`longcode = *numcells`, `hint = maxpos = 0`, `r14 = active`, on to `.Lloop` (106).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout rc]

/-- Instructions 68-79: `g, lab, ptn, numcells` to both structs. -/
def in1Mem (m : DataMem) (A G LAB PT NC : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt
    (Mem.storeInt m (A + 216#64) 8 G.toInt) (A + 328#64) 8 G.toInt) (A + 224#64) 8 LAB.toInt)
    (A + 336#64) 8 LAB.toInt) (A + 232#64) 8 PT.toInt) (A + 344#64) 8 PT.toInt) (A + 240#64) 8 NC.toInt)
    (A + 352#64) 8 NC.toInt

set_option maxRecDepth 40000 in
theorem blk_in1 (s : MachineData) (A G LAB PT NC : BitVec 64)
    (hrbx : s.regs.rbx.toBitVec = A)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int)) :
    At 68 s (Post 80 { s.regs with rax := .ofBitVec NC } s.zmms (in1Mem s.dmem A G LAB PT NC) s.df) := by
  unfold At in1Mem
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h0
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h8
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h16
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h24
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrbx, ofInt_toNat]
      kfin

/-- Instructions 80-92: `count, active` to both structs, `workset` to `cells`, `bucket` to both,
    `workperm` to `cells`. -/
def in2Mem (m : DataMem) (A CNT ACT WS BK WP : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt
    (Mem.storeInt m (A + 248#64) 8 CNT.toInt) (A + 360#64) 8 CNT.toInt) (A + 256#64) 8 ACT.toInt)
    (A + 368#64) 8 ACT.toInt) (A + 264#64) 8 WS.toInt) (A + 272#64) 8 BK.toInt) (A + 376#64) 8 BK.toInt)
    (A + 280#64) 8 WP.toInt

set_option maxRecDepth 40000 in
theorem blk_in2 (s : MachineData) (A CNT ACT WS BK WP : BitVec 64)
    (hrbx : s.regs.rbx.toBitVec = A)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (CNT.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (WS.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (BK.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int)) :
    At 80 s (Post 93 { s.regs with rax := .ofBitVec WP } s.zmms (in2Mem s.dmem A CNT ACT WS BK WP) s.df) := by
  unfold At in2Mem
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h32
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h40
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h48
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h56
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h64
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrbx, ofInt_toNat]
      kfin

/-- Instructions 93-100: `level, m, n` to both structs. -/
def in3Mem (m : DataMem) (A : BitVec 64) (lv mm : BitVec 32) (n : Nat) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt
    (Mem.storeInt m (A + 288#64) 4 lv.toInt) (A + 384#64) 4 lv.toInt) (A + 292#64) 4 mm.toInt)
    (A + 388#64) 4 mm.toInt) (A + 296#64) 4 (BitVec.ofNat 32 n).toInt) (A + 392#64) 4 (BitVec.ofNat 32 n).toInt

set_option maxRecDepth 40000 in
theorem blk_in3 (s : MachineData) (A : BitVec 64) (lv mm : BitVec 32) (n : Nat) (hn : n < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (lv.toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some (mm.toNat : Int)) :
    At 93 s (Post 101 { s.regs with rax := .ofBitVec (mm.setWidth 64) } s.zmms (in3Mem s.dmem A lv mm n) s.df) := by
  unfold At in3Mem
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h72
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case hread => tactic => knorm [hrbx]; simp (disch := decide) only [load_store_off']; exact kread h76
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrbx]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrbx, hr15, ofInt_toNat32, sw32_64r, setWidth_ofNat n (by omega)]
      kfin

set_option maxRecDepth 40000 in
/-- Instructions 101-105: `longcode = *numcells` (sign-extended), `hint = maxpos = 0`,
    `r14 = active`. -/
theorem blk_in4 (s : MachineData) (A NC ACT : BitVec 64) (nc : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some (nc.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int)) :
    At 101 s (Post 106
      { s.regs with
          rax := .ofBitVec NC, rbp := .ofBitVec (nc.signExtend 64), r12 := .ofBitVec 0, r13 := .ofBitVec 0,
          r14 := .ofBitVec ACT }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread hnc
    kstep 3
    case hread => tactic => knorm [hrbx]; exact kread h40
    kstep 0
    tactic =>
      knorm [hrbx, ofInt_toNat, ofInt_toNat32, BitVec.xor_self, BitVec.setWidth_zero]
      kfin

end NautyVerified.Hybrid.RcAsm
