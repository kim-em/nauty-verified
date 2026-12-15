import RcBlocksA

/-!
# Blocks of `refine_core`: the inner structs' constant fields

Instructions 123-161, in four pieces (`blk_in1` .. `blk_in4`): each field of `nv_ref` is
copied to `struct nv_cells` (`A + 216`) and `struct nv_triv` (`A + 328`); then
`longcode = *numcells`, `hint = maxpos = 0`, `r14 = active`, on to `.Lloop` (162).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout rc]

/-- Instructions 123-135: `g, lab, ptn, numcells` to both structs. -/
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
    At 123 s (Post 136 { s.regs with rax := .ofBitVec NC } s.zmms (in1Mem s.dmem A G LAB PT NC) s.df) := by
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

/-- Instructions 136-148: `count, active` to both structs, `workset` to `cells`, `bucket` to both,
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
    At 136 s (Post 149 { s.regs with rax := .ofBitVec WP } s.zmms (in2Mem s.dmem A CNT ACT WS BK WP) s.df) := by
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

/-- Instructions 149-156: `level, m, n` to both structs. -/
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
    At 149 s (Post 157 { s.regs with rax := .ofBitVec (mm.setWidth 64) } s.zmms (in3Mem s.dmem A lv mm n) s.df) := by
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
/-- Instructions 157-161: `longcode = *numcells` (sign-extended), `hint = maxpos = 0`,
    `r14 = active`. -/
theorem blk_in4 (s : MachineData) (A NC ACT : BitVec 64) (nc : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some (nc.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int)) :
    At 157 s (Post 162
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

/-- The scratch after instructions 123-156. -/
def innerMem (m : DataMem) (A G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv mm : BitVec 32) (n : Nat) : DataMem :=
  in3Mem (in2Mem (in1Mem m A G LAB PT NC) A CNT ACT WS BK WP) A lv mm n

theorem mapped_in1 {m : DataMem} {a : BitVec 64} {k : Nat} (h : (Mem.loadInt m a k).isSome)
    (A G LAB PT NC : BitVec 64) : (Mem.loadInt (in1Mem m A G LAB PT NC) a k).isSome := by
  unfold in1Mem; repeat apply mapped_store
  exact h

theorem mapped_in2 {m : DataMem} {a : BitVec 64} {k : Nat} (h : (Mem.loadInt m a k).isSome)
    (A CNT ACT WS BK WP : BitVec 64) : (Mem.loadInt (in2Mem m A CNT ACT WS BK WP) a k).isSome := by
  unfold in2Mem; repeat apply mapped_store
  exact h

/-- Instructions 123-161: the inner structs' constant fields (`innerMem`), `longcode = *numcells`
    (sign-extended), `hint = maxpos = 0`, `r14 = active`; on to `.Lloop` (162). -/
theorem blk_inner (s : MachineData) (A G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv mm nc : BitVec 32) (n : Nat)
    (hn : n < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (h0 : Mem.loadInt s.dmem A 8 = some (G.toNat : Int))
    (h8 : Mem.loadInt s.dmem (A + 8#64) 8 = some (LAB.toNat : Int))
    (h16 : Mem.loadInt s.dmem (A + 16#64) 8 = some (PT.toNat : Int))
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (h32 : Mem.loadInt s.dmem (A + 32#64) 8 = some (CNT.toNat : Int))
    (h40 : Mem.loadInt s.dmem (A + 40#64) 8 = some (ACT.toNat : Int))
    (h48 : Mem.loadInt s.dmem (A + 48#64) 8 = some (WS.toNat : Int))
    (h56 : Mem.loadInt s.dmem (A + 56#64) 8 = some (BK.toNat : Int))
    (h64 : Mem.loadInt s.dmem (A + 64#64) 8 = some (WP.toNat : Int))
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (lv.toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some (mm.toNat : Int))
    (hnc : Mem.loadInt (innerMem s.dmem A G LAB PT NC CNT ACT WS BK WP lv mm n) NC 4 = some (nc.toNat : Int)) :
    At 123 s (Post 162
      { s.regs with
          rax := .ofBitVec NC, rbp := .ofBitVec (nc.signExtend 64), r12 := .ofBitVec 0, r13 := .ofBitVec 0,
          r14 := .ofBitVec ACT }
      s.zmms (innerMem s.dmem A G LAB PT NC CNT ACT WS BK WP lv mm n) s.df) := by
  refine At.seq (blk_in1 s A G LAB PT NC hrbx hscr h0 h8 h16 h24) fun d1 r1 z1 m1 f1 => ?_
  have l1 : ∀ (o : BitVec 64) (k : Nat), o.toNat + k ≤ 88 →
      Mem.loadInt d1.dmem (A + o) k = Mem.loadInt s.dmem (A + o) k := by
    intro o k hk
    rw [m1]; unfold in1Mem
    simp (disch := decide) only [load_store_hi _ _ _ _ _ _ _ hk]
  refine At.seq (blk_in2 d1 A CNT ACT WS BK WP (by rw [r1]; exact hrbx) (by rw [m1]; exact mapped_in1 hscr _ _ _ _ _)
    (by rw [l1 _ _ (by decide)]; exact h32) (by rw [l1 _ _ (by decide)]; exact h40)
    (by rw [l1 _ _ (by decide)]; exact h48) (by rw [l1 _ _ (by decide)]; exact h56)
    (by rw [l1 _ _ (by decide)]; exact h64)) fun d2 r2 z2 m2 f2 => ?_
  have l2 : ∀ (o : BitVec 64) (k : Nat), o.toNat + k ≤ 88 →
      Mem.loadInt d2.dmem (A + o) k = Mem.loadInt d1.dmem (A + o) k := by
    intro o k hk
    rw [m2]; unfold in2Mem
    simp (disch := decide) only [load_store_hi _ _ _ _ _ _ _ hk]
  refine At.seq (blk_in3 d2 A lv mm n hn (by rw [r2, r1]; exact hrbx) (by rw [r2, r1]; exact hr15)
    (by rw [m2, m1]; exact mapped_in2 (mapped_in1 hscr _ _ _ _ _) _ _ _ _ _ _)
    (by rw [l2 _ _ (by decide), l1 _ _ (by decide)]; exact h72)
    (by rw [l2 _ _ (by decide), l1 _ _ (by decide)]; exact h76)) fun d3 r3 z3 m3 f3 => ?_
  have l3 : ∀ (o : BitVec 64) (k : Nat), o.toNat + k ≤ 88 →
      Mem.loadInt d3.dmem (A + o) k = Mem.loadInt d2.dmem (A + o) k := by
    intro o k hk
    rw [m3]; unfold in3Mem
    simp (disch := decide) only [load_store_hi _ _ _ _ _ _ _ hk]
  have e3 : d3.dmem = innerMem s.dmem A G LAB PT NC CNT ACT WS BK WP lv mm n := by rw [m3, m2, m1]; rfl
  refine At.seq (blk_in4 d3 A NC ACT nc (by rw [r3, r2, r1]; exact hrbx)
    (by rw [l3 _ _ (by decide), l2 _ _ (by decide), l1 _ _ (by decide)]; exact h24) (by rw [e3]; exact hnc)
    (by rw [l3 _ _ (by decide), l2 _ _ (by decide), l1 _ _ (by decide)]; exact h40)) fun d4 r4 z4 m4 f4 => ?_
  exact Eventually.done _ ⟨rfl, by rw [r4, r3, r2, r1], by rw [z4, z3, z2, z1], by rw [m4, e3],
    by rw [f4, f3, f2, f1]⟩

end NautyVerified.Hybrid.RcAsm
