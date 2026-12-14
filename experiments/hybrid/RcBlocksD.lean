import RcBlocksA

/-!
# Blocks of `refine_core`: the end

Instructions 238-300 (`.Lend`): `longcode = MASH(longcode, *numcells)`, `CLEANUP`, the return
address back in `[RSP]`, the callee-saved registers restored from the save area, the scratch
`[A + 88, A + 416)` zeroed, and `ret`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineCells
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable [Kraken.WellFormedLayout rc]

omit [Kraken.WellFormedLayout rc] in
theorem mash_rc (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x + (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) =
      BitVec.ofNat 64 (mash L x) := by
  apply BitVec.eq_of_toNat_eq
  have hxor : L ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

omit [Kraken.WellFormedLayout rc] in
theorem mash_lt (L x : Nat) : mash L x < 32768 := by
  unfold mash
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxRecDepth 20000 in
/-- Instructions 239-246 (`.Lend`): `longcode = MASH(longcode, *numcells)` in `rbp` and `rax`;
    `CLEANUP` if it is `32767`. -/
theorem blk_end (s : MachineData) (A NC : BitVec 64) (L c : Nat) (hL : L < 2 ^ 63) (hc : c < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 238 s (Post (if mash L c = 32767 then 247 else 248)
      { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (mash L c)), rbp := .ofBitVec (BitVec.ofNat 64 (mash L c)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h24
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread hnc
    kstep 6
    tactic =>
      knorm [hrbx, hrbp, ofInt_toNat32, signExtend_ofNat c hc, mash_rc L c hL hc]
      have hm := mash_lt L c
      rw [beq_sub64 _ 32767 (by omega) (by omega)]
      by_cases h : mash L c = 32767
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

set_option maxRecDepth 20000 in
/-- Instruction 247: `CLEANUP(32767) = 0`. -/
theorem blk_cleanup (s : MachineData) :
    At 247 s (Post 248 { s.regs with rax := .ofBitVec 0 } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm [BitVec.xor_self, BitVec.setWidth_zero]
      kfin

omit [Kraken.WellFormedLayout rc] in
/-- An 8-byte store inside the scratch `[A + 88, A + 416)` misses a slot outside it. -/
theorem slot_miss (m : DataMem) (A x S : BitVec 64) (v : Int) (k : Nat)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (S + BitVec.ofNat 64 j))
    (hx : 88 ≤ x.toNat ∧ x.toNat + k ≤ 416) :
    Mem.loadInt (Mem.storeInt m (A + x) k v) S 8 = Mem.loadInt m S 8 := by
  apply load_store_apart _ _ _ _ _ _ (by omega)
  intro j hj
  apply Classical.byContradiction
  intro hlt
  have hlt : (S + BitVec.ofNat 64 j - (A + x)).toNat < k := by omega
  apply hout j hj
  unfold Inside
  generalize S + BitVec.ofNat 64 j = T at *
  bv_omega

omit [Kraken.WellFormedLayout rc] in
/-- A load inside the scratch misses a store to a slot outside it. -/
theorem scratch_miss (m : DataMem) (A x S : BitVec 64) (v : Int) (n : Nat)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (S + BitVec.ofNat 64 j))
    (hx : 88 ≤ x.toNat ∧ x.toNat + n ≤ 416) :
    Mem.loadInt (Mem.storeInt m S 8 v) (A + x) n = Mem.loadInt m (A + x) n := by
  apply load_store_apart _ _ _ _ _ _ (by omega)
  intro j hj
  apply Classical.byContradiction
  intro hlt
  have hlt : (A + x + BitVec.ofNat 64 j - S).toNat < 8 := by omega
  apply hout _ hlt
  unfold Inside
  have e : S + BitVec.ofNat 64 (A + x + BitVec.ofNat 64 j - S).toNat - (A + 88#64) =
      BitVec.ofNat 64 (x.toNat - 88 + j) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  rw [e, BitVec.toNat_ofNat]
  omega

/-- Instructions 259-272: scratch words `A + 88` .. `A + 192` zeroed. -/
def zAMem (m : DataMem) (A : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m (A + 88#64) 8 0) (A + 96#64) 8 0) (A + 104#64) 8 0) (A + 112#64) 8 0) (A + 120#64) 8 0) (A + 128#64) 8 0) (A + 136#64) 8 0) (A + 144#64) 8 0) (A + 152#64) 8 0) (A + 160#64) 8 0) (A + 168#64) 8 0) (A + 176#64) 8 0) (A + 184#64) 8 0) (A + 192#64) 8 0

set_option maxRecDepth 40000 in
theorem blk_zA (s : MachineData) (A : BitVec 64) (hrdi : s.regs.rdi.toBitVec = A)
    (hrcx : s.regs.rcx.toBitVec = 0)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome) :
    At 259 s (Post 273 s.regs s.zmms (zAMem s.dmem A) s.df) := by
  unfold At zAMem
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrdi, hrcx]
      kfin

/-- Instructions 273-286: scratch words `A + 200` .. `A + 304` zeroed. -/
def zBMem (m : DataMem) (A : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m (A + 200#64) 8 0) (A + 208#64) 8 0) (A + 216#64) 8 0) (A + 224#64) 8 0) (A + 232#64) 8 0) (A + 240#64) 8 0) (A + 248#64) 8 0) (A + 256#64) 8 0) (A + 264#64) 8 0) (A + 272#64) 8 0) (A + 280#64) 8 0) (A + 288#64) 8 0) (A + 296#64) 8 0) (A + 304#64) 8 0

set_option maxRecDepth 40000 in
theorem blk_zB (s : MachineData) (A : BitVec 64) (hrdi : s.regs.rdi.toBitVec = A)
    (hrcx : s.regs.rcx.toBitVec = 0)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome) :
    At 273 s (Post 287 s.regs s.zmms (zBMem s.dmem A) s.df) := by
  unfold At zBMem
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrdi, hrcx]
      kfin

/-- Instructions 287-299: scratch words `A + 312` .. `A + 408` zeroed. -/
def zCMem (m : DataMem) (A : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m (A + 312#64) 8 0) (A + 320#64) 8 0) (A + 328#64) 8 0) (A + 336#64) 8 0) (A + 344#64) 8 0) (A + 352#64) 8 0) (A + 360#64) 8 0) (A + 368#64) 8 0) (A + 376#64) 8 0) (A + 384#64) 8 0) (A + 392#64) 8 0) (A + 400#64) 8 0) (A + 408#64) 8 0

set_option maxRecDepth 40000 in
theorem blk_zC (s : MachineData) (A : BitVec 64) (hrdi : s.regs.rdi.toBitVec = A)
    (hrcx : s.regs.rcx.toBitVec = 0)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome) :
    At 287 s (Post 300 s.regs s.zmms (zCMem s.dmem A) s.df) := by
  unfold At zCMem
  sym =>
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 1
    case mapped => tactic => knorm [hrdi]; kmapped hscr
    kstep 0
    tactic =>
      knorm [hrdi, hrcx]
      kfin

/-- The scratch `[A + 88, A + 416)` zeroed by the 41 word stores of instructions 259-299. -/
def scratchZero (m : DataMem) (A : BitVec 64) : DataMem := zCMem (zBMem (zAMem m A) A) A

omit [Kraken.WellFormedLayout rc] in
theorem ret_load (m : DataMem) (A S : BitVec 64) (ra : _root_.Int64)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (S + BitVec.ofNat 64 j)) :
    Mem.loadInt (scratchZero (Mem.storeInt m S 8 ra.toBitVec.toInt) A) S 8 = some (ra.toBitVec.toNat : Int) := by
  unfold scratchZero zCMem zBMem zAMem
  simp (disch := decide) only [slot_miss _ _ _ _ _ _ hout]
  exact load_store_self _ _ _

set_option maxRecDepth 40000 in
/-- Instructions 249-258 (`.Lcode`): `rdi = A`, `[RSP] = save[0]`, the callee-saved registers
    back from the save area, `rcx = 0`. -/
theorem blk_restore (s : MachineData) (A b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hrbx : s.regs.rbx.toBitVec = A)
    (hslot : (Mem.loadInt s.dmem s.regs.rsp.toBitVec 8).isSome)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (s.regs.rsp.toBitVec + BitVec.ofNat 64 j))
    (h88 : Mem.loadInt s.dmem (A + 88#64) 8 = some (ra.toBitVec.toNat : Int))
    (h96 : Mem.loadInt s.dmem (A + 96#64) 8 = some (b0.toNat : Int))
    (h104 : Mem.loadInt s.dmem (A + 104#64) 8 = some (b1.toNat : Int))
    (h112 : Mem.loadInt s.dmem (A + 112#64) 8 = some (b2.toNat : Int))
    (h120 : Mem.loadInt s.dmem (A + 120#64) 8 = some (b3.toNat : Int))
    (h128 : Mem.loadInt s.dmem (A + 128#64) 8 = some (b4.toNat : Int))
    (h136 : Mem.loadInt s.dmem (A + 136#64) 8 = some (b5.toNat : Int)) :
    At 248 s (Post 259
      { s.regs with
          rdi := .ofBitVec A, rcx := .ofBitVec 0, rbx := .ofBitVec b0, rbp := .ofBitVec b1,
          r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5 }
      s.zmms (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) s.df) := by
  unfold At
  sym =>
    kstep 2
    case hread => tactic => knorm [hrbx]; exact kread h88
    kstep 1
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h96; decide
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h104; decide
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h112; decide
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h120; decide
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h128; decide
    kstep 1
    case hread => tactic => knorm [hrbx]; rw [scratch_miss _ _ _ _ _ _ hout]; exact kread h136; decide
    kstep 1
    tactic =>
      knorm [hrbx, BitVec.xor_self, BitVec.setWidth_zero, ofInt_toNat]
      kfin

set_option maxRecDepth 20000 in
/-- Instruction 300: `ret`. -/
theorem blk_ret (s : MachineData) (ra : _root_.Int64)
    (hret : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 300 s (fun u => u.pc = ra ∧ u.data.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = s.dmem ∧ u.data.df = s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic =>
      knorm []
      exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions 248-300: restore, zero the scratch, `ret` to `save[0]`. -/
theorem blk_exit (s : MachineData) (A b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64)
    (hrbx : s.regs.rbx.toBitVec = A)
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (hslot : (Mem.loadInt s.dmem s.regs.rsp.toBitVec 8).isSome)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (s.regs.rsp.toBitVec + BitVec.ofNat 64 j))
    (h88 : Mem.loadInt s.dmem (A + 88#64) 8 = some (ra.toBitVec.toNat : Int))
    (h96 : Mem.loadInt s.dmem (A + 96#64) 8 = some (b0.toNat : Int))
    (h104 : Mem.loadInt s.dmem (A + 104#64) 8 = some (b1.toNat : Int))
    (h112 : Mem.loadInt s.dmem (A + 112#64) 8 = some (b2.toNat : Int))
    (h120 : Mem.loadInt s.dmem (A + 120#64) 8 = some (b3.toNat : Int))
    (h128 : Mem.loadInt s.dmem (A + 128#64) 8 = some (b4.toNat : Int))
    (h136 : Mem.loadInt s.dmem (A + 136#64) 8 = some (b5.toNat : Int)) :
    At 248 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rdi := .ofBitVec A, rcx := .ofBitVec 0, rbx := .ofBitVec b0, rbp := .ofBitVec b1,
            r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) A ∧
      u.data.df = s.df) := by
  refine At.seq (blk_restore s A b0 b1 b2 b3 b4 b5 ra hrbx hslot hout h88 h96 h104 h112 h120 h128 h136)
    fun d1 r1 z1 m1 f1 => ?_
  have sc1 : (Mem.loadInt d1.dmem (A + BitVec.ofNat 64 88) 328).isSome := by rw [m1]; exact mapped_store hscr _ _ _
  refine At.seq (blk_zA d1 A (by rw [r1]) (by rw [r1]) sc1) fun d2 r2 z2 m2 f2 => ?_
  have sc2 : (Mem.loadInt d2.dmem (A + BitVec.ofNat 64 88) 328).isSome := by
    rw [m2]; unfold zAMem; repeat apply mapped_store
    exact sc1
  refine At.seq (blk_zB d2 A (by rw [r2, r1]) (by rw [r2, r1]) sc2) fun d3 r3 z3 m3 f3 => ?_
  have sc3 : (Mem.loadInt d3.dmem (A + BitVec.ofNat 64 88) 328).isSome := by
    rw [m3]; unfold zBMem; repeat apply mapped_store
    exact sc2
  refine At.seq (blk_zC d3 A (by rw [r3, r2, r1]) (by rw [r3, r2, r1]) sc3) fun d4 r4 z4 m4 f4 => ?_
  have e4 : d4.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) A := by
    rw [m4, m3, m2, m1]; rfl
  have hrsp : d4.regs.rsp = s.regs.rsp := by rw [r4, r3, r2, r1]
  have h5 := blk_ret d4 ra (by rw [e4, hrsp]; exact ret_load _ _ _ ra hout)
  unfold At at h5 ⊢
  refine eventually_trans _ _ _ _ h5 ?_
  rintro u ⟨hpc, hr, hm, hdf⟩
  refine Eventually.done _ ⟨hpc, ?_, by rw [hm, e4], by rw [hdf, f4, f3, f2, f1]⟩
  rw [hr, hrsp, r4, r3, r2, r1]

/-- Instructions 238-300: `longcode = MASH(longcode, *numcells)`, `CLEANUP`, restore, zero the
    scratch and return `CLEANUP(longcode)` in `rax`. -/
theorem rc_end (s : MachineData) (A NC b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64) (L c : Nat)
    (hL : L < 2 ^ 63) (hc : c < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some ((BitVec.ofNat 32 c).toNat : Int))
    (hscr : (Mem.loadInt s.dmem (A + BitVec.ofNat 64 88) 328).isSome)
    (hslot : (Mem.loadInt s.dmem s.regs.rsp.toBitVec 8).isSome)
    (hout : ∀ j < 8, ¬ Inside (A + 88#64) 328 (s.regs.rsp.toBitVec + BitVec.ofNat 64 j))
    (h88 : Mem.loadInt s.dmem (A + 88#64) 8 = some (ra.toBitVec.toNat : Int))
    (h96 : Mem.loadInt s.dmem (A + 96#64) 8 = some (b0.toNat : Int))
    (h104 : Mem.loadInt s.dmem (A + 104#64) 8 = some (b1.toNat : Int))
    (h112 : Mem.loadInt s.dmem (A + 112#64) 8 = some (b2.toNat : Int))
    (h120 : Mem.loadInt s.dmem (A + 120#64) 8 = some (b3.toNat : Int))
    (h128 : Mem.loadInt s.dmem (A + 128#64) 8 = some (b4.toNat : Int))
    (h136 : Mem.loadInt s.dmem (A + 136#64) 8 = some (b5.toNat : Int)) :
    At 238 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.ofNat 64 (mash L c % 32767)),
            rdi := .ofBitVec A, rcx := .ofBitVec 0, rbx := .ofBitVec b0, rbp := .ofBitVec b1,
            r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) A ∧
      u.data.df = s.df) := by
  have hm := mash_lt L c
  have h1 := blk_end s A NC L c hL hc hrbx hrbp h24 hnc
  have tail : ∀ d : MachineData, d.regs = { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (mash L c % 32767)), rbp := .ofBitVec (BitVec.ofNat 64 (mash L c)) } → d.zmms = s.zmms → d.dmem = s.dmem → d.df = s.df →
      At 248 d (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.ofNat 64 (mash L c % 32767)),
            rdi := .ofBitVec A, rcx := .ofBitVec 0, rbx := .ofBitVec b0, rbp := .ofBitVec b1,
            r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) A ∧
      u.data.df = s.df) := by
    intro d r z m f
    have e : d.regs.rsp = s.regs.rsp := by rw [r]
    have h2 := blk_exit d A b0 b1 b2 b3 b4 b5 ra (by rw [r]; exact hrbx) (by rw [m]; exact hscr)
      (by rw [m, e]; exact hslot) (by rw [e]; exact hout) (by rw [m]; exact h88) (by rw [m]; exact h96)
      (by rw [m]; exact h104) (by rw [m]; exact h112) (by rw [m]; exact h120) (by rw [m]; exact h128)
      (by rw [m]; exact h136)
    unfold At at h2 ⊢
    refine eventually_trans _ _ _ _ h2 ?_
    rintro u ⟨hpc, hr, hm', hdf⟩
    refine Eventually.done _ ⟨hpc, ?_, by rw [hm', m, e], by rw [hdf, f]⟩
    rw [hr, e, r]
  by_cases hx : mash L c = 32767
  · rw [if_pos hx] at h1
    refine At.seq h1 fun d r z m f => ?_
    refine At.seq (blk_cleanup d) fun d' r' z' m' f' => tail d' ?_ (by rw [z', z]) (by rw [m', m]) (by rw [f', f])
    rw [r', r, hx]; rfl
  · rw [if_neg hx] at h1
    refine At.seq h1 fun d r z m f => tail d ?_ z m f
    rw [r, Nat.mod_eq_of_lt (by omega)]

end NautyVerified.Hybrid.RcAsm
