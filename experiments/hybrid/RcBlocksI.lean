import RcImg

/-!
# Main-loop blocks for any loop state

`RcBlocksB`/`C`/`D` state the main loop's blocks for small natural values. After a callee,
`*numcells`, `hint` and `maxpos` are any `int`s and `longcode` any natural number, so the
blocks that read them are restated here: `blk_head'` (`*numcells` any `int`), `blk_mash'`,
`blk_end'`, `rc_end'` (`longcode` any natural: `MASH` reads its low 15 bits), `blk_rt'`,
`blk_rc'` (the callee's `hint`/`maxpos` sign-extended), `blk_cells'` (`hint`, `maxpos` any
registers).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (bit mash)
set_option linter.deprecated false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

variable [Kraken.WellFormedLayout rc]

omit [Kraken.WellFormedLayout rc] in
theorem mash_mod64 (L x : Nat) : mash L x = mash (L % 2 ^ 64) x := by
  unfold mash
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have e : (L ^^^ 27421) % 2 ^ 15 = (L % 2 ^ 64 ^^^ 27421) % 2 ^ 15 := by
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_mod_of_dvd L (by decide : 2 ^ 15 ∣ 2 ^ 64)]
  rw [Nat.add_mod, e, ← Nat.add_mod]

omit [Kraken.WellFormedLayout rc] in
/-- `MASH` in 64 bits for any `longcode`. -/
theorem rc_mash_bv' (L x : Nat) (hx : x < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x + (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) =
      BitVec.ofNat 64 (mash L x) := by
  rw [mash_mod64, show BitVec.ofNat 64 L = BitVec.ofNat 64 (L % 2 ^ 64) from BitVec.eq_of_toNat_eq (by simp)]
  have hL : L % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  generalize L % 2 ^ 64 = L' at hL ⊢
  apply BitVec.eq_of_toNat_eq
  have hxor : L' ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow hL (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt hL,
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

/-- Instructions 131-133 for any `*numcells = c`: leave for `R21` (262) if `c ≥ n`. -/
theorem blk_head' (s : MachineData) (A NC : BitVec 64) (c : BitVec 32) (n : Nat) (hn : n < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 n)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some (c.toNat : Int)) :
    At 130 s (Post (if (n : Int) ≤ c.toInt then 262 else 134) { s.regs with rax := .ofBitVec NC } s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h24
    kstep 1
    case hread => tactic => knorm []; exact kread hnc
    kstep 0
    tactic =>
      khide hS
      sym =>
        kstep 1
        tactic =>
          rw [← hS]
          knorm [hr15, ofInt_toNat32, setWidth_ofNat n (by omega)]
          rw [ge32' _ _ _ _ rfl rfl, toInt_ofNat32 _ hn]
          by_cases h : (n : Int) ≤ c.toInt
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            kfin
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            kfin

/-- `blk_mash` for any `longcode`. Instructions 185-190 (`R27`): `longcode = MASH(longcode, split1 + split2)`; a trivial cell
    (`split2 = split1`) falls through to 167, else to `R29` (201). -/
theorem blk_mash' (s : MachineData) (c d L : Nat) (hcd : c + d < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 d)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L) :
    At 184 s (Post (if d = c then 191 else 201)
      { s.regs with
          rax := .ofBitVec (BitVec.ofNat 64 (c + d)), rbp := .ofBitVec (BitVec.ofNat 64 (mash L (c + d))) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 6
    tactic =>
      knorm [hrcx, hrdx, hrbp, rc_lea1, rc_mash_bv' L (c + d) (by omega), rc_beq_sub d c (by omega) (by omega)]
      by_cases h : d = c
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

/-- Instructions 197-200 for any callee `hint = y`. -/
theorem blk_rt' (s : MachineData) (A : BitVec 64) (y : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h400 : Mem.loadInt s.dmem (A + 400#64) 4 = some (y.toNat : Int)) :
    At 197 s (Post 130
      { s.regs with
          rsp := .ofBitVec (s.regs.rsp.toBitVec - 8#64), rbp := s.regs.rax, r12 := .ofBitVec (y.signExtend 64) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 2
    kstep 1
    case hread => tactic => knorm [hrbx]; exact kread h400
    kstep 1
    tactic =>
      knorm [ofInt_toNat32]
      kfin

/-- Instructions 257-261 for any callee `hint = y`, `maxpos = z`. -/
theorem blk_rc' (s : MachineData) (A : BitVec 64) (y z : BitVec 32)
    (hrbx : s.regs.rbx.toBitVec = A)
    (h308 : Mem.loadInt s.dmem (A + 308#64) 4 = some (y.toNat : Int))
    (h312 : Mem.loadInt s.dmem (A + 312#64) 4 = some (z.toNat : Int)) :
    At 257 s (Post 130
      { s.regs with
          rsp := .ofBitVec (s.regs.rsp.toBitVec - 8#64), rbp := s.regs.rax, r12 := .ofBitVec (y.signExtend 64),
          r13 := .ofBitVec (z.signExtend 64) }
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
      knorm [ofInt_toNat32]
      kfin

/-- `blk_cells` for any `hint`, `maxpos` registers: `wn -= wlo`, `MASH`, the cells struct's varying
    fields, `rdi = &cells`, `rsp += 8` (the `call` pushes it back). -/
theorem blk_cells' (s : MachineData) (A : BitVec 64) (H MP : BitVec 64) (a k c d L : Nat) (hak : a ≤ k) (hk : k < 2 ^ 31)
    (hcd : c ≤ d) (hd : d < 2 ^ 31) (hL : L < 2 ^ 63)
    (hrbx : s.regs.rbx.toBitVec = A) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 a)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 c) (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 d)
    (hr12 : s.regs.r12.toBitVec = H) (hr13 : s.regs.r13.toBitVec = MP)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h300 : (Mem.loadInt s.dmem (A + 300#64) 4).isSome) (h304 : (Mem.loadInt s.dmem (A + 304#64) 4).isSome)
    (h308 : (Mem.loadInt s.dmem (A + 308#64) 4).isSome) (h312 : (Mem.loadInt s.dmem (A + 312#64) 4).isSome)
    (h320 : (Mem.loadInt s.dmem (A + 320#64) 8).isSome) :
    At 241 s (Post 256
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 (k - a)), rcx := .ofBitVec (BitVec.ofNat 64 (d - c + 1)),
          rbp := .ofBitVec (BitVec.ofNat 64 (mash L (d - c + 1))),
          rdi := .ofBitVec (A + 216#64), rsp := .ofBitVec (s.regs.rsp.toBitVec + 8#64) }
      s.zmms
      (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem
        (A + 300#64) 4 (BitVec.ofNat 32 a).toInt) (A + 304#64) 4 (BitVec.ofNat 32 (k - a)).toInt)
        (A + 308#64) 4 (H.setWidth 32).toInt) (A + 312#64) 4 (MP.setWidth 32).toInt)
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
            (rfl : BitVec.ofInt 64 (Int64.toInt 300) = 300#64), (rfl : BitVec.ofInt 64 (Int64.toInt 304) = 304#64),
            (rfl : BitVec.ofInt 64 (Int64.toInt 308) = 308#64), (rfl : BitVec.ofInt 64 (Int64.toInt 312) = 312#64),
            (rfl : BitVec.ofInt 64 (Int64.toInt 320) = 320#64)]
          kfin
          all_goals rfl

set_option maxRecDepth 20000 in
/-- Instructions 263-270 (`.Lend`): `longcode = MASH(longcode, *numcells)` in `rbp` and `rax`;
    `CLEANUP` if it is `32767`. -/
theorem blk_end' (s : MachineData) (A NC : BitVec 64) (L c : Nat) (hc : c < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec = A) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 L)
    (h24 : Mem.loadInt s.dmem (A + 24#64) 8 = some (NC.toNat : Int))
    (hnc : Mem.loadInt s.dmem NC 4 = some ((BitVec.ofNat 32 c).toNat : Int)) :
    At 262 s (Post (if mash L c = 32767 then 271 else 272)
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
      knorm [hrbx, hrbp, ofInt_toNat32, signExtend_ofNat c hc, rc_mash_bv' L c (by omega)]
      have hm := mash_lt L c
      rw [beq_sub64 _ 32767 (by omega) (by omega)]
      by_cases h : mash L c = 32767
      · simp only [h, decide_true, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Kraken.Effects.All]
        kfin

/-- Instructions 262-324: `longcode = MASH(longcode, *numcells)`, `CLEANUP`, restore, zero the
    scratch and return `CLEANUP(longcode)` in `rax`. -/
theorem rc_end' (s : MachineData) (A NC b0 b1 b2 b3 b4 b5 : BitVec 64) (ra : _root_.Int64) (L c : Nat)
    (hc : c < 2 ^ 31)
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
    At 262 s (fun u => u.pc = ra ∧
      u.data.regs =
        { s.regs with
            rax := .ofBitVec (BitVec.ofNat 64 (mash L c % 32767)),
            rdi := .ofBitVec A, rcx := .ofBitVec 0, rbx := .ofBitVec b0, rbp := .ofBitVec b1,
            r12 := .ofBitVec b2, r13 := .ofBitVec b3, r14 := .ofBitVec b4, r15 := .ofBitVec b5,
            rsp := s.regs.rsp + 8 } ∧
      u.data.dmem = scratchZero (Mem.storeInt s.dmem s.regs.rsp.toBitVec 8 ra.toBitVec.toInt) A ∧
      u.data.df = s.df) := by
  have hm := mash_lt L c
  have h1 := blk_end' s A NC L c hc hrbx hrbp h24 hnc
  have tail : ∀ d : MachineData, d.regs = { s.regs with rax := .ofBitVec (BitVec.ofNat 64 (mash L c % 32767)), rbp := .ofBitVec (BitVec.ofNat 64 (mash L c)) } → d.zmms = s.zmms → d.dmem = s.dmem → d.df = s.df →
      At 272 d (fun u => u.pc = ra ∧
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
