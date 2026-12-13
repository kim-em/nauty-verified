import Track4.Fn.T3Refine.Segs

/-!
# The trivial pass (region T): the machine invariant and value lemmas

`TvB t P v s fr d`: at a point of region T, `At`, `Loc`, Map T, and `rdi = gptr`, the row of the
splitter vertex `v`. The block lemmas of `TrivSetup`..`TrivCell` are in continuation form (as
track 4's `Fn/Refine/Trivial*`): a block's lemma takes the continuation at its exit(s) as a
`THide` hypothesis.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- `gptr = GRAPHROW(g, v, M)`. -/
def tvRow (P : TP) (v : Nat) : BitVec 64 := P.g + BitVec.ofNat 64 (8 * (P.M * v))

/-- Region T's invariant part (registers other than the loop variables). -/
structure TvB (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (d : MachineData) :
    Prop where
  at_ : At t P s fr d
  loc : Loc s fr
  mapT : MapT P d
  rdi : d.regs.rdi.toBitVec = tvRow P v

theorem TvB.congr {t : MachineData} {P : TP} {v : Nat} {s : St} {fr : SF → Int}
    {d d' : MachineData} (h : TvB t P v s fr d)
    (hsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) (hdi : d'.regs.rdi = d.regs.rdi) : TvB t P v s fr d' :=
  ⟨⟨hsp ▸ h.at_.rsp, hdf ▸ h.at_.df, hrom ▸ h.at_.rom, hm ▸ h.at_.mem, h.at_.fix⟩, h.loc,
    h.mapT.congr h12 h13 h14 h15 hbp, hdi ▸ h.rdi⟩

/-- Inside a nonsingleton cell `[cell1, cell2]` with `next`: `TvB` and `r8`, `r9`, `r10`. -/
structure TvC (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (d : MachineData) : Prop where
  b : TvB t P v s fr d
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2
  r10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next

theorem TvC.congr {t : MachineData} {P : TP} {v : Nat} {s : St} {fr : SF → Int}
    {cell1 cell2 : Nat} {next : Int} {d d' : MachineData} (h : TvC t P v s fr cell1 cell2 next d)
    (hsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) (hdi : d'.regs.rdi = d.regs.rdi)
    (h8 : d'.regs.r8 = d.regs.r8) (h9 : d'.regs.r9 = d.regs.r9) (h10 : d'.regs.r10 = d.regs.r10) :
    TvC t P v s fr cell1 cell2 next d' :=
  ⟨h.b.congr hsp hdf hrom hm h12 h13 h14 h15 hbp hdi, h8 ▸ h.r8, h9 ▸ h.r9, h10 ▸ h.r10⟩

/-- A `TvB` after a memory/model change: the new body and frame, the registers kept. -/
theorem TvB.mem {t : MachineData} {P : TP} {v : Nat} {s s' : St} {fr fr' : SF → Int}
    {d d' : MachineData} (h : TvB t P v s fr d) (hmem : d'.dmem =⋆ Body P s' fr')
    (hfix : FrFix t P fr') (hloc : Loc s' fr')
    (hsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) (hdi : d'.regs.rdi = d.regs.rdi) : TvB t P v s' fr' d' :=
  ⟨⟨hsp ▸ h.at_.rsp, hdf ▸ h.at_.df, hrom ▸ h.at_.rom, hmem, hfix⟩, hloc,
    h.mapT.congr h12 h13 h14 h15 hbp, hdi ▸ h.rdi⟩

theorem tv_toInt_ofInt64 {y : Int} (h1 : -2^63 ≤ y) (h2 : y < 2^63) : (BitVec.ofInt 64 y).toInt = y := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

/-- `movslq` of an `int` that is a non-negative `Nat`. -/
theorem tv_sx_nat {x : Int} {c : Nat} (hx : x = c) (hc : c < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) = BitVec.ofNat 64 c := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hx, BitVec.ofInt_natCast, signExtend_ofNat32 hc]

/-- `movslq` of an `int`. -/
theorem tv_sx_int {x : Int} (h1 : -2^31 ≤ x) (h2 : x < 2^31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) = BitVec.ofInt 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 h1 h2, tv_toInt_ofInt64 (by omega) (by omega)]

/-- The shift count of `shr %cl`: `cl` masked to six bits (track 4's `Nextelement.count_eq`). -/
theorem tv_cnt_eq (x : BitVec 64) : (BitVec.ofNat 8 (x.toNat >>> 0)).toNat &&& 63 = x.toNat % 64 := by
  rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, show (63 : Nat) = 2^6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem tv_shr6 {x : Nat} (hx : x < 2^63) : BitVec.ofNat 64 x >>> 6 = BitVec.ofNat 64 (x / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem tv_bit_eq (c : Nat) : (9223372036854775808#64) >>> (c % 64) = bit c := by
  rw [bit]; rfl

/-- `gptr + 8 q` is word `M v + q` of the graph. -/
theorem tv_gRow_addr (P : TP) (v q : Nat) (hq : q < 2^60) (hv : 8 * (P.M * v) < 2^63) :
    tvRow P v + BitVec.ofInt 64 ((BitVec.ofNat 64 q).toInt * ((8 : Nat) : Int)) =
      cellAddr 8 P.g (P.M * v + q) := by
  rw [idx_addrK 8 q (by omega), tvRow, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Nat.mul_add]

/-- `movl (mem), %eax; movl %eax, (mem')`: the stored `int`. -/
theorem tv_zx_val {x : Int} (hx : I32 x) :
    (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)))).toNat).toInt
      = x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
    BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt_ofInt32 (by have := hx.1; omega) hx.2]

/-- `movl %ecx, (mem)` with `rcx` an `int` sign-extended. -/
theorem tv_lo32_val {x : Int} (hx : I32 x) :
    (BitVec.ofNat 32 (BitVec.ofInt 64 x).toNat).toInt = x := by
  have h : BitVec.ofNat 32 (BitVec.ofInt 64 x).toNat = BitVec.ofInt 32 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
      show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl,
      show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl]
    have := hx.1; have := hx.2
    omega
  rw [h, toInt_ofInt32 (by have := hx.1; omega) hx.2]

theorem tv_zx_val' {x : Int} (hx : I32 x) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))))).toInt
      = x := by
  rw [← BitVec.ofNat_toNat]; exact tv_zx_val hx

theorem tv_lo32_val' {x : Int} (hx : I32 x) : (BitVec.setWidth 32 (BitVec.ofInt 64 x)).toInt = x := by
  rw [← BitVec.ofNat_toNat]; exact tv_lo32_val hx

theorem tv_ofNat_sub_one (c : Nat) : BitVec.ofNat 64 c - 1 = BitVec.ofInt 64 ((c : Int) - 1) := by
  rw [show (c : Int) - 1 = (c : Int) + (-1) by omega, BitVec.ofInt_add, BitVec.ofInt_natCast,
    BitVec.sub_eq_add_neg]
  rfl

/-- `xorq $MASHX; addq c; andl $32767` on `longcode` (the 32-bit `and` zero-extends). -/
theorem tv_mash_bv (lc c : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c + (BitVec.ofNat 64 lc ^^^ 27421#64))
      &&& 32767#32) = BitVec.ofNat 64 (mash lc c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, mash]
  rw [show (32767 : Nat) = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (32767 % 2 ^ 32 : Nat) = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [← Nat.xor_mod_two_pow]
  generalize lc ^^^ 27421 = y
  omega

theorem tv_mash_lt (l i : Nat) : mash l i < 32768 := by
  have := Nat.and_le_right (n := (l ^^^ 27421) + i) (m := 32767)
  simp only [mash]; omega

/-- `incl (mem)` on a non-negative `int` below `2^31 - 1`. -/
theorem tv_inc_val {x : Int} (h0 : 0 ≤ x) (h1 : x + 1 < 2147483648) :
    (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) + 1).toInt = x + 1 := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, show (1 : BitVec 32) = BitVec.ofInt 32 1 from rfl,
    ← BitVec.ofInt_add, toInt_ofInt32 (by omega) h1]

theorem tv_act_addr (r : BitVec 64) : r - 184#64 + BitVec.ofInt 64 (Int64.toInt 192) = r + 8#64 := by
  rw [show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]; bv_omega

theorem tv_ptr_val (p : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptrI p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ptrI, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

end Track3.Refine
