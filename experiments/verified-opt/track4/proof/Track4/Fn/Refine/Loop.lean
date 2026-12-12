import Track4.Fn.Refine.Finish

/-!
# `refine`'s loop test: `L407df6` (the start) and `L408436` (after a pass)

Both read `*numcells` and compare it with `n` (the stack argument at `rsp + 0x118`): on to the
loop head `L407e5b` with `rax = bit[hint % 64]`, or to `L40871a`.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## The stack arguments `m` and `n` -/

theorem lp_stack_eq (P : RP) (V : BV) : (items P V)[14]'(by simp [items]) =
    StackArgs P.r P.pact P.pcode P.M P.n := rfl

/-- `n` (`rsp + 0x118` in the body): its low 4 bytes. -/
theorem lp_n_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.n : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 32#64)) ⋆ F) := by
  have h14 := body_get h 14 (by decide)
  rw [lp_stack_eq, StackArgs] at h14
  have e : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      StackInt (P.r + 32#64) P.n ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        cell 8 (P.r + 16) (ptr P.pcode) ⋆ StackInt (P.r + 24#64) P.M ⋆ rest P V 14) := by
    ac_rfl
  rw [e] at h14
  exact StackInt.load h14

/-- `m` (`rsp + 0x110` in the body): its low 4 bytes. -/
theorem lp_M_load {m : Mem 64} {P : RP} {V : BV} (h : m =⋆ Body P V) :
    ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 4 ∧
      BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 (P.M : Int) ∧
      (m =⋆ Eq (bs.At (P.r + 24#64)) ⋆ F) := by
  have h14 := body_get h 14 (by decide)
  rw [lp_stack_eq, StackArgs] at h14
  have e : cell 8 (P.r + 8) (ptr P.pact) ⋆ cell 8 (P.r + 16) (ptr P.pcode) ⋆
      StackInt (P.r + 24) P.M ⋆ StackInt (P.r + 32) P.n ⋆ rest P V 14 =
      StackInt (P.r + 24#64) P.M ⋆ (cell 8 (P.r + 8#64) (ptr P.pact) ⋆
        cell 8 (P.r + 16) (ptr P.pcode) ⋆ StackInt (P.r + 32#64) P.n ⋆ rest P V 14) := by
    ac_rfl
  rw [e] at h14
  exact StackInt.load h14

theorem lp_sext {x : Nat} (hx : x < 2147483648) :
    BitVec.signExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 hx, toInt_ofNat64 (by omega)]

theorem lp_sext' (x : BitVec 32) (hx : x.toNat < 2147483648) :
    BitVec.signExtend 64 x = BitVec.setWidth 64 x :=
  BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)

theorem lp_sw32' (x : BitVec 32) : BitVec.ofNat 32 (BitVec.setWidth 64 x).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

theorem lp_sw32 (x : Nat) : BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `jge` after `cmp b, a` (32-bit, both below `2^31`): `b ≤ a`. -/
theorem lp_jge (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ==
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
        (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = decide (b ≤ a) := by
  rw [toInt_ofNat32 ha, toInt_ofNat32 hb]
  by_cases h : b ≤ a
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, toInt_ofNat32 (by omega), BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_true h]
    have : ¬ 2 ^ 31 ≤ (a - b) % 2 ^ 32 := by omega
    simp [this]
    omega
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (2 ^ 32 - (b - a)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, BitVec.msb_eq_decide]
    have hti : (BitVec.ofNat 32 (2 ^ 32 - (b - a))).toInt = (a : Int) - b := by
      rw [BitVec.toInt_eq_toNat_bmod]; simp only [BitVec.toNat_ofNat]
      rw [Int.bmod_def]; omega
    rw [hti]
    simp only [BitVec.toNat_ofNat, decide_eq_false h]
    have : 2 ^ 31 ≤ (2 ^ 32 - (b - a)) % 2 ^ 32 := by omega
    simp [this]

/-- Close an address goal after `kaddr` by `toNat` arithmetic. -/
macro "laddr" : tactic => `(tactic| first
  | (rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
  | (try simp only [ofNat_toNat_shr0, BitVec.setWidth_eq, RF.off]
     apply BitVec.eq_of_toNat_eq
     try simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
     omega))

theorem lp_sub_flags (L P : Nat) (hL : L < 2^31) (hP : P < 2^31) :
    (BitVec.ofNat 32 L - BitVec.ofNat 32 P).msb = decide (L < P) ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P).toInt !=
      (BitVec.ofNat 32 L).toInt - (BitVec.ofNat 32 P).toInt) = false := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    by_cases h : L < P
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  · rw [bne_eq_false_iff_eq]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat]
    split <;> split <;> split <;> omega

theorem lp_and63 (h : Nat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 h)) &&& 63#32) =
      BitVec.ofNat 64 (h % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Name the current state (to state facts about it and continue from a variable). -/
theorem lp_ckpt {exe : Kraken.Executable Instr ConstExpr} {Q : MachineState → Prop}
    {d : MachineData} {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) Q ⟨s', pc⟩) :
    Eventually (step1 exe) Q ⟨d, pc⟩ := h d rfl

/-- The pass end's result, at the addresses `A`. -/
def PEPost (t : MachineData) (P : RP) (st : RefineSt P.n) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 66 ∧ st.numcells < P.n ∧ ∃ V, Head t P st V st'.data) ∨
  (st'.pc = A 656 ∧ P.n ≤ st.numcells ∧ ∃ V, Fin t P st V st'.data)

theorem lp_bit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4250528) = cellAddr 8 bitTbl j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4250528 = 4250528 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4250528 : Int) = 4250528#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

section R
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `mov bit(,%rax,8), %rax; jmp L407e5b`: `rax = bit[hint % 64]`. -/
theorem pe_rom (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P ctx) (hat2 : At t P V s) (hrep : Rep P V st)
    (hsti : StI P st) (hlt : st.numcells < P.n)
    (hrax3 : s.regs.rax.toBitVec = BitVec.ofNat 64 (st.hint % 64))
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (PEPost t P st fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 465⟩ := by
  have hj : st.hint % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax3, BitVec.setWidth_eq]
    rw [lp_bit_addr hj]
    exact loadInt_none (by decide) (hat2.mach.absent (8 * (st.hint % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax3, BitVec.setWidth_eq]
    rw [lp_bit_addr hj, hat2.mach.rom]
    exact hF.bit _ hj
  kstep 1
  tactic =>
  refine .done _ (Or.inl ⟨rfl, hlt, V, ⟨⟨hat2.mach.rsp, hat2.mach.df, hat2.mach.rom,
    hat2.mach.absent⟩, hat2.fr, hat2.mem⟩, hrep, hsti, hlt, ?_, hr15⟩)
  simp (config := { zetaDelta := true }) only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

end R

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L408436` in `refineProg`. -/
theorem pe_prog (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P ctx) (hO : Out t P st V s) :
    Eventually (step1 refineProg.toExecutable)
      (PEPost t P st fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 458⟩ := by
  have hm := hO.at_.mem
  have hrsp := hO.at_.mach.rsp
  obtain ⟨F1, h1⟩ := fr_load hm .sa0
  have h2 := nc_load hm
  obtain ⟨bs, F3, hbl, hbv, h3⟩ := lp_n_load hm
  have hnc : st.numcells < 2147483648 := by have := hO.sti.nc; have := hF.nlt; omega
  have hn : P.n < 2147483648 := by have := hF.nlt; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; simp only [RF.width]; rw [ofInt_ofBytes_toBytes 64 8 rfl, hO.at_.fr.args.nc]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hbv,
    ofInt_ofBytes_toBytes 32 4 rfl, hO.rep.nc]
  rw [lp_sext' _ (by simp only [BitVec.toNat_ofInt]; omega)]
  simp only [lp_sw32', BitVec.ofInt_natCast]
  refine lp_ckpt fun s2 hs2 => ?_
  have hfl := lp_sub_flags st.numcells P.n hnc hn
  have hsf : s2.status.sf = decide (st.numcells < P.n) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, lp_sw32']
    exact hfl.1
  have hof : s2.status.of = false := by
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, lp_sw32']
    first | exact hfl.2
  have hrax : s2.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells := by
    subst hs2
    show BitVec.setWidth 64 (BitVec.ofNat 32 st.numcells) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hat2 : At t P V s2 :=
    ⟨⟨by rw [e2.1]; exact hrsp, by rw [e2.2.1]; exact hO.at_.mach.df,
      by rw [e2.2.2.1]; exact hO.at_.mach.rom, by rw [e2.2.2.2.1]; exact hO.at_.mach.absent⟩,
      hO.at_.fr, by rw [e2.2.2.2.1]; exact hm⟩
  have hr15 : s2.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [e2.2.2.2.2]; exact hO.r15
  clear hs2 e2
  by_cases hlt : st.numcells < P.n
  · have hsf' : s2.status.sf = true := by rw [hsf]; exact decide_eq_true hlt
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F4, h4⟩ := fr_load hat2.mem .s70
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h4 ?_
      kaddr; rw [hat2.mach.rsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    refine lp_ckpt fun s3 hs3 => ?_
    have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (st.hint % 64) := by
      subst hs3
      simp (config := { zetaDelta := true }) only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl,
        hO.rep.hint, ofNat_toNat_shr0, BitVec.setWidth_eq, lp_sw32']
      first
        | exact lp_and63 _
    have e3 : s3.regs.rsp = s2.regs.rsp ∧ s3.df = s2.df ∧ s3.rom = s2.rom ∧
        s3.dmem = s2.dmem ∧ s3.regs.r15 = s2.regs.r15 := by
      subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs3
    have hat3 : At t P V s3 :=
      ⟨⟨by rw [e3.1]; exact hat2.mach.rsp, by rw [e3.2.1]; exact hat2.mach.df,
        by rw [e3.2.2.1]; exact hat2.mach.rom, by rw [e3.2.2.2.1]; exact hat2.mach.absent⟩,
        hat2.fr, by rw [e3.2.2.2.1]; exact hat2.mem⟩
    exact pe_rom t P ctx st V s3 hF hat3 hO.rep hO.sti hlt hrax3 (by rw [e3.2.2.2.2]; exact hr15)
  · have hsf' : s2.status.sf = false := by rw [hsf]; exact decide_eq_false hlt
    sym => kstep 1; tactic =>
    simp only [hsf', hof, show (false == false) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨rfl, by omega, V, hat2, hO.rep, hO.sti, hrax⟩)

end A

/-- **`L408436`** in the dense program. -/
theorem segPassEnd : SegPassEnd := by
  intro t P ctx st V s hF hO
  have := xfer (PEPost t P st) 458 (by omega) s fun {_} => pe_prog t P ctx st V s hF hO
  exact this

end Track4.Fn.RefineP
