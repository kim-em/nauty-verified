import Track4.Fn.Refine.Step2

/-!
# `refine`'s step: `longcode = MASH(longcode, split1 + split2)` and the test `split1 == split2`

From `L407ece` (index 97) to the nontrivial pass's head (index 103). The `je` at index 102
(`0x407ee2`, to `L4084bd`) is not taken: the scan ended past `split1` (`sp_Exit.lt`).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- The values after `DELELEMENT` and `longcode = MASH(longcode, split1 + e)`. -/
def sp_V2 (V : BV) (s1 lc e : Nat) : BV :=
  { sp_V1 V s1 with fr := setF (sp_V1 V s1).fr .s50 (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc (s1 + e))).toInt }

/-- At index 103, the nontrivial splitter cell `split1 .. e`. -/
structure sp_N103 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e : Nat)
    (s : MachineData) : Prop where
  at_ : At t P (sp_V2 V s1 st.longcode e) s
  rep : Rep P (sp_V2 V s1 st.longcode e) (stepSt P.level s1 st)
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (e - 1)
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 s1
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)
  lt : s1 < e
  en : e < P.n
  ce : e = Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1

theorem sp_mash_nt (x y z : BitVec 64) (lc a b : Nat) (hx : x = BitVec.ofNat 64 lc ^^^ 27421#64)
    (hy : y.setWidth 32 = BitVec.ofNat 32 a) (hz : z = BitVec.ofNat 64 b) (hlc : lc < 2^31) :
    BitVec.setWidth 64 (BitVec.ofNat 32 ((x + BitVec.setWidth 64 (BitVec.setWidth 32
      (y + BitVec.ofInt 64 (z.toInt * ((1:Nat):Int))))).toNat >>> 0) &&& 32767#32) =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc (a + b)) := by
  rw [ofInt_toInt_mul, BitVec.ofInt_natCast, Nat.shiftRight_zero, BitVec.mul_one]
  have hy' : y.toNat % 2^32 = a % 2^32 := by
    have := congrArg BitVec.toNat hy
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  have hxl : lc ^^^ 27421 < 2^31 := Nat.xor_lt_two_pow (by omega) (by omega)
  subst hx hz
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_xor, Hex.GraphIso.Nauty.mash, Nat.reduceMod, Nat.reducePow]
  simp only [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := lc) (by omega)]
  generalize lc ^^^ 27421 = X at *
  omega

theorem sp_sw6432 (e : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 e) = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- Index 97 to 103. -/
theorem sp_97 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e : Nat) (s : MachineData) (hF : Fixed t P ctx) (hrep : Rep P V st)
    (hsti : StI P st) (h : sp_Exit t P st V s1 e s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf (min 103 709) ∧
        sp_N103 t P st V s1 e st'.data)
      ⟨s, refineProg.toExecutable.addrOf 97⟩ := by
  have hn := hF.nlt
  have hen := h.en
  have hlt := h.lt
  obtain ⟨F1, h1⟩ := fr_load h.at_.mem .s50
  have hlo : BitVec.ofNat 32 s.regs.r14.toNat = BitVec.ofNat 32 s1 := by
    rw [sp_lo32, h.r14]
  have hbx : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 e := by
    rw [sp_lo32, h.rbx]; apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [h.at_.mach.rsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  refine lp_ckpt fun s2 hs2 => ?_
  have hfl := sp_sub_flags s1 e (by omega) (by omega)
  have hzf : s2.status.zf = false := by
    subst hs2
    sp_nz
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, h.r14, h.rbx, sp_sw6432]
    rw [hfl.2.2]; exact decide_eq_false (by omega)
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧
      s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧ s2.regs.r14 = s.regs.r14 ∧
      s2.regs.rbp = s.regs.rbp ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm2 : (s2.dmem =⋆ Body P (sp_V2 V s1 st.longcode e)) ∧ Absent bitTbl 512 s2.dmem := by
    subst hs2
    refine sp_fst h.at_.mem h.at_.mach.absent .s50 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [h.at_.mach.rsp]; rfl
    · sp_nz
      rw [sp_mash_nt _ _ _ st.longcode s1 e h.rcx h.r14 h.rbx hsti.code]
  clear hs2
  sym => kstep 1; tactic =>
  simp only [hzf, Bool.false_eq_true, ↓reduceIte]
  first
    | refine .done _ ⟨rfl, ⟨⟨⟨by rw [e2.1]; exact h.at_.mach.rsp,
        by rw [e2.2.1]; exact h.at_.mach.df, by rw [e2.2.2.1]; exact h.at_.mach.rom, hm2.2⟩,
        sp_frok_set h.at_.fr .s50 _ (by decide), hm2.1⟩,
        ⟨hrep.lab, hrep.ptn, hrep.nc, sp_setRep_erase hrep.act _ rfl, ?_, ?_, ?_⟩,
        by rw [e2.2.2.2.1]; exact h.rbx, by rw [e2.2.2.2.2.1]; exact h.r12,
        by rw [e2.2.2.2.2.2.1]; exact h.r14, by rw [e2.2.2.2.2.2.2.1]; exact h.rbp,
        by rw [e2.2.2.2.2.2.2.2]; exact h.r15, h.lt, h.en, h.ce⟩⟩
  · simp only [sp_V2, setF_self, BitVec.ofInt_toInt, stepSt, ← h.ce]
  · simp only [sp_V2, sp_V1]; rw [setF_ne _ _ (by decide)]; exact hrep.hint
  · simp only [sp_V2, sp_V1]; rw [setF_ne _ _ (by decide)]; exact hrep.maxpos

end A

end Track4.Fn.RefineP
