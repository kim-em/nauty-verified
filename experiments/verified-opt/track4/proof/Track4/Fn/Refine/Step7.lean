import Track4.Fn.Refine.Step6

/-!
# `refine`'s step: the loop `L407f20`, and the nontrivial pass's set-up (indices 126 to 143)

`longcode = MASH(longcode, split2 - split1 + 1)`; the `jle` at index 135 (`0x407f6e`, to
`L408436`) is not taken: `n > 0` (`Fixed.n0`). Then `cell1 = 0` (slot `0x18`), `workperm`
(slot `0x78`), `bucket` (`r12`), `lab + 8` (slot `0xa8`).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

section A
variable [WellFormedLayout refineProg]

/-- The loop `L407f20`, by induction on `e + 1 - k`. -/
theorem sp_or (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e : Nat) (hF : Fixed t P ctx) (hrep : Rep P V st) (hsti : StI P st)
    (hen : e < P.n) (hlt : s1 < e) :
    ∀ (d k : Nat) (w : Nat → BitVec 64) (s : MachineData), e + 1 - k = d →
      sp_Or t P st V s1 e k w s →
      Eventually (step1 refineProg.toExecutable)
        (fun st' => st'.pc = refineProg.toExecutable.addrOf 126 ∧
          ∃ w', sp_O126 t P st V s1 e w' st'.data)
        ⟨s, refineProg.toExecutable.addrOf 114⟩ := by
  intro d
  induction d with
  | zero => intro k w s hd h; have := h.ke; omega
  | succ d ih => ?_
  intro k w s hd h
  refine eventually_trans _ _ _ _ (sp_or1 t P ctx st V s1 e k w s hF hrep hsti hen h) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, h1⟩
  obtain rfl : pc1 = _ := hpc1
  refine eventually_trans _ _ _ _ (sp_or_rom t P ctx st V s1 e k w d1 hF hsti hen h1) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, h2⟩
  obtain rfl : pc2 = _ := hpc2
  refine eventually_trans _ _ _ _ (sp_or2 t P ctx st V s1 e k w d2 hF hsti hen h2) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, h3⟩
  obtain rfl : pc3 = _ := hpc3
  refine eventually_trans _ _ _ _ (sp_or3 t P st V s1 e k _ d3 hF.nlt hen hlt h3) ?_
  rintro ⟨d4, pc4⟩ (⟨hpc4, hk, h4⟩ | ⟨hpc4, hk, h4⟩)
  · obtain rfl : pc4 = _ := hpc4
    exact ih (k + 1) _ d4 (by omega) h4
  · obtain rfl : pc4 = _ := hpc4
    exact .done _ ⟨rfl, _, h4⟩

end A

/-- The values at the nontrivial pass's entry. -/
def sp_V3 (P : RP) (V : BV) (s1 lc e : Nat) (w : Nat → BitVec 64) : BV :=
  { sp_W V s1 lc e w with
    fr := setF (setF (setF (setF (sp_W V s1 lc e w).fr .s50
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash lc (s1 + e))
        (e - s1 + 1))).toInt) .s18 0) .s78 P.pW.toInt) .sa8 (P.pl + 8#64).toInt }

theorem sp_mash2 (M1 a b : Nat) (hM : M1 < 2 ^ 31) (hab : a ≤ b) (hb : b < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (((BitVec.ofNat 64 M1 ^^^ 27421#64) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.ofNat 32 b - BitVec.ofNat 32 a) + 1#64))).toNat >>> 0) &&& 32767#32) =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash M1 (b - a + 1)) := by
  have hsub : BitVec.ofNat 32 b - BitVec.ofNat 32 a = BitVec.ofNat 32 (b - a) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub, Nat.shiftRight_zero]
  have hxl : M1 ^^^ 27421 < 2^31 := Nat.xor_lt_two_pow (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_xor, Hex.GraphIso.Nauty.mash, Nat.reduceMod, Nat.reducePow]
  simp only [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := M1) (by omega)]
  generalize M1 ^^^ 27421 = X at *
  omega

theorem sp_mash_lt (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 2 ^ 31 := by
  unfold Hex.GraphIso.Nauty.mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem sp_n32 {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 n == BitVec.zero 32) = false ∧ (BitVec.ofNat 32 n).msb = false := by
  refine ⟨?_, by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega⟩
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, BitVec.zero, BitVec.toNat_ofNat] at this
  simp at this
  omega

theorem sp_lo32s (x : BitVec 64) (a : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.ofNat 32 (x.toNat >>> 0) = BitVec.ofNat 32 a := by
  rw [Nat.shiftRight_zero, ← hx]
  apply BitVec.eq_of_toNat_eq
  simp

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- Index 126 to `L407fa0` (index 143). -/
theorem sp_126 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e : Nat) (w : Nat → BitVec 64) (s : MachineData) (hF : Fixed t P ctx)
    (hrip : sp_Rip fun j => refineProg.toExecutable.addrOf j)
    (hsti : StI P st) (hen : e < P.n) (hlt : s1 < e)
    (hfr : FrOk t P (sp_W V s1 st.longcode e w).fr)
    (h : sp_O126 t P st V s1 e w s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 143 ∧
        (st'.data.dmem =⋆ Body P (sp_V3 P V s1 st.longcode e w)) ∧
        Mach t P st'.data ∧
        st'.data.regs.r13.toBitVec = P.pS ∧ st'.data.regs.r12.toBitVec = P.pB ∧
        st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
      ⟨s, refineProg.toExecutable.addrOf 126⟩ := by
  have hm := h.mem
  have hrsp := h.mach.rsp
  have hn := hF.nlt
  have hn0 := hF.n0
  obtain ⟨F1, h1⟩ := fr_load hm .s50
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 5
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  first | simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All] | skip
  refine lp_ckpt fun s2 hs2 => ?_
  have hm2 : (s2.dmem =⋆ Body P { sp_W V s1 st.longcode e w with
      fr := setF (sp_W V s1 st.longcode e w).fr .s50 (BitVec.ofNat 64
        (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash st.longcode (s1 + e))
          (e - s1 + 1))).toInt }) ∧ Absent bitTbl 512 s2.dmem := by
    subst hs2
    refine sp_fst hm h.mach.absent .s50 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [hrsp]; rfl
    · sp_nz
      simp only [sp_W, sp_V2, setF_self, show RF.s50.width = 8 from rfl,
        ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
      rw [sp_r12lo _ _ h.keep.rbx, sp_lo32s _ _ h.keep.r14,
        show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
        sp_mash2 _ _ _ (sp_mash_lt _ _) (Nat.le_of_lt hlt) (by omega)]
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧
      s2.regs.r13 = s.regs.r13 ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨hm2', habs2⟩ := hm2
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by rw [e2.1]; exact hrsp
  obtain ⟨bs, F3, hbl, hbv, h3⟩ := lp_n_load hm2'
  have hn' : P.n < 2147483648 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    kaddr; rw [hrsp2]; laddr
  case h_len => exact hbl
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hbv]
  refine lp_ckpt fun s3 hs3 => ?_
  have hnb : BitVec.ofNat 32 ((BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs))).toNat >>> 0) =
      BitVec.ofNat 32 P.n := by
    rw [hbv, Nat.shiftRight_zero, lp_sw32', BitVec.ofInt_natCast]
  have hz := sp_n32 hn0 hn'
  have hzf : s3.status.zf = false := by
    subst hs3
    first | (sp_nz; rw [hnb, BitVec.and_self]; exact hz.1)
  have hsf : s3.status.sf = false := by
    subst hs3
    first | (sp_nz; rw [hnb, BitVec.and_self]; exact hz.2)
  have hof : s3.status.of = false := by
    subst hs3
    first | rfl
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = s2.dmem ∧
      s3.regs.r13 = s.regs.r13 ∧ s3.regs.r15 = s.regs.r15 := by
    subst hs3; exact ⟨e2.1, e2.2.1, e2.2.2.1, rfl, e2.2.2.2.1, e2.2.2.2.2⟩
  clear hs3
  sym => kstep 1; tactic =>
  simp only [hzf, hsf, hof, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  -- the statics and the frame's slots
  have hrsp3 : s3.regs.rsp.toBitVec = P.r - 248#64 := by rw [e3.1]; exact hrsp
  have hm3 : s3.dmem =⋆ Body P { sp_W V s1 st.longcode e w with
      fr := setF (sp_W V s1 st.longcode e w).fr .s50 (BitVec.ofNat 64
        (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash st.longcode (s1 + e))
          (e - s1 + 1))).toInt } := by rw [e3.2.2.2.1]; exact hm2'
  have habs3 : Absent bitTbl 512 s3.dmem := by rw [e3.2.2.2.1]; exact habs2
  obtain ⟨F4, h4⟩ := nb_load hm3 .workperm
  obtain ⟨F6, h6⟩ := fr_load hm3 .s18
  have r136 := hrip.r136
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, sp_rip_addr, r136]
    exact at_eq h4 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h6 ?_
    kaddr; rw [hrsp3]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  first | simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All] | skip
  refine lp_ckpt fun s4 hs4 => ?_
  have hm4 : (s4.dmem =⋆ Body P { sp_W V s1 st.longcode e w with
      fr := setF (setF (sp_W V s1 st.longcode e w).fr .s50 (BitVec.ofNat 64
        (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash st.longcode (s1 + e))
          (e - s1 + 1))).toInt) .s18 0 }) ∧ Absent bitTbl 512 s4.dmem := by
    subst hs4
    refine sp_fst hm3 habs3 .s18 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [hrsp3]; rfl
    · first | rfl | (sp_nz; rfl)
  have hrax4 : s4.regs.rax.toBitVec = P.pW := by
    subst hs4
    first
      | (sp_nz; rw [show naugraphR.width .workperm = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
          hF.nbW, sp_ptr])
  have e4 : s4.regs.rsp = s3.regs.rsp ∧ s4.df = s3.df ∧ s4.rom = s3.rom ∧
      s4.regs.r13 = s3.regs.r13 ∧ s4.regs.r15 = s3.regs.r15 := by
    subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs4
  have hrsp4 : s4.regs.rsp.toBitVec = P.r - 248#64 := by rw [e4.1]; exact hrsp3
  obtain ⟨F5, h5⟩ := nb_load hm4.1 .bucket
  obtain ⟨F7, h7⟩ := fr_load hm4.1 .s78
  have r138 := hrip.r138
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, sp_rip_addr, r138]
    exact at_eq h5 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h7 ?_
    kaddr; rw [hrsp4]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  first | simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All] | skip
  refine lp_ckpt fun s5 hs5 => ?_
  have hm5 : (s5.dmem =⋆ Body P { sp_W V s1 st.longcode e w with
      fr := setF (setF (setF (sp_W V s1 st.longcode e w).fr .s50 (BitVec.ofNat 64
        (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash st.longcode (s1 + e))
          (e - s1 + 1))).toInt) .s18 0) .s78 P.pW.toInt }) ∧ Absent bitTbl 512 s5.dmem := by
    subst hs5
    refine sp_fst hm4.1 hm4.2 .s78 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [hrsp4]; rfl
    · first | (rw [hrax4]) | (sp_nz; rw [hrax4])
  have hr12 : s5.regs.r12.toBitVec = P.pB := by
    subst hs5
    first
      | (sp_nz; rw [show naugraphR.width .bucket = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
          hF.nbB, sp_ptr])
  have e5 : s5.regs.rsp = s4.regs.rsp ∧ s5.df = s4.df ∧ s5.rom = s4.rom ∧
      s5.regs.r13 = s4.regs.r13 ∧ s5.regs.r15 = s4.regs.r15 := by
    subst hs5; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs5
  have hrsp5 : s5.regs.rsp.toBitVec = P.r - 248#64 := by rw [e5.1]; exact hrsp4
  obtain ⟨F8, h8⟩ := fr_load hm5.1 .s48
  obtain ⟨F9, h9⟩ := fr_load hm5.1 .sa8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h8 ?_
    kaddr; rw [hrsp5]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h9 ?_
    kaddr; rw [hrsp5]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  first | simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All] | skip
  refine lp_ckpt fun s6 hs6 => ?_
  have hm6 : (s6.dmem =⋆ Body P (sp_V3 P V s1 st.longcode e w)) ∧ Absent bitTbl 512 s6.dmem := by
    subst hs6
    refine sp_fst hm5.1 hm5.2 .sa8 _ ?_ _ rfl _ _ ?_
    · kaddr; rw [hrsp5]; rfl
    · first
        | (sp_nz; rw [show RF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl,
            setF_ne _ _ (show RF.s48 ≠ RF.s78 by decide), setF_ne _ _ (show RF.s48 ≠ RF.s18 by decide),
            setF_ne _ _ (show RF.s48 ≠ RF.s50 by decide), hfr.args.lab, BitVec.add_comm])
  have e6 : s6.regs.rsp = s5.regs.rsp ∧ s6.df = s5.df ∧ s6.rom = s5.rom ∧
      s6.regs.r13 = s5.regs.r13 ∧ s6.regs.r15 = s5.regs.r15 ∧ s6.regs.r12 = s5.regs.r12 := by
    subst hs6; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs6
  exact .done _ ⟨rfl, hm6.1, ⟨by rw [e6.1]; exact hrsp5,
    by rw [e6.2.1, e5.2.1, e4.2.1, e3.2.1]; exact h.mach.df,
    by rw [e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1]; exact h.mach.rom, hm6.2⟩,
    by rw [e6.2.2.2.1, e5.2.2.2.1, e4.2.2.2.1, e3.2.2.2.2.1]; exact h.keep.r13,
    by rw [e6.2.2.2.2.2]; exact hr12,
    by rw [e6.2.2.2.2.1, e5.2.2.2.2, e4.2.2.2.2, e3.2.2.2.2.2]; exact h.keep.r15⟩

end A

end Track4.Fn.RefineP
