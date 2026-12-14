import Track4.Sp.Fn.RefineSg.TrivD
import Track4.Sp.Fn.RefineSg.TrivB2

/-!
# `refine_sg`'s trivial pass, part E: after the scan (822-829)

`te_a`: slot `0x38 := hitcells`, longcode `:= MASH(longcode, hitcells)`; no touched cell ->
`PassEnd` (683); one -> the cell loop's set-up (830); more -> `sortints` (1140).
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

/-- The touched cell starts after the whole scan. -/
abbrev tT (P : RP) (st : RefineSt P.n) (split : Nat) : Array Nat :=
  (tsc P st split (P.g.degree st.lab[split]!)).2.1

/-- The fresh scratch after the scan: marks, vmarks of the scan, stamp `1`. -/
def tScr (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) : RefineSt P.n :=
  let r := tsc P st split (P.g.degree st.lab[split]!)
  { withScrX st W with marks := r.1, vmarks := r.2.2, stamp := 1 }

/-- The state the cell loop starts from: `tScr` hashed with the touched count. -/
def tInit (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) : RefineSt P.n :=
  (tScr P st split W).hash (tT P st split).size

theorem te_ss (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) :
    splitSingleton P.g P.level split (withScrX st W) =
      cellFold P.level 1 (sortCells (tT P st split)).toList (tInit P st split W) := by
  rw [NautyVerified.Proofs.Sparse.Refine.Trivial.splitSingleton_eq, scanAt_full]
  simp only [sortCells_size]
  rfl

theorem tInit_rep {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (split : Nat)
    (W : Nat → Int) : Rep P V (tInit P st split W) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

theorem tInit_lc (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int) :
    (tInit P st split W).longcode = Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size := rfl

/-- The low 15 bits of `(lc ^ 0x6b1d) + rcx` with `ecx = c`. -/
theorem te_mash (lc c : Nat) (r : BitVec 64) (hr : r.setWidth 32 = BitVec.ofNat 32 c) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (lc ^^^ 0x6b1d) + r) &&& 32767#32) =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash lc c) := by
  have hr' := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hr'
  apply BitVec.eq_of_toNat_eq
  unfold Hex.GraphIso.Nauty.mash
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 15 - 1 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The cell loop's set-up** (830), and (with `X` unsorted) the `sortints` call (1140):
`HITCELL[0, hitcells)` holds `X`. -/
structure TF (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (X : Array Nat)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  s08 : BitVec.ofInt 64 (V.fr .s08) =
    BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size)
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  s38 : Int.toBytes 4 (V.fr .s38) = Int.toBytes 4 ((tT P st split).size : Int)
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  sp : ScanP P.n (tsc P st split (P.g.degree st.lab[split]!))
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split (P.g.degree st.lab[split]!)).2.2
  w4 : W4Rel V.w4 X

theorem te_mash2 (lc c : Nat) (r : BitVec 64) (hr : r.setWidth 32 = BitVec.ofNat 32 c) :
    BitVec.ofNat 32 (r + BitVec.ofNat 64 (lc ^^^ 0x6b1d)).toNat &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc c) := by
  have hr' := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hr'
  apply BitVec.eq_of_toNat_eq
  unfold Hex.GraphIso.Nauty.mash
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 15 - 1 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem te_sub1 {c : Nat} (hc : c < 2 ^ 31) (h0 : c ≠ 0) :
    BitVec.ofNat 32 c - 1#32 = BitVec.ofNat 32 (c - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem te_zf {c : Nat} (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c - 1#32 == BitVec.zero 32) = decide (c = 1) := by
  by_cases h0 : c = 0
  · subst h0; decide
  rw [te_sub1 hc h0]
  by_cases h1 : c = 1
  · subst h1; decide
  rw [decide_eq_false h1, beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have hz : (BitVec.zero 32).toNat = 0 := rfl
  omega

theorem te_sf {c : Nat} (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c - 1#32).msb = decide (c = 0) := by
  by_cases h0 : c = 0
  · subst h0; decide
  rw [te_sub1 hc h0, decide_eq_false h0, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

theorem te_of {c : Nat} (hc : c < 2 ^ 31) :
    ((BitVec.ofNat 32 c - 1#32).toInt != (BitVec.ofNat 32 c).toInt - 1) = false := by
  by_cases h0 : c = 0
  · subst h0; decide
  rw [te_sub1 hc h0, toInt_ofNat32 (by omega), toInt_ofNat32 hc]
  simp only [bne_eq_false_iff_eq]
  omega

/-- `TF` at a state with the same memory and the registers `TF` reads. -/
theorem tf_of {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV} {X : Array Nat}
    {s s' : MachineData} (h : TF t P st split V X s) (hm : s'.dmem = s.dmem)
    (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df) (hrom : s'.rom = s.rom)
    (hr15 : s'.regs.r15 = s.regs.r15) (hr12 : s'.regs.r12 = s.regs.r12)
    (hr11 : s'.regs.r11 = s.regs.r11) (hr13 : s'.regs.r13 = s.regs.r13)
    (hr14 : s'.regs.r14 = s.regs.r14) (hrbp : s'.regs.rbp = s.regs.rbp) :
    TF t P st split V X s' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hm]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr,
      by rw [hm]; exact h.at_.mem⟩, h.rep,
    ⟨by rw [hr15]; exact h.regs.lab, by rw [hr12]; exact h.regs.ptn, by rw [hr11]; exact h.regs.level⟩,
    h.s08, h.s30, h.s38, by rw [hr13]; exact h.r13, by rw [hr14]; exact h.r14,
    by rw [hrbp]; exact h.rbp, h.sp, h.mk2, h.w4⟩

theorem tf_w4 {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V : BV}
    {X Y : Array Nat} {s : MachineData} (h : TF t P st split V X s) (e : X = Y) :
    TF t P st split V Y s := e ▸ h

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem te_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hF : Fixed t P) (hv : st.Valid P.level) (hq : split < P.n)
    (hT : TE t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 827 ∧
        ∃ V', TF t P st split V' (tT P st split) m.data ∧
          m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size)
      ⟨s, refineSgProg.toExecutable.addrOf 822⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hsz := hT.sp.size_le
  have hn1 := hF.nm.nlt
  obtain ⟨F08, h08⟩ := fr_load hm .s08
  have e08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d) := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e08]
  obtain ⟨F38, h38⟩ := fr_load4 hm .s38 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s38 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl)
  clear hX
  obtain ⟨F08', h08'⟩ := fr_load hm1 .s08
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq h08' ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  rename_i va fa vb af
  have hvb : vb = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size) := by
    simp (config := { zetaDelta := true }) only [vb, va, Nat.shiftRight_zero, ofNat_toNat_bv]
    exact te_mash2 _ _ _ hT.rcx
  clear_value vb
  subst hvb
  clear fa va
  have hsz31 : (tT P st split).size < 2 ^ 31 := Nat.lt_of_le_of_lt hsz (Nat.lt_trans hn1 (by decide))
  refine .done _ ⟨rfl, _, ⟨⟨⟨hrsp, hC.at_.mach.df, ⟨hC.at_.mach.rom.1, hab2⟩⟩,
    frOk_set (frOk_set hC.at_.fr (by decide) _) (by decide) _, hm2⟩,
    rep_fr (rep_fr hC.rep .s38 (by decide) _) .s08 (by decide) _,
    ⟨hC.regs.lab, hC.regs.ptn, hC.regs.level⟩, ?_, ?_, ?_, hC.r13,
    hC.r14, hC.rbp, hT.sp, hT.mk2, hT.w4⟩, hT.rcx⟩
  · dsimp only
    rw [setF_self, BitVec.ofInt_toInt, ofNat_toNat_bv, ofNat_toNat_bv]
    apply BitVec.eq_of_toNat_eq
    have := mash_lt st.longcode (tT P st split).size
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s30
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_self, toBytes4_lo32, tc_st32 _ _ hT.rcx hsz31]

set_option maxHeartbeats 8000000 in
theorem te_b (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hF : Fixed t P) (hT : TF t P st split V (tT P st split) s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 683 1555) ∧ (tT P st split).size = 0 ∧
        ∀ W, PassEnd t P (tInit P st split W) V m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 830 1555) ∧ (tT P st split).size = 1 ∧
        TF t P st split V (sortCells (tT P st split)) m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 1140 1555) ∧ 1 < (tT P st split).size ∧
        TF t P st split V (tT P st split) m.data ∧
          m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tT P st split).size))
      ⟨s, refineSgProg.toExecutable.addrOf 827⟩ := by
  have hsz := hT.sp.size_le
  have hn1 := hF.nm.nlt
  have hsz31 : (tT P st split).size < 2 ^ 31 := Nat.lt_of_le_of_lt hsz (Nat.lt_trans hn1 (by decide))
  generalize hc : (tT P st split).size = c at hsz31 hrcx hT ⊢
  clear hsz
  sym =>
  kstep 1
  tactic =>
  rename_i vc fc
  have hvc : vc = BitVec.ofNat 32 c - 1#32 := by
    simp (config := { zetaDelta := true }) only [vc, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, hrcx]
  simp (config := { zetaDelta := true }) only [fc, Nat.shiftRight_zero, ofNat_toNat_bv,
    BitVec.ofNat_toNat, hrcx]
  clear_value vc
  subst hvc
  simp only [te_zf hsz31, te_sf hsz31, te_of hsz31]
  rcases Nat.lt_trichotomy c 1 with h | h | h
  · have h0 : c = 0 := by omega
    simp only [h0, decide_true, show ((0 : Nat) = 1) = False from by decide, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, if_false]
    obtain ⟨F08, h08⟩ := fr_load hT.at_.mem .s08
    have e08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
        BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size) := by
      rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hT.s08
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, if_true]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h08 ?_
      kaddr; rw [hT.at_.mach.rsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e08]
    exact .done _ (Or.inl ⟨rfl, trivial, fun W => ⟨⟨⟨hT.at_.mach.rsp, hT.at_.mach.df, hT.at_.mach.rom⟩,
      hT.at_.fr, hT.at_.mem⟩, tInit_rep hT.rep split W, ⟨hT.regs.lab, hT.regs.ptn, hT.regs.level⟩,
      hT.s08, rfl⟩⟩)
  · subst h
    simp only [decide_true, show ((1 : Nat) = 0) = False from by decide, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.not_true, Bool.false_eq_true, if_false]
    have e1 : tT P st split = sortCells (tT P st split) :=
      (sortCells_small (Nat.le_of_eq hc)).symm
    exact .done _ (Or.inr (Or.inl ⟨rfl, trivial, tf_of (tf_w4 hT e1) rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl⟩))
  · have h0 : ¬ c = 0 := by omega
    have h1 : ¬ c = 1 := by omega
    simp only [h0, h1, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.not_false, Bool.true_and, Bool.false_beq, if_true]
    exact .done _ (Or.inr (Or.inr ⟨rfl, h, tf_of hT rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hrcx⟩))

end

end Track4.Sp.Fn.RefineSg
