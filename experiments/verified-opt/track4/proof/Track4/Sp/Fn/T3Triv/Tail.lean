import Track4.Sp.Fn.T3Triv.Loop

/-!
# TPMC: after the scan (directives 263-275, 392-395)

`r10 = MASH(code, hitcells)`; no touched cell: slot `0x8 = rax = r10`, `PassEnd` at the trap of
`jmp 0x40b4fa` (395); one: the cell loop's set-up (280); more: slots `0x8`, `0x38`, `0x10`, then
`call t3s_sortints` with `rdi = HITCELL`, `esi = hitcells`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

theorem tt_mash (lc c : Nat) (r : BitVec 64) (hlc : lc < 32768) (hr : r = BitVec.ofNat 64 c) :
    BitVec.setWidth 32 (r + (BitVec.ofNat 64 lc ^^^ 27421#64)) &&& 32767#32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash lc c) := by
  subst hr
  apply BitVec.eq_of_toNat_eq
  unfold Hex.GraphIso.Nauty.mash
  have hx : lc ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lc < 2 ^ 64 by omega),
    show (27421 : Nat) % 2 ^ 64 = 27421 from rfl, Nat.mod_eq_of_lt hx]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 15 - 1 : Nat) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0o65435 : Nat) = 27421 from rfl]
  omega

theorem tt_cf {c : Nat} (hc : c < 2 ^ 31) :
    ((BitVec.ofNat 64 c - 1#64).unsigned != (BitVec.ofNat 64 c).unsigned - (1#64).unsigned) =
      decide (c = 0) := by
  by_cases h0 : c = 0
  · subst h0; decide
  rw [decide_eq_false h0, bne_eq_false_iff_eq]
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem tt_zf {c : Nat} (hc : c < 2 ^ 31) :
    (BitVec.ofNat 64 c - 1#64 == BitVec.zero 64) = decide (c = 1) := by
  by_cases h1 : c = 1
  · subst h1; decide
  rw [decide_eq_false h1, beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
  have hz : (BitVec.zero 64).toNat = 0 := rfl
  omega

theorem tt_sw64 (m : Nat) (h : m < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable [WellFormedLayout tpProg]
set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem tt_a (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (W : Nat → Int)
    (s : MachineData) (hF : Fixed t P) (hT : TS3 t P st split V (tdi P st split) s) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 395 ∧ (tT P st split).size = 0 ∧
        ∃ V', PassEnd t P (splitSingleton P.g P.level split (withScrX st W)) V' m.data) ∨
      (m.pc = tA 280 ∧ (tT P st split).size = 1 ∧
        ∃ V', TSP t P st split V' (sortCells (tT P st split)) m.data) ∨
      (m.pc = tA 276 + -2247 ∧ 1 < (tT P st split).size ∧
        ∃ V', TK3 t P st split V' (tA 276) m.data))
      ⟨s, tA 263⟩ := by
  have hC := hT.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hsz := hT.sp.size_le
  have hn1 := hF.nm.nlt
  obtain ⟨F28, h28⟩ := fr_load hm .s28
  have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
      BitVec.ofNat 64 st.longcode := by
    rw [show RSF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.code
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28]
  sym =>
  kstep 4
  tactic =>
  rename_i vx _ va _ vn _ vc fc
  have hsz31 : (tT P st split).size < 2 ^ 31 := Nat.lt_of_le_of_lt hsz (Nat.lt_trans hn1 (by decide))
  have hvn : vn = BitVec.ofNat 32 (Hex.GraphIso.Nauty.mash st.longcode (tT P st split).size) := by
    simp (config := { zetaDelta := true }) only [vn, va, vx, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact tt_mash _ _ _ hC.lc hT.rcx
  have hvc : vc = BitVec.ofNat 64 (tT P st split).size - 1#64 := by
    simp (config := { zetaDelta := true }) only [vc, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hT.rcx]
  clear_value vn vc
  subst hvn hvc
  simp (config := { zetaDelta := true }) only [fc, Nat.shiftRight_zero, ofNat_toNat_bv,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, hT.rcx, tt_cf hsz31, tt_zf hsz31]
  have hmlt := mash_lt st.longcode (tT P st split).size
  simp only [tt_sw64 _ (Nat.lt_trans hmlt (by decide))]
  have hregs := hC.regs
  rcases Nat.lt_trichotomy (tT P st split).size 1 with h | h | h
  · have h0 : (tT P st split).size = 0 := by omega
    simp only [h0, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .s08).choose_spec ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 8 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
    clear hX
    simp only [ofNat_toNat_bv, tl_u2] at hm1
    sym =>
    kstep 1
    tactic =>
    have e : splitSingleton P.g P.level split (withScrX st W) = tInit P st split W := by
      rw [te_ss]
      have : (sortCells (tT P st split)).toList = [] := by
        rw [Array.toList_eq_nil_iff, ← Array.size_eq_zero_iff, sortCells_size]; exact h0
      rw [this]; rfl
    have hlc : (tInit P st split W).longcode = Hex.GraphIso.Nauty.mash st.longcode 0 := by
      rw [tInit_lc, h0]
    refine .done _ (Or.inl ⟨rfl, by first | exact h0 | trivial, ?_⟩)
    rw [e]
    exact ⟨_, ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩, frOk_set hC.at_.fr (by decide) _, hm1⟩,
      tInit_rep (rep_fr hC.rep .s08 (by decide) _) split W, ⟨hregs.lab, hregs.ptn, hregs.level⟩,
      (by dsimp only; rw [setF_self, BitVec.ofInt_toInt, hlc]),
      (by simp only [ofNat_toNat_bv, hlc])⟩⟩
  · simp only [h, decide_true, show ((1 : Nat) = 0) = False from by decide, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, ↓reduceIte]
    have e1 : sortCells (tT P st split) = tT P st split := sortCells_small (Nat.le_of_eq h)
    exact .done _ (Or.inr (Or.inl ⟨rfl, by first | exact h | trivial, V,
      ⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom⟩, hC.at_.fr, hC.at_.mem⟩, hC.rep,
      ⟨hregs.lab, hregs.ptn, hregs.level⟩, hC.lc,
      hC.s40, by simp only [h], hC.r9,
      hT.rcx, hC.r13, hC.r14, hC.rbp, hT.sp, hT.mk2, by rw [e1]; exact hT.w4,
      Nat.lt_of_lt_of_eq Nat.zero_lt_one h.symm⟩))
  · have h0 : ¬ (tT P st split).size = 0 := by omega
    have h1 : ¬ (tT P st split).size = 1 := by omega
    simp only [h0, h1, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .s08).choose_spec ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 8 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
    clear hX
    simp only [ofNat_toNat_bv, tl_u2] at hm1
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm1 .s38).choose_spec ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 8 _ = dm2
    obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s38 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl) rfl
    clear hX
    simp only [ofNat_toNat_bv, tl_u] at hm2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load4 hm2 .s10 rfl).choose_spec ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm3
    obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s10 rfl hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl)
    clear hX
    rw [hb_body_eq] at hm3
    have hc := Kraken.Stack.Owned.elim hm3
    have hbs := hc.choose_spec.1
    have hmc1 := hc.choose_spec.2
    sym =>
    kstep 2
    kstep 1
    case h_mem => tactic =>
      exact at_eq hmc1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
    case h_len => exact hbs
    kstep 0
    tactic =>
    rename_i r8
    have hr8 : r8 = P.r - 192#64 := by
      simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
    clear_value r8; subst hr8
    refine .done _ (Or.inr (Or.inr ⟨rfl, h, _, ⟨by simp only [hrsp] <;> bv_omega, hC.at_.mach.df,
      frOk_set (frOk_set (frOk_set hC.at_.fr (by decide) _) (by decide) _) (by decide) _,
      Mem.storeInt_sep _ 8 _ _ _ ⟨hmc1, hbs⟩ _,
      rep_fr (rep_fr (rep_fr hC.rep .s08 (by decide) _) .s38 (by decide) _) .s10 (by decide) _,
      hC.lc, ?_, ?_, ?_, ?_, hT.sp, hT.mk2, hT.w4, h, hregs.lab, hregs.ptn, hC.r13, hC.r14, hC.rbp,
      hC.r9, ?_⟩⟩))
    · dsimp only
      rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
    · dsimp only
      rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]; exact hT.rcx
    · dsimp only
      rw [setF_self, toBytes4_lo32]
      show Int.toBytes 4 (BitVec.ofNat 32 s.regs.r11.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hregs.level]
    · dsimp only
      rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s40
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rcx.toBitVec.toNat)) = _
      rw [Track4.Fn.RefineP.pk_sw3264, BitVec.ofNat_toNat, hT.rcx]
      exact tl_sw _ (Nat.lt_trans hsz31 (by decide))

end

/-- **After the scan** (263-275, 392-395). -/
theorem seg_scan_tail : SegScanTail := by
  intro _ t P st split V W s hPF hT
  exact tt_a t P st split V W s hPF.fixed hT

end Track4.Sp.Fn.T3Triv
