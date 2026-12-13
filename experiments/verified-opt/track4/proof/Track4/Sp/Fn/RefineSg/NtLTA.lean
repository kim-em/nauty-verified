import Track4.Sp.Fn.RefineSg.NtLTDefs

/-!
# `NtTailSeg`, part A: `MASH(v3)` and the `sortindirect` call set up (998-1013)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
theorem lt_998 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hT : NlT998 t P T i σ first v2 v3 last V m) (hp : NlTailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1014 1555) + -16638 ∧
        ∃ V', LtTK t P T i σ first v2 v3 last V' (refineSgProg.toExecutable.addrOf (min 1014 1555))
          m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 998⟩ := by
  have hC := hT.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlc := hC.lc
  have hv3l := hp.v3l
  have hv23 := hp.v23
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 σ.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.code
  obtain ⟨F8, hF8⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s78).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s78 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm1 .s48 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s48 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl)
  clear hX
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm2 .s38 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s38 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl)
  clear hX
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm3 .s28).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm4
  obtain ⟨hm4, hab4⟩ := bfr_st hm3 hab3 .s28 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm4 .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm5
  obtain ⟨hm5, hab5⟩ := bfr_st hm4 hab4 .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨V5, hV5, hm5'⟩ : ∃ V5, V5 = _ ∧ Body P V5 dm5 := ⟨_, rfl, hm5⟩
  clear hm5
  have hv3 : v3 < 2147483648 := by have := hp.v3l; have := hp.ln; omega
  have c08 : BitVec.ofInt 64 (V5.fr .s08) = BitVec.ofNat 64 (mash σ.longcode v3) := by
    subst hV5; lt_fs
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, pk_lo32, hT.rbp,
      pk_sext hv3]
    rw [BitVec.add_comm]; exact pk_mash_bv _ _ hlc (by omega)
  have c78 : BitVec.ofInt 64 (V5.fr .s78) = P.p1 := by
    subst hV5; lt_fs; rw [BitVec.ofInt_toInt]; exact hT.r11
  have c28 : BitVec.ofInt 64 (V5.fr .s28) = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    subst hV5; lt_fs; rw [BitVec.ofInt_toInt]; exact hT.rax
  have c48 : BitVec.ofInt 32 (V5.fr .s48) = BitVec.ofNat 32 (σ.queue.size + 1) := by
    subst hV5; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hT.r8
  have c38 : BitVec.ofInt 32 (V5.fr .s38) = BitVec.ofNat 32 (v2 - first) := by
    subst hV5; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hT.r9
  have cfr : ∀ g, g ≠ .s78 → g ≠ .s48 → g ≠ .s38 → g ≠ .s28 → g ≠ .s08 → V5.fr g = V.fr g := by
    intro g h1 h2 h3 h4 h5; subst hV5; simp [setF, h1, h2, h3, h4, h5]
  have cV : V5 = { V with fr := V5.fr } := by subst hV5; rfl
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi : s1.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, pk_lo32, hT.rbp, hC.lab]
    exact lt_lea4 _ hv3
  have hrdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - v3) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, pk_lo32,
      BitVec.ofNat_toNat, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hT.rbp, hT.rsi]
    exact lt_sub32 (a := last) (b := v3) (by omega)
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm5 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.r12 = m.regs.r12 ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.rsi = m.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := e1
  rw [sb_body_eq, ← f4] at hm5'
  have hc := Kraken.Stack.Owned.elim hm5'
  have hbs := hc.choose_spec.1
  have hmc1 := hc.choose_spec.2
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc1 (by simp (config := { zetaDelta := true }) only [f1, hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [f1, hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, V5,
    { rsp := rfl, df := by rw [f2]; exact hC.at_.mach.df
      fr := lt_frOk hC.at_.fr fun g hg => cfr g (by simp at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by simp at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      mem := Mem.storeInt_sep _ 8 _ _ _ ⟨hmc1, hbs⟩ _
      rep := lt_rep hC.rep cV (cfr _ (by decide) (by decide) (by decide) (by decide) (by decide))
      hits := by rw [cV]; exact hC.hits
      code := c08
      cells := by rw [cV]; exact hC.cells
      s74 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC.s74
      s18 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC.s18
      s30 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC.s30
      s40 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hC.s40
      s10 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT.s10
      s70 := by rw [cfr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT.s70
      s78 := c78, s48 := c48, s38 := c38, s28 := c28
      lab := by rw [f5]; exact hC.lab
      hitsp := by rw [f6]; exact hC.hitsp
      level := by rw [f7]; exact hC.level
      rbp := by rw [f8]; exact hT.rbp
      r14 := by rw [f9]; exact hT.r14
      r13 := by rw [f10]; exact hT.r13
      rdi := hrdi
      rsi := by rw [f11]; exact hC.hitsp
      rdx := hrdx }⟩

end
end Track4.Sp.Fn.RefineSg
