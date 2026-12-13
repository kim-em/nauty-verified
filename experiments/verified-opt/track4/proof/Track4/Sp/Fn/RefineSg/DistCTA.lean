import Track4.Sp.Fn.RefineSg.DistCTDefs

/-!
# `TailSeg`, part A: the `sortindirect` call set up (1371-1382)

Spill `level`, `nactive + 1`, `v2 - first`, `&ACTIVE[nactive]`, `HITS` to slots `0x70`, `0x48`,
`0x40`, `0x28`, `0x38`; `sortindirect(lab + v3, HITS, last - v3)`.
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

/-- Evaluate `setF` chains at literal fields. -/
macro "dt_fs" : tactic => `(tactic| simp only [setF, reduceCtorEq, ↓reduceIte, if_true, if_false])

theorem dt_frOk {t : MachineData} {P : RP} {fr fr' : RSF → Int} (h : FrOk t P fr)
    (e : ∀ g ∈ [RSF.rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68], fr' g = fr g) :
    FrOk t P fr' :=
  ⟨⟨by rw [e _ (by decide)]; exact h.saved.rbx, by rw [e _ (by decide)]; exact h.saved.rbp,
    by rw [e _ (by decide)]; exact h.saved.r12, by rw [e _ (by decide)]; exact h.saved.r13,
    by rw [e _ (by decide)]; exact h.saved.r14, by rw [e _ (by decide)]; exact h.saved.r15⟩,
    by rw [e _ (by decide)]; exact h.v, by rw [e _ (by decide)]; exact h.d,
    by rw [e _ (by decide)]; exact h.nc, by rw [e _ (by decide)]; exact h.e⟩

theorem dt_sub32 {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
theorem dt_1371 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hT : T1371 t P σ first v2 v3 last V m)
    (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1383 1555) + -18060 ∧
        ∃ V', DK t P σ first v2 v3 last V' (refineSgProg.toExecutable.addrOf (min 1383 1555))
          m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1371⟩ := by
  have hD := hT.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hv3 := hp.v3l
  have hln := hp.ln
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s70).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s70 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 3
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
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm2 .s40 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s40 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl)
  clear hX
  sym =>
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
  case h_mem => tactic =>
    refine at_eq (fr_load hm4 .s38).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm5
  obtain ⟨hm5, hab5⟩ := bfr_st hm4 hab4 .s38 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨V5, hV5, hm5'⟩ : ∃ V5, V5 = _ ∧ Body P V5 dm5 := ⟨_, rfl, hm5⟩
  clear hm5
  have c70 : BitVec.ofInt 32 (V5.fr .s70) = BitVec.ofNat 32 P.level := by
    subst hV5; dt_fs
    simp only [BitVec.ofInt_toInt, pk_lo32]; exact hD.level
  have c48 : BitVec.ofInt 32 (V5.fr .s48) = BitVec.ofNat 32 (σ.queue.size + 1) := by
    subst hV5; dt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hT.rax
  have c40 : BitVec.ofInt 32 (V5.fr .s40) = BitVec.ofNat 32 (v2 - first) := by
    subst hV5; dt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hT.r11
  have c28 : BitVec.ofInt 64 (V5.fr .s28) = P.p2 + BitVec.ofNat 64 (4 * σ.queue.size) := by
    subst hV5; dt_fs; rw [BitVec.ofInt_toInt]; exact hT.r10
  have c38 : BitVec.ofInt 64 (V5.fr .s38) = P.p3 := by
    subst hV5; dt_fs; rw [BitVec.ofInt_toInt]; exact hD.hitsp
  have cfr : ∀ g, g ≠ .s70 → g ≠ .s48 → g ≠ .s40 → g ≠ .s28 → g ≠ .s38 → V5.fr g = V.fr g := by
    intro g h1 h2 h3 h4 h5; subst hV5; simp [setF, h1, h2, h3, h4, h5]
  have cV : V5 = { V with fr := V5.fr } := by subst hV5; rfl
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi : s1.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs1
    have hbx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toNat) = BitVec.ofNat 64 v3 := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hT.rbx]; exact pk_sext (x := v3) (by omega)
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hbx,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [lea4_v (v := v3) (by omega)]
    try bv_omega
  have hrsi : s1.regs.rsi.toBitVec = P.p3 := by
    subst hs1; exact hD.hitsp
  have hrdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (last - v3) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hT.r14, hT.rbx,
      Track4.Fn.RefineP.pk_sw3264]
    exact dt_sub32 (by omega) (by omega)
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm5 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  have hm6 := hm5'
  rw [dsb_body_eq] at hm6
  obtain ⟨bs, hbs, hmc⟩ := Kraken.Stack.Owned.elim hm6
  rw [← e4] at hmc
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [e1, hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [e1, hrsp]; bv_omega
  clear_value r8; subst hr8
  have hfr : FrOk t P V5.fr := dt_frOk hD.at_.fr fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h <;> subst h <;> exact cfr _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h24 : BitVec.ofInt 32 (V5.fr .s24) = BitVec.ofNat 32 σ.queue.size := by
    rw [cfr .s24 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hD.rep.nactive
  refine .done _ ⟨rfl, V5, ⟨by simp only [e1, hrsp] <;> bv_omega, by rw [e2]; exact hD.at_.mach.df,
    hfr,
    Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _,
    rep_s24 hD.rep cV h24,
    by rw [cV]; exact hD.hits, hD.lc, ⟨c70, c48, c40, c28, c38, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hrdi, hrsi, hrdx⟩⟩
  · rw [cfr .s10 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hT.s10
  · rw [cfr .s18 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD.s18
  · rw [cfr .s30 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD.s30
  · rw [cfr .s08 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD.code
  · show s1.regs.rbx.toBitVec.setWidth 32 = _; rw [e7]; exact hT.rbx
  · show s1.regs.rbp.toBitVec.setWidth 32 = _; rw [e8]; exact hT.rbp
  · show s1.regs.r13.toBitVec.setWidth 32 = _; rw [e9]; exact hT.r13
  · show s1.regs.r14.toBitVec.setWidth 32 = _; rw [e10]; exact hT.r14
  · show s1.regs.r12.toBitVec = _; rw [e6]; exact hD.lab
  · show s1.regs.r15.toBitVec = _; rw [e5]; exact hD.act

end
end Track4.Sp.Fn.RefineSg
