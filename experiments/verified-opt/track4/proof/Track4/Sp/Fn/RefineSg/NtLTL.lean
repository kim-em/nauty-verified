import Track4.Sp.Fn.RefineSg.NtLTK

/-!
# `NtTailSeg`, part L: the replace's test (1109-1121)

`first` already active: to the join (674); else to 1122 with `rsi = &active[first / 64]`,
`rdi = bit[first % 64]`, `r10d = first`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem lt_and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
    (bitAt j &&& x == BitVec.zero 64) = !x.getMsbD j := by
  rw [BitVec.and_comm]
  by_cases h : x.getMsbD j = true
  · have : x &&& bitAt j ≠ 0#64 := fun h0 => by
      have := congrArg (·.getMsbD j) h0
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hj, h,
        decide_true, Bool.and_self, BitVec.getMsbD_zero] at this
      exact absurd this (by decide)
    simp only [h, Bool.not_true, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    exact this
  · have h' : x.getMsbD j = false := by simpa using h
    have : x &&& bitAt j = 0#64 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      simp only [BitVec.getMsbD_and, NautyVerified.Spec.getMsbD_bitAt hj hi, BitVec.getMsbD_zero]
      by_cases hij : i = j
      · subst hij; simp [h']
      · simp [hij]
    rw [this, h']; rfl

/-- `NlE` across a register-only change (memory kept). -/
theorem NlE.mv {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n} {V : BV}
    {m m' : MachineData} (h : NlE t P T i s V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h12 : m'.regs.r12 = m.regs.r12) : NlE t P T i s V m' :=
  ⟨⟨⟨⟨by rw [hrsp]; exact h.cm.at_.mach.rsp, by rw [hdf]; exact h.cm.at_.mach.df,
      ⟨by rw [hrom]; exact h.cm.at_.mach.rom.1, by rw [hmem]; exact h.cm.at_.mach.rom.2⟩⟩,
    h.cm.at_.fr, by rw [hmem]; exact h.cm.at_.mem⟩,
    h.cm.rep, h.cm.hits, h.cm.code, h.cm.lc, h.cm.cells, h.cm.s74, h.cm.s18, h.cm.s30, h.cm.s40,
    by rw [h15]; exact h.cm.lab, by rw [hbx]; exact h.cm.hitsp, by rw [h12]; exact h.cm.level⟩,
    by rw [h11]; exact h.r11, h.s10⟩

/-- **At 1122** (`bigpos = p`, `first` not active). -/
structure K1122 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) : Prop where
  ne : NlE t P T i s V m
  r14 : m.regs.r14.toBitVec = BitVec.ofNat 64 p
  r10 : m.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  rsi : m.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64)
  rdi : m.regs.rdi.toBitVec = bitAt (first % 64)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1109-1121**. -/
theorem lt_1109 (t : MachineData) (P : RP) (T : Array Nat) (i first : Nat) (s : RefineSt P.n)
    (p : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hK : K1109 t P T i first s p V m) (hfn : first < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ s.active.mem first = true ∧
          NlE t P T i s V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1122 1555) ∧ s.active.mem first = false ∧
          K1122 t P T i first s p V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1109⟩ := by
  have hE := hK.ne
  have hD := hE.cm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h70 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s70.width (V.fr .s70))) =
      BitVec.ofNat 32 first := by
    rw [show RSF.s70.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]; exact hK.s70
  obtain ⟨Fa, ha⟩ := pk_pact_load hm
  have epa : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = P.pact := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s70).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h70]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [epa]
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrsi2 : s2.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [pk_lo32, pk_sw32,
      pk_sar6 (show first < 2147483648 by omega), ofNat_toNat_bv, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show first / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
    first
      | exact pk_idx8 (by omega)
      | (rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
         exact (BitVec.add_zero _).symm.trans (pk_idx8 (by omega)))
  have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (first % 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact lt_and63 first _ rfl
  have hr102 : s2.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    subst hs2
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = m.dmem ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.r11 = m.regs.r11 ∧ s2.regs.r14 = m.regs.r14 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := f1
  refine lt_rom1118 _ (first % 64) (Nat.mod_lt _ (by decide))
    (by rw [f3]; exact hD.at_.mach.rom.1) (by rw [f4]; exact hab) hrax2 ?_
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  rw [← f4] at hm
  obtain ⟨Fw, hw⟩ := aw_load hm hiM
  have hmem : (V.aw (first / 64)).getMsbD (first % 64) = s.active.mem first :=
    hD.rep.act.2 first (by have := hD.rep.act.1; omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hw ?_
    kaddr
    first | exact hrsi2 | exact hrsi2.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [Track4.words, pk_word]
  try intro _
  refine gen_status (q := refineSgProg) _ _ fun sf2 hsf2 => ?_
  simp only at hsf2 ⊢
  have hcnd2 : sf2.zf = !s.active.mem first := by
    rw [← hsf2]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    first
      | rw [lt_and_bitAt (Nat.mod_lt _ (by decide)), hmem]
      | rw [BitVec.and_comm, lt_and_bitAt (Nat.mod_lt _ (by decide)), hmem]
  refine pk_ckpt fun s3 hs3 => ?_
  have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = m.dmem ∧
      s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.rbx = m.regs.rbx ∧
      s3.regs.r11 = m.regs.r11 ∧ s3.regs.r14 = m.regs.r14 ∧ s3.regs.rsi = s2.regs.rsi ∧
      s3.regs.r10 = s2.regs.r10 ∧
      s3.regs.rdi.toBitVec = bitAt (first % 64) ∧ s3.status = sf2 := by
    subst hs3; exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := g1
  have hE3 := hE.mv g4 g3 g1 g2 g5 g7 g8 g6
  sym =>
  kstep 1
  tactic =>
  simp only [g13]
  cases hmf : s.active.mem first
  · simp only [hcnd2, hmf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨V, Or.inr ⟨rfl, trivial, hE3, by rw [g9]; exact hK.r14, by rw [g11]; exact hr102,
      by rw [g10]; exact hrsi2, g12⟩⟩
  · simp only [hcnd2, hmf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨V, Or.inl ⟨rfl, trivial, hE3⟩⟩

end
end Track4.Sp.Fn.RefineSg
