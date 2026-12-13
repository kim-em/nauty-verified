import Track4.Sp.Fn.RefineSg.DistCRunB

/-!
# `CellSeg`: the three-way insertion, the key load (291-298)

`MJ`: the insertion at `j` after the key load (299 / 269): `rdi = lab[j]`, `r10d = HITS[lab[j]]`,
`r14d = j`, slot `0x10` = `j`. `mn_291`: from the head, to 299 (`w3 = w1`) or 269.
`DM.labst`: a `lab` store in the insertion keeps `DM` of `mstate`.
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

@[simp] theorem mstate_lab {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).lab = l := rfl
@[simp] theorem mstate_hits {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).hits = s.hits := rfl
@[simp] theorem mstate_ptn {n : Nat} (s : RefineSt n) (f : Nat) (l : Array Nat) :
    (mstate s f l).ptn = s.ptn := rfl

/-- **The insertion at `j` after its key load** (299 or 269). -/
structure MJ (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P (mstate s first st.2.2.2.2) V m
  regs : MRegs P first st V m
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 j
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.2.1
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  s10 : BitVec.ofInt 32 (V.fr .s10) = BitVec.ofNat 32 j
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 st.2.2.2.2[j]!
  r10 : m.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[st.2.2.2.2[j]!]!

/-- A `lab` store keeps `DM` of the insertion's state. -/
theorem DM.labst {t : MachineData} {P : RP} {s : RefineSt P.n} {first : Nat} {lab : Array Nat}
    {V : BV} {m : MachineData} (h : DM t P (mstate s first lab) V m) (hsz : lab.size = P.n)
    {i : Nat} (hi : i < P.n) (x : Nat) (m' : MachineData)
    (hmem : m'.dmem = m.dmem.storeInt (cellAddr 4 P.pl i) 4 (x : Int)) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P (mstate s first (lab.set! i x)) { V with lab := upd V.lab i (x : Int) } m' := by
  have hm := h.at_.mem
  obtain ⟨F, hF⟩ := lab_load hm hi
  have hm' := lab_store hm hi (x : Int)
  have hab' := h.at_.mach.rom.2.store hF (Int.toBytes_length _ _) (x : Int)
  rw [← hmem] at hm' hab'
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab'⟩⟩, h.at_.fr, hm'⟩,
    ⟨fun q hq => ?_, h.rep.ptn, h.rep.nc, h.rep.act, h.rep.starts, h.rep.queue, h.rep.nactive,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2, h.rep.marks.hits⟩,
      h.rep.ptnSmall⟩, h.hits, h.code, h.lc,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩
  show upd V.lab i (x : Int) q = ((lab.set! i x)[q]! : Int)
  by_cases e : q = i
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]
    exact h.rep.lab q hq

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **291-298**: `lj = lab[j]`, `w3 = HITS[lj]`, slot `0x10 = j`; `w3 = w1`? -/
theorem mn_291 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hH : MH t P s first j st V m) (hj : j < P.n)
    (hlab : st.2.2.2.2[j]! < P.n) (hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n) (hw1 : st.1 ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V', MJ t P s first j st V' m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 299 1555) ∧ s.hits[st.2.2.2.2[j]!]! = st.1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 269 1555) ∧ s.hits[st.2.2.2.2[j]!]! ≠ st.1)))
      ⟨m, refineSgProg.toExecutable.addrOf 291⟩ := by
  have hD := hH.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hl3 : st.2.2.2.2[j]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab j)))) =
      BitVec.ofNat 64 st.2.2.2.2[j]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hj, mstate_lab, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hD.lab, hH.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s10 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s10 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl)
  clear hX
  generalize hY : (BitVec.ofNat 32 m.regs.rax.toNat).toInt = y at hm1
  have hy : BitVec.ofInt 32 y = BitVec.ofNat 32 j := by
    rw [← hY, BitVec.ofInt_toInt]
    show BitVec.ofNat 32 m.regs.rax.toBitVec.toNat = _
    rw [hH.rax, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  clear hY
  have hD1 := hD.setfr .s10 _ (by decide) { m with dmem := dm1 } hm1 hab1 rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨Fw, hFw⟩ := w3_load hm1 hl3
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 st.2.2.2.2[j]!))) =
      BitVec.ofNat 32 s.hits[st.2.2.2.2[j]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.hits _ hlab, mstate_hits, BitVec.ofInt_natCast]
  have hsi : BitVec.ofNat 32 m.regs.rsi.toNat = BitVec.ofNat 32 st.1 := by
    show BitVec.ofNat 32 m.regs.rsi.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hH.regs.rsi
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, hD.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hwv]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (s.hits[st.2.2.2.2[j]!]! = st.1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hH.regs.rsi, hsi]
    rw [cond_z32]
    by_cases h : s.hits[st.2.2.2.2[j]!]! = st.1
    · simp [h]
    · simp only [h, decide_false, decide_eq_false_iff_not]
      intro h'
      apply h
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm1 ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧ s2.regs.rbp = m.regs.rbp ∧
      s2.regs.r9 = m.regs.r9 ∧ s2.regs.rbx = m.regs.rbx ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.rax = m.regs.rax ∧ s2.regs.rdx = m.regs.rdx ∧
      s2.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 j ∧
      s2.regs.rdi.toBitVec = BitVec.ofNat 64 st.2.2.2.2[j]! ∧
      s2.regs.r10.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[st.2.2.2.2[j]!]! ∧
      s2.status = sf := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · simp only [ofNat_toNat_bv, pk_lo32, Track4.Fn.RefineP.pk_sw3264]
      show BitVec.ofNat 32 m.regs.rax.toBitVec.toNat = _
      rw [hH.rax, BitVec.toNat_ofNat]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    · simp only [ofNat_toNat_bv]
    · simp only [ofNat_toNat_bv, Track4.Fn.RefineP.pk_sw3264]
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩ := e2
  have hD2 := hD1.mv f1 f2 f3 f4 f5 f6 f7 f8
  have hMJ : MJ t P s first j st { V with fr := setF V.fr .s10 (lo32 (V.fr .s10) y) } s2 :=
    ⟨hD2, ⟨by rw [f9]; exact hH.regs.rsi, by rw [f10]; exact hH.regs.rbp,
      by rw [f11]; exact hH.regs.r9, by rw [f12]; exact hH.regs.rbx, by rw [f13]; exact hH.regs.r11,
      by show BitVec.ofInt 32 (setF V.fr .s10 (lo32 (V.fr .s10) y) .s28) = _; rw [setF_ne _ _ (by decide)]
         exact hH.regs.s28,
      by show BitVec.ofInt 64 (setF V.fr .s10 (lo32 (V.fr .s10) y) .s38) = _; rw [setF_ne _ _ (by decide)]
         exact hH.regs.s38,
      by show BitVec.ofInt 32 (setF V.fr .s10 (lo32 (V.fr .s10) y) .s40) = _; rw [setF_ne _ _ (by decide)]
         exact hH.regs.s40⟩,
      by rw [f14]; exact hH.rax, by rw [f15]; exact hH.rdx, f16,
      by show BitVec.ofInt 32 (setF V.fr .s10 (lo32 (V.fr .s10) y) .s10) = _; rw [setF_self, ofInt32_lo32, hy],
      f17, f18⟩
  clear f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 hD2 hD1 hm1 hab1
  sym =>
  kstep 1
  tactic =>
  by_cases he : s.hits[st.2.2.2.2[j]!]! = st.1
  · simp only [f19, hcnd, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hMJ, Or.inl ⟨rfl, he⟩⟩
  · simp only [f19, hcnd, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨_, hMJ, Or.inr ⟨rfl, he⟩⟩

end

end Track4.Sp.Fn.RefineSg
