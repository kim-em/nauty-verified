import Track4.Sp.Fn.RefineSg.DistCTE

/-!
# `TailSeg`, part H: the run loop `L40c085` (1452-1456, 1445-1451)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (replace)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `DM` across a change of the machine state but the memory and the fixed registers. -/
theorem DM.mv' {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m m' : MachineData}
    (h : DM t P s V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) : DM t P s V m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩,
    h.at_.fr, by rw [hmem]; exact h.at_.mem⟩,
    h.rep, h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩

/-- `CELLSTART[v] = x` keeps `DM`. -/
theorem DM.cs {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) {v : Nat} (hv : v < P.n) (hcs : s.cellstart.size = P.n) (x : Nat)
    (m' : MachineData) (hmem : m'.dmem =⋆ Body P { V with w1 := upd V.w1 v (x : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P { s with cellstart := s.cellstart.set! v x } { V with w1 := upd V.w1 v (x : Int) } m' := by
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, h.at_.fr, hmem⟩,
    ⟨h.rep.lab, h.rep.ptn, h.rep.nc, h.rep.act, fun y hy => ?_, h.rep.queue, h.rep.nactive,
      ⟨h.rep.marks.st1, h.rep.marks.st2, h.rep.marks.mk1, h.rep.marks.mk2, h.rep.marks.hits⟩,
      h.rep.ptnSmall⟩,
    h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩
  show upd V.w1 v (x : Int) y = ((s.cellstart.set! v x)[y]! : Int)
  by_cases e : y = v
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.rep.starts y hy

/-- `DM` does not see `cellend`. -/
theorem DM.ce {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (ce : Array Nat) : DM t P { s with cellend := ce } V m :=
  ⟨h.at_, ⟨h.rep.lab, h.rep.ptn, h.rep.nc, h.rep.act, h.rep.starts, h.rep.queue, h.rep.nactive,
      h.rep.marks, h.rep.ptnSmall⟩, h.hits, h.code, h.lc, h.lab, h.act, h.level, h.hitsp,
    h.s18, h.s30⟩

theorem dt_sw64 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem dt_eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a = BitVec.ofNat 32 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

/-! ## The replace (1474-1506): model and the state at 1487 -/

open NautyVerified.Spec (SetRep bitAt) in
theorem dt_and_bitAt {x : BitVec 64} {j : Nat} (hj : j < 64) :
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

section Replace
variable {n : Nat}

theorem dt_replace_none (first : Nat) (s : RefineSt n) : replace first true s none = s := rfl

theorem dt_replace_mem (first : Nat) (s : RefineSt n) (p : Nat) (h : s.active.mem first = true) :
    replace first true s (some p) = s := by
  simp [replace, h, Id.run] <;> rfl

theorem dt_replace_some (first : Nat) (s : RefineSt n) (p : Nat) (h : s.active.mem first = false) :
    replace first true s (some p) = { s.hash p with
      active := (s.active.erase s.queue[p]!).insert first, queue := s.queue.set! p first } := by
  simp [replace, h, Id.run, RefineSt.hash] <;> rfl

end Replace

/-- **At 1487** (`bigpos = p`, `first` not active): `rsi = &active[first / 64]`,
`rdi = bit[first % 64]`. -/
structure J1487 (t : MachineData) (P : RP) (first last : Nat) (s : RefineSt P.n) (p : Nat)
    (V : BV) (m : MachineData) : Prop where
  dm : DM t P s V m
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 p
  rsi : m.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64)
  rdi : m.regs.rdi.toBitVec = NautyVerified.Spec.bitAt (first % 64)
  r13 : m.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 last

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1452-1456, 1445-1451**: one step of the run loop. -/
theorem dt_1452 (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l w k : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : DtRH t P first last bp bs l w k s V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hl : l ≤ k) (hlab : s.lab[k + 1]! < P.n) (hcs : s.cellstart.size = P.n)
    (hw : w ≤ P.n) (hh : s.hits[s.lab[k + 1]!]! ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' =>
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1457 1555) ∧
          s.hits[s.lab[k + 1]!]! ≠ w ∧ ∃ V', DtRE t P first last bp bs l k s V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1457 1555) ∧
          s.hits[s.lab[k + 1]!]! = w ∧ last - 1 ≤ k + 1 ∧ ∃ V', DtRE t P first last bp bs l (k + 1)
            { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1452 1555) ∧
          s.hits[s.lab[k + 1]!]! = w ∧ k + 1 < last - 1 ∧ ∃ V', DtRH t P first last bp bs l w (k + 1)
            { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1452⟩ := by
  have hD := hR.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hl1 : k + 1 < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hl1
  have hl3 : s.lab[k + 1]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fw, hFw⟩ := w3_load hm hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (k + 1))))) =
      BitVec.ofNat 64 s.lab[k + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hl1, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 s.lab[k + 1]!))) =
      BitVec.ofNat 32 s.hits[s.lab[k + 1]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.hits _ hlab, BitVec.ofInt_natCast]
  have ha1 : m.regs.r12.toBitVec + m.regs.rdx.toBitVec * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 P.pl (k + 1) := by
    rw [hD.lab, hR.rdx, cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    bv_omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    first | exact ha1 | exact ha1.symm | (rw [ha1])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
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
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (s.hits[s.lab[k + 1]!]! = w) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hR.r10]
    rw [cond_z32]
    simp only [dt_eq32 (show s.hits[s.lab[k + 1]!]! < 2 ^ 32 by omega) (show w < 2 ^ 32 by omega)]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 s.lab[k + 1]! := by
    subst hs1; simp only [BitVec.ofInt_toInt]
  have hrbx1 : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, hR.rdx]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.r11 = m.regs.r11 ∧ s1.regs.r9 = m.regs.r9 ∧
      s1.regs.rdx = m.regs.rdx ∧ s1.regs.r10 = m.regs.r10 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ := e1
  sym =>
  kstep 1
  tactic =>
  simp only [e18]
  by_cases hc : s.hits[s.lab[k + 1]!]! = w
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    -- 1445-1451
    have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) = P.p1 := by
      rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.fr.s38
    rw [← e4] at hm hab
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .s38).choose_spec ?_
      kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h38]
    have hc1 : s.lab[k + 1]! < P.c1 := by have := hF.c1; omega
    have hca : P.p1 + BitVec.ofNat 64 s.lab[k + 1]! * BitVec.ofInt 64 ((4 : Nat) : Int) =
        cellAddr 4 P.p1 s.lab[k + 1]! := (pk_ca _ _ _).symm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (w1_load hm hc1).choose_spec ?_
      kaddr; rw [hrdi1]; first | exact hca | exact hca.symm
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[k + 1]!) 4 (l : Int) := by
      rw [← hX]; congr 1
      · kaddr; rw [hrdi1]; first | exact hca | exact hca.symm
      · rw [e13]; exact st32_val (by omega) _ hR.rax
    clear hX
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
    sym =>
    kstep 2
    tactic =>
    refine pk_ckpt fun s2 hs2 => ?_
    have hrdx2 : s2.regs.rdx.toBitVec = BitVec.ofNat 64 (k + 1) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, e16, hR.rdx]
      first | rfl | (apply BitVec.eq_of_toNat_eq; simp <;> omega)
    have hrbx2 : s2.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, e16, hR.rdx, BitVec.ofInt_toInt,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      first | rfl | (apply BitVec.eq_of_toNat_eq; simp <;> omega)
    have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
        s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧
        s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧
        s2.regs.rbp = m.regs.rbp ∧ s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
        s2.regs.rax = m.regs.rax ∧ s2.regs.r11 = m.regs.r11 ∧ s2.regs.r9 = m.regs.r9 ∧
        s2.regs.r10 = m.regs.r10 := by
      subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e17⟩
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := f1
    rw [← f4] at hm1 hab1
    have hdm := hD.cs hlab hcs l s2 hm1 hab1 f3 f1 f2 f6 f5 f7 f8
    have h10 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) =
        BitVec.ofNat 32 (last - 1) := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hR.fr.s10
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load4 hm1 .s10 rfl).choose_spec ?_
      kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h10]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : ((sf2.sf != sf2.of) || sf2.zf) = decide (last - 1 ≤ k + 1) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
        hrdx2, dt_sw64]
      rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_le]
    refine pk_ckpt fun s3 hs3 => ?_
    have g1 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
        s3.status = sf2 := by
      subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs3
    obtain ⟨g1, g2, g3, g4, g5⟩ := g1
    have hdm3 := hdm.mv' g2 g3 (by rw [g1]) g4 (by rw [g1]) (by rw [g1]) (by rw [g1]) (by rw [g1])
    have hfr := hR.fr.mv (V' := { V with w1 := upd V.w1 s.lab[k + 1]! (l : Int) }) rfl rfl rfl
      (by rw [g1, f10]) (by rw [g1, f11]) (by rw [g1, f12])
    sym =>
    kstep 1
    tactic =>
    simp only [g5]
    by_cases hc2 : last - 1 ≤ k + 1
    · simp only [hcnd2, decide_eq_true hc2, ↓reduceIte]
      exact .done _ (Or.inr (Or.inl ⟨rfl, hc, hc2, _, hdm3, hfr, by rw [g1]; exact hrbx2,
        by rw [g1, f13]; exact hR.rax, by rw [g1, f15]; exact hR.r9,
        by rw [g1, f9]; exact hR.rsi, by rw [g1, f14]; exact hR.r11⟩))
    · simp only [hcnd2, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inr (Or.inr ⟨rfl, hc, by omega, _, hdm3, hfr, by rw [g1]; exact hrdx2,
        by rw [g1, f13]; exact hR.rax, by rw [g1, f16]; exact hR.r10,
        by rw [g1, f15]; exact hR.r9, by rw [g1, f9]; exact hR.rsi,
        by rw [g1, f14]; exact hR.r11⟩))
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hdm := hD.mv' e4 e3 e1 e2 e6 e5 e7 e8
    have hfr := hR.fr.mv (V' := V) rfl rfl rfl e10 e11 e12
    exact .done _ (Or.inl ⟨rfl, hc, V, hdm, hfr, hrbx1, by rw [e13]; exact hR.rax,
      by rw [e15]; exact hR.r9, by rw [e9]; exact hR.rsi, by rw [e14]; exact hR.r11⟩)

end
end Track4.Sp.Fn.RefineSg
