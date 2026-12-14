import Track4.Sp.Fn.RefineSg.NtLTG

/-!
# `NtTailSeg`, part H: the run loop (1077-1087)

`lt_1083`: one turn at `k` (`HITS[lab[k + 1]] = w`? then `CELLSTART[lab[k + 1]] = l`).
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

/-- `CELLSTART[x] = v` in `RepQ`. -/
theorem lt_starts_rep {P : RP} {V : BV} {s : RefineSt P.n} (h : RepQ P V s) {x v : Nat}
    (hx : x < P.n) (hcs : s.cellstart.size = P.n) :
    RepQ P { V with w1 := upd V.w1 x (v : Int) } { s with cellstart := s.cellstart.set! x v } := by
  refine ⟨h.lab, h.ptn, h.nc, h.act, fun y hy => ?_, h.queue,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  show upd V.w1 x (v : Int) y = ((s.cellstart.set! x v)[y]! : Int)
  by_cases e : y = x
  · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.starts y hy

/-- `TI` with `CELLSTART[x] = v` (memory given). -/
theorem TI.starts {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {bp : Option Nat} {bs l : Nat} {V : BV} {m m' : MachineData}
    (h : TI t P T i first last s bp bs l V m) {x v : Nat} (hx : x < P.n)
    (hcs : s.cellstart.size = P.n)
    (hmem : m'.dmem =⋆ Body P { V with w1 := upd V.w1 x (v : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) (hdi : m'.regs.rdi = m.regs.rdi)
    (h14 : m'.regs.r14 = m.regs.r14) (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx)
    (h9 : m'.regs.r9 = m.regs.r9) (h12 : m'.regs.r12 = m.regs.r12) (h10 : m'.regs.r10 = m.regs.r10) :
    TI t P T i first last { s with cellstart := s.cellstart.set! x v } bp bs l
      { V with w1 := upd V.w1 x (v : Int) } m' where
  tc := TC.mvq h.tc (lt_starts_rep h.tc.rq hx hcs) rfl rfl rfl rfl hmem hab hrom hrsp hdf h15 hbx
    h11 h13
  s24 := h.s24
  rdi := by rw [hdi]; exact h.rdi
  r14 := by rw [h14]; exact h.r14
  r8 := by rw [h8]; exact h.r8
  rcx := by rw [hcx]; exact h.rcx
  r9 := by rw [h9]; exact h.r9
  s48 := h.s48
  s28 := h.s28
  s38 := h.s38
  r12 := by rw [h12]; exact h.r12
  r10 := by rw [h10]; exact h.r10

/-- `TI` across a register-only change (the memory kept). -/
theorem TI.mv {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {bp : Option Nat} {bs l : Nat} {V : BV} {m m' : MachineData}
    (h : TI t P T i first last s bp bs l V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) (hdi : m'.regs.rdi = m.regs.rdi)
    (h14 : m'.regs.r14 = m.regs.r14) (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx)
    (h9 : m'.regs.r9 = m.regs.r9) (h12 : m'.regs.r12 = m.regs.r12) (h10 : m'.regs.r10 = m.regs.r10) :
    TI t P T i first last s bp bs l V m' where
  tc := TC.mvq h.tc h.tc.rq rfl rfl rfl rfl (by rw [hmem]; exact h.tc.at_.mem)
    (by rw [hmem]; exact h.tc.at_.mach.rom.2) hrom hrsp hdf h15 hbx h11 h13
  s24 := h.s24
  rdi := by rw [hdi]; exact h.rdi
  r14 := by rw [h14]; exact h.r14
  r8 := by rw [h8]; exact h.r8
  rcx := by rw [hcx]; exact h.rcx
  r9 := by rw [h9]; exact h.r9
  s48 := h.s48
  s28 := h.s28
  s38 := h.s38
  r12 := by rw [h12]; exact h.r12
  r10 := by rw [h10]; exact h.r10

theorem lt_lea4q (a : BitVec 64) {x : Nat} (hx : x < 2 ^ 31) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 x).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4) = a + BitVec.ofNat 64 (4 * (x + 1)) := by
  rw [toInt_ofNat64 (by omega), show (Int64.toInt 4) = 4 from rfl,
    show ((x : Int) * ((4 : Nat) : Int)) = ((4 * x : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast, show BitVec.ofInt 64 4 = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 4 * x + 4 = 4 * (x + 1) by omega]

theorem lt_eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = decide (a = b) := by
  congr 1; apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1083-1087, 1077-1082**: one turn of the run loop. -/
theorem lt_1083 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l w k : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : RH t P T i first last s bp bs l w k V m) (hk : k + 1 < last) (hln : last ≤ P.n)
    (hlab : s.lab[k + 1]! < P.n) (hcs : s.cellstart.size = P.n) (hw : w < 2 ^ 31)
    (hl : l < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1088 1555) ∧ s.hits[s.lab[k + 1]!]! ≠ w ∧
          RE t P T i first last s bp bs l k V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1088 1555) ∧ s.hits[s.lab[k + 1]!]! = w ∧
          k + 2 = last ∧
          RE t P T i first last { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } bp bs l
            (k + 1) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1083 1555) ∧ s.hits[s.lab[k + 1]!]! = w ∧
          k + 2 < last ∧
          RH t P T i first last { s with cellstart := s.cellstart.set! s.lab[k + 1]! l } bp bs l w
            (k + 1) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1083⟩ := by
  have hT := hR.ti
  have hC := hT.tc
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hk1 : k + 1 < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hk1
  have hl3 : s.lab[k + 1]! < P.c3 := Nat.lt_of_lt_of_le hlab hF.c3
  obtain ⟨Fh, hFh⟩ := w3_load hm hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (k + 1))))) =
      BitVec.ofNat 64 s.lab[k + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rq.lab _ hk1, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hwv := hC.hits _ hlab
  have ehit : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 s.lab[k + 1]!))) =
      BitVec.ofNat 32 s.hits[s.lab[k + 1]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hwv, BitVec.ofInt_natCast]
  have hwlt : s.hits[s.lab[k + 1]!]! < 2 ^ 31 := by
    have := (hC.rq.marks.hits _ hl3).2; rw [hwv] at this; omega
  have ha1 : cellAddr 4 P.pl (k + 1) = m.regs.r15.toBitVec + m.regs.rax.toBitVec * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (Int64.toInt 4) := by
    rw [hC.lab, hR.rax, lt_mul4, cellAddr, show BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k + 1) = 4 * k + 4 by omega]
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
    refine at_eq hFh ?_
    kaddr
    simp only [cellAddr, hC.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [ehit]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (s.hits[s.lab[k + 1]!]! = w) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hR.rsi]
    rw [cond_z32]
    simp only [lt_eq32 (show s.hits[s.lab[k + 1]!]! < 2 ^ 32 by omega) (show w < 2 ^ 32 by omega)]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 s.lab[k + 1]! := by
    subst hs1; simp only [BitVec.ofInt_toInt]
  have hrbp1 : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 k := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, hR.rax]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.r11 = m.regs.r11 ∧ s1.regs.r9 = m.regs.r9 ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧ s1.status = sf := by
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
    -- 1077-1082
    rw [← e4] at hm hab
    have hc1 : s.lab[k + 1]! < P.c1 := Nat.lt_of_lt_of_le hlab hF.c1
    have hca : cellAddr 4 P.p1 s.lab[k + 1]! =
        s1.regs.r11.toBitVec + BitVec.ofNat 64 s.lab[k + 1]! * BitVec.ofInt 64 ((4 : Nat) : Int) := by
      rw [e14, hC.r11, lt_mul4]; rfl
    sym =>
    kstep 2
    kstep 1
    case h_mem => tactic =>
      refine at_eq (w1_load hm hc1).choose_spec ?_
      kaddr; rw [hrdx1]; first | exact hca | exact hca.symm | (rw [hca])
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[k + 1]!) 4 (l : Int) := by
      rw [← hX]; congr 1
      · kaddr; rw [hrdx1]; first | exact hca | exact hca.symm | (rw [hca])
      · rw [e9]; exact lt_st32 hl _ hT.rcx
    clear hX
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
    sym =>
    kstep 1
    tactic =>
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : ((sf2.sf != sf2.of) || sf2.zf) = decide (k + 2 = last) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
        e11, e13, hC.r13, hR.rax]
      rw [show (1#64 + BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 (k + 1) by
        apply BitVec.eq_of_toNat_eq; simp; omega]
      rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_le, decide_eq_decide]; omega
    refine pk_ckpt fun s2 hs2 => ?_
    have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (k + 1) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, e13, hR.rax]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have hrbp2 : s2.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
      subst hs2
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, e13, hR.rax,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm1 ∧
        s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
        s2.regs.r8 = m.regs.r8 ∧ s2.regs.rcx = m.regs.rcx ∧ s2.regs.rsi = m.regs.rsi ∧
        s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
        s2.regs.r11 = m.regs.r11 ∧ s2.regs.r9 = m.regs.r9 ∧
        s2.regs.rdi = m.regs.rdi ∧ s2.regs.r10 = m.regs.r10 ∧ s2.status = sf2 := by
      subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e14, e15, e16, e17, rfl⟩
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17⟩ := f1
    rw [← f4] at hm1 hab1
    have hT2 := hT.starts hlab hcs (v := l) hm1 hab1 f3 (by rw [f1]) (by rw [f2])
      (by rw [f5]) (by rw [f7]) (by rw [f13]) (by rw [f11]) (by rw [f15]) (by rw [f12])
      (by rw [f8]) (by rw [f9]) (by rw [f14]) (by rw [f6]) (by rw [f16])
    sym =>
    kstep 1
    tactic =>
    simp only [f17]
    by_cases hc2 : k + 2 = last
    · simp only [hcnd2, decide_eq_true hc2, ↓reduceIte]
      exact .done _ ⟨_, Or.inr (Or.inl ⟨rfl, hc, hc2, hT2, hrbp2⟩)⟩
    · simp only [hcnd2, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨_, Or.inr (Or.inr ⟨rfl, hc, by omega, hT2, hrax2,
        by rw [f10]; exact hR.rsi⟩)⟩
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hT1 := hT.mv e4 e3 e1 e2 e5 e7 e14 e11 e16 e12 e8 e9 e15 e6 e17
    exact .done _ ⟨V, Or.inl ⟨rfl, hc, hT1, hrbp1⟩⟩

end
end Track4.Sp.Fn.RefineSg
