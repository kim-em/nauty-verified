import Track4.Sp.Fn.RefineSg.NtLTF

/-!
# `NtTailSeg`, part G: a later fragment's key (1067-1075)

`w = HITS[lab[l]]`, `MASH(w)`; to the run loop (1083) or, when `l = last - 1`, to the singleton
store (1136).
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

theorem lt_lea0 {v : Nat} (hv : v < 2 ^ 62) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * v) := by
  rw [toInt_ofNat64 (by omega), show (Int64.toInt 0) = 0 from rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero,
    show ((v : Int) * ((4 : Nat) : Int)) = ((4 * v : Nat) : Int) by rw [Int.natCast_mul, Int.mul_comm],
    BitVec.ofInt_natCast]

theorem TC.hsh {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat} {s : RefineSt P.n}
    {V : BV} {m : MachineData} (h : TC t P T i first last s V m) (x : Nat) :
    TC t P T i first last (s.hash x) V m :=
  ⟨h.at_, ⟨h.rq.lab, h.rq.ptn, h.rq.nc, h.rq.act, h.rq.starts, h.rq.queue, h.rq.marks,
    h.rq.ptnSmall⟩, h.hits, h.cells, h.s74, h.s18, h.s30, h.s40, h.s10, h.s70, h.lab, h.hitsp,
    h.r11, h.r13⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1067-1075**. -/
theorem lt_1067 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (q : Nat) (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hA : F2 t P T i first last s s.longcode q bp bs l V m) (hl : l + 1 ≤ last) (hln : last ≤ P.n)
    (hq : s.queue.size = q + 1) (hlab : s.lab[l]! < P.n) (hlc : s.longcode < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1083 1555) ∧ l + 1 < last ∧
          RH t P T i first last (s.hash s.hits[s.lab[l]!]!) bp bs l s.hits[s.lab[l]!]! l V'
            m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1136 1555) ∧ l + 1 = last ∧
          R1 t P T i first last (s.hash s.hits[s.lab[l]!]!) bp bs l V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1067⟩ := by
  have hC := hA.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hln' : l < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hln'
  have hl3 : s.lab[l]! < P.c3 := Nat.lt_of_lt_of_le hlab hF.c3
  obtain ⟨Fh, hFh⟩ := w3_load hm hl3
  have elb : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab l))) = BitVec.ofNat 32 s.lab[l]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rq.lab l hln', BitVec.ofInt_natCast]
  have hw := hC.hits _ hlab
  have hwlt : s.hits[s.lab[l]!]! < 2 ^ 31 := by
    have := (hC.rq.marks.hits _ hl3).2; rw [hw] at this; omega
  have ehit : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 s.lab[l]!))) =
      BitVec.ofNat 32 s.hits[s.lab[l]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hw, BitVec.ofInt_natCast]
  have hlabn : s.lab[l]! < 2147483648 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; rw [hA.r9, pk_ca, lt_mul4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 s.lab[l]! := by
    subst hs1; exact pk_sext hlabn
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 l := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hA.rcx,
      pk_sext (show l < 2147483648 by omega)]
  have hrdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sext hlabn]
    exact lt_lea0 (by omega)
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r8 = m.regs.r8 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbp = m.regs.rbp ∧ s1.regs.r9 = m.regs.r9 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  rw [← e4] at hFh
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFh ?_
    kaddr
    simp only [cellAddr, e7, hC.hitsp, hrsi1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ehit]
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (l + 1 < last) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      e11, e14, hC.r13, hA.rcx]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt, decide_eq_decide]; omega
  have esw : BitVec.setWidth 64 (BitVec.ofNat 32 s.hits[s.lab[l]!]!) =
      BitVec.ofNat 64 s.hits[s.lab[l]!]! := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine pk_ckpt fun s2 hs2 => ?_
  have hr8 : s2.regs.r8.toBitVec = BitVec.ofNat 64 (mash s.longcode s.hits[s.lab[l]!]!) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, e12, hA.r8, esw]
    rw [BitVec.add_comm]; exact pk_mash_bv _ _ hlc hwlt
  have hrsi : s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[s.lab[l]!]! := by
    subst hs2
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have g1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = m.dmem ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rdi = m.regs.rdi ∧ s2.regs.r10 = m.regs.r10 ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.r13 = m.regs.r13 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbp = m.regs.rbp ∧ s2.regs.r9 = m.regs.r9 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.rdx = s1.regs.rdx ∧ s2.status = sf := by
    subst hs2
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e13, e14, e15, e16, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g13, g14, g15, g16, g17, g18, g19⟩ := g1
  have hT : TI t P T i first last (s.hash s.hits[s.lab[l]!]!) bp bs l V s2 :=
    { tc := TC.hsh (TC.mvq hC hC.rq rfl rfl rfl rfl (by rw [g4]; exact hm) (by rw [g4]; exact hab)
        g3 g1 g2 g5 g7 g10 g11) _
      s24 := by rw [hA.s24, ← hq]; rfl
      rdi := by
        rw [g8, hA.rdi]; show _ = BitVec.ofNat 64 (s.queue.size - 1); rw [hq, Nat.add_sub_cancel]
      r14 := by
        rw [g13, hA.r14]; show _ = BitVec.ofNat 32 (s.queue.size - 1); rw [hq, Nat.add_sub_cancel]
      r8 := hr8
      rcx := by rw [g14]; exact hA.rcx
      r9 := by rw [g16]; exact hA.r9
      s48 := hA.s48
      s28 := hA.s28
      s38 := hA.s38
      r12 := by rw [g6]; exact hA.r12
      r10 := by rw [g9]; exact hA.r10 }
  sym =>
  kstep 1
  tactic =>
  simp only [g19]
  by_cases hc : l + 1 < last
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨V, Or.inl ⟨rfl, hc, ⟨hT, by rw [g17]; exact hrax1, hrsi⟩⟩⟩
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨V, Or.inr ⟨rfl, by omega, ⟨hT, by rw [g15]; exact hA.rbp,
      by rw [g18]; exact hrdx1⟩⟩⟩

end
end Track4.Sp.Fn.RefineSg
