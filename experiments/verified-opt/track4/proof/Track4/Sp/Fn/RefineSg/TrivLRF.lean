import Track4.Sp.Fn.RefineSg.TrivLRE

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the second singleton start (915-921)
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The starts after the second singleton test (`v3 = v2 + h`). -/
def tlst2 {n : Nat} (w : RefineSt n) (v2 h : Nat) : Array Nat :=
  if (v2 + h == v2 + 1) = true then w.cellstart.set! w.lab[v2]! n else w.cellstart

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **915-921**: `v3 = v2 + 1` -> `CELLSTART[lab[v2]] := n`. -/
theorem tl_915 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
    (hfn : v2 < P.n) (hlx : w.lab[v2]! < P.n) (hcs : w.cellstart.size = P.n) (hh : 0 < h) (hvh : v2 + h ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 922 ∧ ∃ V',
        TLQ t P L q { w with cellstart := tlst2 w v2 h } first v2 h V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 915⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hdx := hS.rdx
  have hbx := hS.rbx
  have hS1 := hS
  have g1 : s.regs.rcx = s.regs.rcx ∧ s.regs.rdx = s.regs.rdx := ⟨rfl, rfl⟩
  obtain ⟨g1, g2⟩ := g1
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (h = 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, g2, hdx, hcx, cond_z32]
    by_cases e : h = 1
    · simp [e]
    · rw [decide_eq_false e, decide_eq_false]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
  refine pk_ckpt fun s2 hs2 => ?_
  have hS2 : TLQ t P L q w first v2 h V s2 := by
    subst hs2; exact hS1.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have k1 : s2.status = sf ∧ s2.regs.rcx = s.regs.rcx := by
    subst hs2; exact ⟨rfl, g1⟩
  clear hs2
  obtain ⟨k1, k2⟩ := k1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, k1, hz]
  by_cases e : h = 1
  · simp only [decide_eq_true e, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ec : tlst2 w v2 h = w.cellstart.set! w.lab[v2]! P.n := by simp [tlst2, e]
    rw [ec]
    have hC2 := hS2.c
    have hm2 := hC2.at_.mem
    have hab2 := hC2.at_.mach.rom.2
    have hrsp2 := hC2.at_.mach.rsp
    have hlab : V.lab v2 = (w.lab[v2]! : Int) := hC2.rep.lab v2 hfn
    generalize hx : w.lab[v2]! = x at hlab hlx
    have hx1 : x < P.c1 := by have := hF.c1; omega
    have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s40.width (V.fr .s40))) =
        cellAddr 4 P.pl v2 := by
      rw [show RSF.s40.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hS2.s40
    obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm2
    obtain ⟨Fl, hFl⟩ := lab_load hm2 hfn
    have el := tl_ldsx hlab (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm2 .s40).choose_spec ?_
      kaddr; rw [hrsp2, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFN ?_
      kaddr; rw [hrsp2, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
    case h_len => exact hbl
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28, hbv]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      kaddr
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
    refine pk_ckpt fun s3 hs3 => ?_
    have hsi3 : s3.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
      subst hs3
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
        pk_ofInt32_nat]
    have hax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 x := by subst hs3; rfl
    have e3 : TLS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f3 : s3.dmem = s2.dmem ∧ s3.regs.rbx = s2.regs.rbx ∧ s3.regs.rdx = s2.regs.rdx ∧
        s3.regs.r8 = s2.regs.r8 ∧ s3.regs.r10 = s2.regs.r10 ∧ s3.regs.rcx = s2.regs.rcx := by
      subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs3
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f3
    rw [← f1] at hm2 hab2
    have hbp3 : s3.regs.rbp.toBitVec = P.p1 := by rw [e3.rbp]; exact hC2.rbp
    obtain ⟨Fs, hFs⟩ := w1_load hm2 hx1
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFs ?_
      kaddr; simp only [cellAddr, hbp3, hax3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm3, hab3⟩ := tl_w1_st hm2 hab2 hx1 hX
      (by kaddr; simp only [cellAddr, hbp3, hax3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
          try bv_omega)
    clear hX
    rw [tc_st32 _ _ hsi3 (by omega)] at hm3
    refine pk_ckpt fun s4 hs4 => ?_
    have e4 : TLS s4 s3 := by subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f4 : s4.dmem = dm1 ∧ s4.regs.rbx = s3.regs.rbx ∧ s4.regs.rdx = s3.regs.rdx ∧
        s4.regs.r8 = s3.regs.r8 ∧ s4.regs.r10 = s3.regs.r10 ∧ s4.regs.rcx = s3.regs.rcx := by
      subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs4
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := f4
    rw [← j1] at hm3 hab3
    have hrep := tl_rep_cs hC2.rep hlx hcs P.n
    exact .done _ ⟨rfl, _, hS2.re hm3 hab3 (e4.tr e3) (j2.trans f2) (j3.trans f3) (j4.trans f4)
      (j5.trans f5) rfl hrep rfl rfl rfl rfl rfl⟩
  · simp only [decide_eq_false e, Bool.not_false, ↓reduceIte]
    have ec : tlst2 w v2 h = w.cellstart := by simp [tlst2]; omega
    rw [ec]
    exact .done _ ⟨rfl, V, hS2⟩

end

end Track4.Sp.Fn.RefineSg
