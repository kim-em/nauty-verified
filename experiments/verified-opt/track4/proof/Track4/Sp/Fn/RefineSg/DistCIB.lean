import Track4.Sp.Fn.RefineSg.DistCIA

/-!
# `InstSeg`, part B: `MASH(w2)`, `MASH(v2)` (1292-1301), the first tests (1302-1305)

`ia_1292`: slot `0x08 := MASH(MASH(lc, w2), v2)`, `r13d := first`; `ia_1302`: `v2 = last`
(unreached), `v2 = first + 1`? (1306 or 1310).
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

theorem ia_cmp_eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b) == BitVec.zero 32) = decide (a = b) := by
  rw [cond_z32]
  by_cases h : a = b
  · simp [h]
  · simp only [h, decide_false, decide_eq_false_iff_not]
    intro h'
    apply h
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem ia_lo32 (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.ofNat 32 r.toNat = BitVec.ofNat 32 a := by
  show BitVec.ofNat 32 r.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat]; exact hr

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1292-1301**. -/
theorem ia_1292 (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hM : M1292 t P s first last st V m)
    (hp : InstPre P s first last st) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1302 1555) ∧ ∃ V',
        DiIP t P (iaH s first st) first st.2.1 st.2.2.2.1 last V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1292⟩ := by
  have hD := hM.dm
  have hg := hM.regs
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlc := hD.lc
  have hw2 := hp.w2
  have hv2 : st.2.1 < P.n := by have := hp.v23; have := hp.v3l; have := hp.ln; omega
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 (mstate s first st.2.2.2.2).longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.code
  have h40 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s40))) =
      BitVec.ofNat 32 first := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hg.s40
  have hr9 : m.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.2.1 := by
    rw [hg.r9, cw_of_le hw2]
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  obtain ⟨F40, hF40⟩ := fr_load4 hm .s40 rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h40]
  sym =>
  kstep 6
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64
      (mash (mash (mstate s first st.2.2.2.2).longcode st.2.2.1) st.2.1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hM.rdx]
    have hlc' : (s.hash first).longcode < 2 ^ 31 := hlc
    rw [BitVec.add_comm m.regs.r9.toBitVec, ia_lo_add _ _ _ hr9, pk_mash_bv _ _ hlc' (by omega),
      BitVec.add_comm (BitVec.ofNat 64 st.2.1),
      pk_mash_bv _ _ (Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)) (by omega)]
  have hr13 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  rw [← e4] at hm hab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by (try kaddr); rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : s1.regs.rax.toBitVec.toInt = y at hm1
  have hy : BitVec.ofInt 64 y = BitVec.ofNat 64
      (mash (mash (mstate s first st.2.2.2.2).longcode st.2.2.1) st.2.1) := by
    rw [← hY, BitVec.ofInt_toInt, hrax]
  clear hY
  refine pk_ckpt fun s2 hs2 => ?_
  have f1 : s2.dmem = dm1 ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbx = m.regs.rbx ∧ s2.regs.rdx = m.regs.rdx ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.r13 = s1.regs.r13 := by
    subst hs2; exact ⟨rfl, e3, e1, e2, e6, e5, e7, e8, e9, e10, e11, e12, e13, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := f1
  have hm2 : s2.dmem =⋆ Body P { V with fr := setF V.fr .s08 y } := by rw [f1]; exact hm1
  have hab2 : Absent sparseBit 512 s2.dmem := by rw [f1]; exact hab1
  have hDM := hD.di_sethash2 st.2.2.1 st.2.1 y hy s2 hm2 hab2 f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, hDM, ⟨by rw [f11]; exact hg.rbp, by rw [f9]; exact hg.rbx,
    by rw [f12]; exact hM.r14, by rw [f14]; exact hr13, by rw [f13]; exact hg.r11,
    by rw [f10]; exact hM.rdx, ?_, ?_⟩⟩
  · show BitVec.ofInt 32 (setF V.fr .s08 y .s28) = _; rw [setF_ne _ _ (by decide)]; exact hg.s28
  · show BitVec.ofInt 32 (setF V.fr .s08 y .s10) = _; rw [setF_ne _ _ (by decide)]; exact hM.s10

theorem DiIP.mv {t : MachineData} {P : RP} {σ : RefineSt P.n} {first v2 v3 last : Nat} {V : BV}
    {m m' : MachineData} (h : DiIP t P σ first v2 v3 last V m) (hr : m'.regs = m.regs)
    (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom) (hdf : m'.df = m.df) :
    DiIP t P σ first v2 v3 last V m' :=
  ⟨h.dm.mv hmem hrom (by rw [hr]) hdf (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]),
    h.rg.mv (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr])⟩

set_option maxHeartbeats 8000000 in
/-- **1302-1305**: `v2 = last` (unreached); `v2 = first + 1`? -/
theorem ia_1302 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hS : DiIP t P σ first v2 v3 last V m)
    (h1 : first < v2) (h2 : v2 < v3) (h3 : v3 ≤ last) (hl : last ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => DiIP t P σ first v2 v3 last V m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1306 1555) ∧ v2 = first + 1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 1310 1555) ∧ v2 ≠ first + 1)))
      ⟨m, refineSgProg.toExecutable.addrOf 1302⟩ := by
  have hg := hS.rg
  have hm := hS.dm.at_.mem
  have hrsp := hS.dm.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hbp := ia_lo32 _ _ hg.rbp
  have h14 := ia_lo32 _ _ hg.r14
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, hg.rbp, hg.r14, hbp, h14]
    rw [ia_cmp_eq32 (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = m.regs ∧ s1.dmem = m.dmem ∧ s1.rom = m.rom ∧ s1.df = m.df ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5⟩ := e1
  rw [← f2] at hm
  sym =>
  kstep 1
  tactic =>
  simp only [f5, hcnd, Bool.false_eq_true, ↓reduceIte]
  have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) =
      BitVec.ofNat 32 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hg.s28
  have hbp1 : BitVec.ofNat 32 s1.regs.rbp.toNat = BitVec.ofNat 32 v2 := by rw [f1]; exact hbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s28 rfl).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h28, hbp1]
  refine gen_status _ _ fun sf2 hsf2 => ?_
  simp only at hsf2 ⊢
  have hcnd2 : sf2.zf = decide (v2 = first + 1) := by
    rw [← hsf2]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32]
    exact ia_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = m.regs ∧ s2.dmem = m.dmem ∧ s2.rom = m.rom ∧ s2.df = m.df ∧
      s2.status = sf2 := by
    subst hs2; exact ⟨f1, f2, f3, f4, rfl⟩
  clear hs2
  obtain ⟨g1, g2, g3, g4, g5⟩ := e2
  have hIP := hS.mv g1 g2 g3 g4
  sym =>
  kstep 1
  tactic =>
  simp only [g5, hcnd2]
  by_cases hc : v2 = first + 1
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨hIP, Or.inl ⟨rfl, hc⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨hIP, Or.inr ⟨rfl, hc⟩⟩

end

end Track4.Sp.Fn.RefineSg
