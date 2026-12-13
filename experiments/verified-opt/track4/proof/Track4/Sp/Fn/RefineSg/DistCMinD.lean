import Track4.Sp.Fn.RefineSg.DistCMin

/-!
# `CellSeg`: the three-way insertion's join and loop test (285-290)

`mn_285`: `j + 1`, then `ptn[j] > level`? Back to the head (291) at `j + 1`, or out of the loop
(1292, `M1292` with `last = j + 1`). `MJ.toMS`: the step that changes nothing (`minStep`'s last
case) is already at the join.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem MJ.toMS {t : MachineData} {P : RP} {s : RefineSt P.n} {first j : Nat} {st : MinSt}
    {V : BV} {m : MachineData} (h : MJ t P s first j st V m) : MS t P s first j st V m :=
  ⟨h.dm, h.regs, h.rax, h.rdx, h.r14, h.s10⟩

theorem minStep_eq5 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ hits[st.2.2.2.2[j]!]! < st.1) (h4 : ¬ hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    minStep hits first st j = st := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3 h4
  simp [minStep, h1, h2, h3, h4]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **285-290**: `++j`; `ptn[j] > level`? -/
theorem mn_285 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hS : MS t P s first j st V m) (hj : j < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 291 1555) ∧ P.level < s.ptn[j]! ∧
          MH t P s first (j + 1) st V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1292 1555) ∧ s.ptn[j]! ≤ P.level ∧
          M1292 t P s first (j + 1) st V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 285⟩ := by
  have hD := hS.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hps : s.ptn[j]! < 2147483648 := by simpa using hD.rep.ptnSmall j hj
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.pp := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.s18
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  obtain ⟨Fp, hFp⟩ := ptn_load hm hj
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn j))) = BitVec.ofNat 32 s.ptn[j]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.ptn _ hj, mstate_ptn, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h18]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hS.rax]
    try bv_omega
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (j + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hS.r14,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.r9 = m.regs.r9 ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rdx = m.regs.rdx ∧ s1.regs.rdi.toBitVec = P.pp := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  have hlv : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by rw [e7]; exact hD.level
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e4 ▸ hFp) ?_
    kaddr
    simp only [cellAddr, e15, hrax, hd4, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hpa]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (s.ptn[j]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, hlv, pk_lo32]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  have hD1 := (hD.mv e4 e3 e1 e2 e6 e5 e7 e8).mv (m' := { s1 with status := sf }) rfl rfl rfl rfl
    rfl rfl rfl rfl
  have hR : MRegs P first st V { s1 with status := sf } := ⟨by rw [e9]; exact hS.regs.rsi,
    by rw [e10]; exact hS.regs.rbp,
    by rw [e11]; exact hS.regs.r9, by rw [e12]; exact hS.regs.rbx, by rw [e13]; exact hS.regs.r11,
    hS.regs.s28, hS.regs.s38, hS.regs.s40⟩
  by_cases hp : s.ptn[j]! ≤ P.level
  · simp only [hcnd, decide_eq_true hp, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hp, ⟨hD1, hR, hrax, by rw [e14]; exact hS.rdx, hr14,
      by rw [Nat.add_sub_cancel]; exact hS.s10⟩⟩)
  · simp only [hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by omega, ⟨hD1, hR, hrax, by rw [e14]; exact hS.rdx⟩⟩)

end

end Track4.Sp.Fn.RefineSg
