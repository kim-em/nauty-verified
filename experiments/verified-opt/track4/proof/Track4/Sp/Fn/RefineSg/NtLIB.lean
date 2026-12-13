import Track4.Sp.Fn.RefineSg.NtLIA

/-!
# `refine_sg`'s cell loop, `NtInsSeg` part B: `MASH(w1)`, `MASH(v2)` (614-626)

`ni_614`: slot `0x08 := MASH(MASH(lc, w1), v2)`, `r11 := CELLSTART`, `r10 := &lab[first]`; to the
join when `v2 = last` (one fragment), else 627.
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
/-- **614-626**. -/
theorem ni_614 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first last : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hM : NlM614 t P T i b first last st V m) (hp : NlInsPre P b first last st) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ last = st.2.1 ∧
          NlE t P T i (niH b first st) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 627 1555) ∧ last ≠ st.2.1 ∧
          IS t P T i (niH b first st) first st.2.1 st.2.2.2.1 last V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 614⟩ := by
  have hC := hM.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlc := hC.lc
  have hw1 := hp.w1
  have hv2 : st.2.1 < P.n := by have := hp.v23; have := hp.v3l; have := hp.ln; omega
  have hl : last ≤ P.n := hp.ln
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 (mstate b first st.2.2.2.2).longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.code
  have h78 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s78.width (V.fr .s78))) = P.p1 := by
    rw [show RSF.s78.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hM.s78
  have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) =
      P.pl + BitVec.ofNat 64 (4 * first) := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hM.s38
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  obtain ⟨F78, hF78⟩ := fr_load hm .s78
  obtain ⟨F38, hF38⟩ := fr_load hm .s38
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF78 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h08, h78, h38]
  sym =>
  kstep 6
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec =
      BitVec.ofNat 64 (mash (mash (mstate b first st.2.2.2.2).longcode st.1) st.2.1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hM.rcx, hM.r8]
    have hlc0 : (b.hash first).longcode < 2 ^ 31 := hlc
    rw [BitVec.add_comm (BitVec.ofNat 64 st.1), pk_mash_bv _ _ hlc0 (by omega), BitVec.add_comm,
      pk_mash_bv _ _ (Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)) (by omega)]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r8 = m.regs.r8 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.r11.toBitVec = P.p1 ∧ s1.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * first) := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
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
  have h14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 st.2.1 := by
    rw [e10]; exact hM.r14
  have hsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by
    rw [e12]; exact hM.rsi
  have hx08 : BitVec.ofInt 64 s1.regs.rax.toBitVec.toInt =
      BitVec.ofNat 64 (niH b first st).longcode := by rw [BitVec.ofInt_toInt, hrax]; rfl
  generalize s1.regs.rax.toBitVec.toInt = x08 at hm1 hx08
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (st.2.1 = last) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, h14, hsi]
    exact nr_cmp_eq32 (by omega) (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have f0 : s2.regs = s1.regs ∧ s2.dmem = dm1 ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
      s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5⟩ := f0
  rw [← f2] at hm1 hab1
  have hN : NlM t P T (niH b first st) { V with fr := setF V.fr .s08 x08 } s2 :=
    NlM.re (m' := s2) (b' := niH b first st) (V' := { V with fr := setF V.fr .s08 x08 }) hC hm1 hab1 (by rw [f3, e3]) (by rw [f1, e1]) (by rw [f4, e2]) (by rw [f1, e6])
      (by rw [f1, e5]) (by rw [f1, e7]) (pk_frOk hC.at_.fr .s08 x08 (by decide))
      (ni_rep_hash (ni_rep_hash (pk_rep_fr hC.rep .s08 x08 (by decide)) _) _) rfl rfl rfl
      (by show BitVec.ofInt 64 (setF V.fr .s08 x08 .s08) = _; rw [setF_self]; exact hx08)
      (Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide))
      (setF_ne (f := RSF.s08) (g := RSF.s74) V.fr x08 (by decide))
      (setF_ne (f := RSF.s08) (g := RSF.s18) V.fr x08 (by decide))
      (setF_ne (f := RSF.s08) (g := RSF.s30) V.fr x08 (by decide))
      (setF_ne (f := RSF.s08) (g := RSF.s40) V.fr x08 (by decide))
  have h10 : BitVec.ofInt 64 (setF V.fr .s08 x08 .s10) = BitVec.ofNat 64 i := by
    rw [setF_ne _ _ (by decide)]; exact hM.s10
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f5, hcnd]
  by_cases hc : st.2.1 = last
  · simp only [decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨_, Or.inl ⟨rfl, hc.symm, hN, by rw [f1]; exact e14, h10⟩⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨_, Or.inr ⟨rfl, fun h => hc h.symm, hN, ⟨h10, ?_, ?_, by rw [f1]; exact e14,
      by rw [f1]; exact e15, by rw [f1, e9]; exact hM.r8, by rw [f1, e10]; exact hM.r14,
      by rw [f1, e11]; exact hM.rbp, by rw [f1, e12]; exact hM.rsi,
      by rw [f1, e13]; exact hM.r13⟩⟩⟩
    · show BitVec.ofInt 32 (setF V.fr .s08 x08 .s70) = _
      rw [setF_ne _ _ (by decide)]; exact hM.s70
    · show BitVec.ofInt 32 (setF V.fr .s08 x08 .s28) = _
      rw [setF_ne _ _ (by decide)]; exact hM.s28

end

end Track4.Sp.Fn.RefineSg
