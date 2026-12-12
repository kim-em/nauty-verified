import Track4.Fn.Refine.Step1

/-!
# `refine`'s step: the scan `L407ec0` of the splitter cell's end, and its code

The scan by induction on `n - j`; then `longcode = MASH(longcode, split1 + split2)` and the test
`split1 == split2` (never true here: the cell has a second member).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- At `L407ece` (index 97): the scan found the cell's end `e`. -/
structure sp_Exit (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e : Nat)
    (s : MachineData) : Prop where
  at_ : At t P (sp_V1 V s1) s
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (e - 1)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 st.longcode ^^^ 27421#64
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 s1
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)
  lt : s1 < e
  en : e < P.n
  ce : e = Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1

theorem sp_ca_succ (p : BitVec 64) (j : Nat) :
    cellAddr 4 p j + BitVec.ofNat 64 4 = cellAddr 4 p (j + 1) := by
  simp only [cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sp_inc32 {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sp_inc32' {j : Nat} (hj : j + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64 j).toNat + 1#32) = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- **The scan `L407ec0`**, by induction on `n - j`. -/
theorem sp_scan (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 : Nat) (hF : Fixed t P ctx) (hsti : StI P st) :
    ∀ (k j : Nat) (s : MachineData), P.n - j = k → sp_Scan t P st V s1 j s →
      Eventually (step1 refineProg.toExecutable)
        (fun st' => st'.pc = refineProg.toExecutable.addrOf (min 97 709) ∧
          ∃ e, sp_Exit t P st V s1 e st'.data)
        ⟨s, refineProg.toExecutable.addrOf 91⟩ := by
  intro k
  induction k with
  | zero => intro j s hk h; have := h.jn; omega
  | succ k ih => ?_
  intro j s hk h
  have hn := hF.nlt
  have hj1 : j + 1 < P.n := by
    have hl := hsti.ptnLast
    have hg := h.gt
    have hjn := h.jn
    apply Classical.byContradiction; intro hc
    have e : j = P.n - 1 := by omega
    rw [e] at hg
    omega
  have hps := hsti.ptnSmall (j + 1) hj1
  obtain ⟨F5, h5⟩ := ptn_load h.at_.mem hj1
  have hsi : BitVec.ofNat 32 s.regs.rsi.toNat = BitVec.ofNat 32 P.level := by
    rw [sp_lo32, h.rsi]
  have hbx : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 j := by
    rw [sp_lo32, h.rbx]; apply BitVec.eq_of_toNat_eq; simp
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    kaddr
    sp_nz
    rw [h.rax, BitVec.add_comm]; exact (sp_ca_succ _ _).symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine lp_ckpt fun s2 hs2 => ?_
  have hfl := sp_sub_flags st.ptn[j + 1]! P.level hps hF.levlt
  have hp : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((sp_V1 V s1).ptn (j + 1)))) =
      BitVec.ofNat 32 st.ptn[j + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, h.rep.ptn (j + 1) hj1, BitVec.ofInt_natCast]; rfl
  have hsf : s2.status.sf = decide (st.ptn[j + 1]! < P.level) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [hp, hsi]
    first | exact hfl.1
  have hof : s2.status.of = false := by
    subst hs2
    simp (config := { zetaDelta := true }) only [hp, hsi]
    first | exact hfl.2.1
  have hzf : s2.status.zf = decide (st.ptn[j + 1]! = P.level) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [hp, hsi]
    first | exact hfl.2.2
  have hrax2 : s2.regs.rax.toBitVec = cellAddr 4 P.pp (j + 1) := by
    subst hs2
    sp_nz
    rw [h.rax, BitVec.add_comm]; exact sp_ca_succ _ _
  have hrbx2 : s2.regs.rbx.toBitVec = BitVec.ofNat 64 (j + 1) := by
    subst hs2
    sp_nz
    rw [Nat.shiftRight_zero, h.rbx, BitVec.add_comm]; exact sp_inc32' (by omega)
  have hr122 : s2.regs.r12.toBitVec = BitVec.ofNat 64 j := by
    subst hs2
    sp_nz
    first | (rw [hbx]; exact sp_zext32 (by omega))
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rcx = s.regs.rcx ∧ s2.regs.r14 = s.regs.r14 ∧ s2.regs.rbp = s.regs.rbp ∧
      s2.regs.r15 = s.regs.r15 ∧ s2.regs.rsi = s.regs.rsi := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  have hat2 : At t P (sp_V1 V s1) s2 :=
    ⟨⟨by rw [e2.1]; exact h.at_.mach.rsp, by rw [e2.2.1]; exact h.at_.mach.df,
      by rw [e2.2.2.1]; exact h.at_.mach.rom, by rw [e2.2.2.2.1]; exact h.at_.mach.absent⟩,
      h.at_.fr, by rw [e2.2.2.2.1]; exact h.at_.mem⟩
  have hce1 : Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1 =
      Hex.GraphIso.Nauty.cellEnd.go st.ptn P.level (P.n - (j + 1)) (j + 1) := by
    rw [h.ce, show P.n - j = (P.n - (j + 1)) + 1 by omega]
    exact sp_ce_next h.gt
  by_cases hgt : st.ptn[j + 1]! > P.level
  · have hsf' : s2.status.sf = false := by rw [hsf]; exact decide_eq_false (by omega)
    have hzf' : s2.status.zf = false := by rw [hzf]; exact decide_eq_false (by omega)
    sym => kstep 1; tactic =>
    simp only [hzf', hsf', hof, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, show (false == false) = true from rfl,
      show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    first
      | exact ih (j + 1) s2 (by omega) ⟨hat2, h.rep, hrax2, hrbx2,
          by rw [e2.2.2.2.2.2.2.2.2]; exact h.rsi, by rw [e2.2.2.2.2.1]; exact h.rcx,
          by rw [e2.2.2.2.2.2.1]; exact h.r14, by rw [e2.2.2.2.2.2.2.1]; exact h.rbp,
          by rw [e2.2.2.2.2.2.2.2.1]; exact h.r15, by have := h.le; omega, hj1, hgt, hce1⟩
  · have hce2 : Hex.GraphIso.Nauty.cellEnd st.ptn P.level s1 = j + 1 := by
      rw [hce1, show P.n - (j + 1) = (P.n - (j + 1) - 1) + 1 by omega]
      exact sp_ce_stop hgt
    have hex : sp_Exit t P st V s1 (j + 1) s2 :=
      ⟨hat2, hrbx2, by rw [Nat.add_sub_cancel]; exact hr122, by rw [e2.2.2.2.2.1]; exact h.rcx,
        by rw [e2.2.2.2.2.2.1]; exact h.r14, by rw [e2.2.2.2.2.2.2.1]; exact h.rbp,
        by rw [e2.2.2.2.2.2.2.2.1]; exact h.r15, by have := h.le; omega, hj1, hce2.symm⟩
    by_cases heq : st.ptn[j + 1]! = P.level
    · have hzf' : s2.status.zf = true := by rw [hzf]; exact decide_eq_true heq
      sym => kstep 1; tactic =>
      simp only [hzf', hof, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      first
        | exact .done _ ⟨rfl, _, ⟨hex.at_, hex.rbx, hex.r12, hex.rcx, hex.r14, hex.rbp, hex.r15,
            hex.lt, hex.en, hex.ce⟩⟩
    · have hsf' : s2.status.sf = true := by rw [hsf]; exact decide_eq_true (by omega)
      have hzf' : s2.status.zf = false := by rw [hzf]; exact decide_eq_false heq
      sym => kstep 1; tactic =>
      simp only [hzf', hsf', hof, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, show (false == false) = true from rfl,
        show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      first
        | exact .done _ ⟨rfl, _, ⟨hex.at_, hex.rbx, hex.r12, hex.rcx, hex.r14, hex.rbp, hex.r15,
            hex.lt, hex.en, hex.ce⟩⟩

end A

end Track4.Fn.RefineP
