import Track4.Fn.Refine.Step4

/-!
# `refine`'s step: the splitter cell into `workset` (`L407f20`, indices 114 to 125)

`for (i = split1; i <= split2; ++i) ADDELEMENT(workset, lab[i])`, by induction on `split2 + 1 -
i`; the `bit[]` load (index 120) in its own section (`use_load_rom`).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- The members `lab[lo .. k-1]` as a set. -/
def sp_wsPart (n : Nat) (lab : Array Nat) (lo k : Nat) : VSet n :=
  (List.range (k - lo)).foldl (fun w o => w.insert lab[lo + o]!) .empty

theorem sp_wsPart_succ (n : Nat) (lab : Array Nat) {lo k : Nat} (h : lo ≤ k) :
    sp_wsPart n lab lo (k + 1) = (sp_wsPart n lab lo k).insert lab[k]! := by
  unfold sp_wsPart
  rw [show k + 1 - lo = (k - lo) + 1 by omega, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show lo + (k - lo) = k by omega]

theorem sp_wsPart_lo (n : Nat) (lab : Array Nat) (lo : Nat) :
    sp_wsPart n lab lo lo = .empty := by
  simp [sp_wsPart]

theorem sp_wsPart_end (n : Nat) (lab : Array Nat) (lo hi : Nat) :
    sp_wsPart n lab lo (hi + 1) = Hex.GraphIso.Nauty.worksetOf n lab lo hi := rfl

/-- The values with `workset`'s words `w`. -/
def sp_W (V : BV) (s1 lc e : Nat) (w : Nat → BitVec 64) : BV :=
  { sp_V2 V s1 lc e with ws := w }

/-- The registers the loop keeps. -/
structure sp_K5 (P : RP) (s1 e : Nat) (s : MachineData) : Prop where
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 e
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (e - 1)
  r13 : s.regs.r13.toBitVec = P.pS
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- At `L407f20` (index 114), before `lab[k]`. -/
structure sp_Or (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e k : Nat)
    (w : Nat → BitVec 64) (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P (sp_W V s1 st.longcode e w)
  ws : SetRep w P.M (sp_wsPart P.n st.lab s1 k)
  rcx : s.regs.rcx.toBitVec = P.pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 k
  keep : sp_K5 P s1 e s
  le : s1 ≤ k
  ke : k ≤ e

/-- At index 120, the `bit[]` load for `lab[k]`. -/
structure sp_O120 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e k : Nat)
    (w : Nat → BitVec 64) (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P (sp_W V s1 st.longcode e w)
  ws : SetRep w P.M (sp_wsPart P.n st.lab s1 k)
  rcx : s.regs.rcx.toBitVec = P.pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1)
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (st.lab[k]! % 64)
  eax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (st.lab[k]! / 64)
  keep : sp_K5 P s1 e s
  le : s1 ≤ k
  ke : k ≤ e

/-- At index 122, after the `bit[]` load and `cltq`. -/
structure sp_O122 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s1 e k : Nat)
    (w : Nat → BitVec 64) (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P (sp_W V s1 st.longcode e w)
  ws : SetRep w P.M (sp_wsPart P.n st.lab s1 k)
  rcx : s.regs.rcx.toBitVec = P.pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (k + 1)
  rdx : s.regs.rdx.toBitVec = bitAt (st.lab[k]! % 64)
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (st.lab[k]! / 64)
  keep : sp_K5 P s1 e s
  le : s1 ≤ k
  ke : k ≤ e

section R
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 4000000 in
/-- Indices 120, 121: `mov bit(,%rdx,8), %rdx; cltq`. -/
theorem sp_or_rom (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (st : RefineSt P.n) (V : BV) (s1 e k : Nat) (w : Nat → BitVec 64) (s : MachineData)
    (hF : Fixed t P ctx) (hsti : StI P st) (hen : e < P.n) (h : sp_O120 t P st V s1 e k w s) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 122 ∧
        sp_O122 t P st V s1 e k w st'.data)
      ⟨s, refineProg.toExecutable.addrOf 120⟩ := by
  have hj : st.lab[k]! % 64 < 64 := Nat.mod_lt _ (by decide)
  have hkn : k < P.n := by have := h.ke; omega
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', h.rdx, BitVec.setWidth_eq]
    rw [lp_bit_addr hj]
    exact loadInt_none (by decide) (h.mach.absent (8 * (st.lab[k]! % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', h.rdx, BitVec.setWidth_eq]
    rw [lp_bit_addr hj, h.mach.rom]
    exact hF.bit _ hj
  kstep 1
  tactic =>
  refine lp_ckpt fun s2 hs2 => ?_
  have hlk : st.lab[k]! / 64 < 2147483648 := by have := hsti.labSmall k hkn; have := hF.nlt; omega
  have hrax : s2.regs.rax.toBitVec = BitVec.ofNat 64 (st.lab[k]! / 64) := by
    subst hs2
    sp_nz
    first | (rw [h.eax, lp_sext hlk])
  have hrdx : s2.regs.rdx.toBitVec = bitAt (st.lab[k]! % 64) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rcx = s.regs.rcx ∧ s2.regs.rbp = s.regs.rbp ∧ True ∧
      s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧
      s2.regs.r13 = s.regs.r13 ∧ s2.regs.r14 = s.regs.r14 ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e2
  refine .done _ ⟨rfl, ⟨by rw [e1]; exact h.mach.rsp, by rw [e2]; exact h.mach.df,
    by rw [e3]; exact h.mach.rom, by rw [e4]; exact h.mach.absent⟩, by rw [e4]; exact h.mem, h.ws,
    by rw [e5]; exact h.rcx, by rw [e6]; exact h.rbp, hrdx, hrax,
    ⟨by rw [e8]; exact h.keep.rbx, by rw [e9]; exact h.keep.r12, by rw [e10]; exact h.keep.r13,
      by rw [e11]; exact h.keep.r14, by rw [e12]; exact h.keep.r15⟩, h.le, h.ke⟩

end R

end Track4.Fn.RefineP
