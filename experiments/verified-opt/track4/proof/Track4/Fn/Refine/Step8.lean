import Track4.Fn.Refine.Step7

/-!
# `refine`'s step: back from `memset` (indices 112, 113)

The body again, with `workset`'s words zero (`memset`'s `Ret`), then `rcx = lab` and the loop's
head `L407f20` with the empty set.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF setF_self setF_ne NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-- `memset`'s `Ret` memory is the body with `workset` zero. -/
theorem sp_ret_body {m : Mem 64} {P : RP} {W : BV} (a : BitVec 64) (ha : a = P.r - 256#64)
    (h : m =⋆ Owned 8 a ⋆ (Reserve 0 a ⋆ (CellsAt 8 P.pS (fun _ => 0) P.M ⋆
      (Owned 24 (P.r - 280#64) ⋆ sp_R9 P W)))) :
    m =⋆ Body P { W with ws := fun _ => 0#64 } := by
  subst ha
  have e : ∀ X : Mem 64 → Prop, Reserve 0 (P.r - 256#64) ⋆ X = X := fun X => by
    simp only [Reserve, Owned.zero, emp_sep]
  rw [e, words_zero] at h
  rw [sp_body_call, sp_R9_ws]
  exact h

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- Index 112 to `L407f20`: `rcx = lab`, the loop with `k = split1` and the empty set. -/
theorem sp_112 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (st : RefineSt P.n)
    (V : BV) (s1 e : Nat) (s : MachineData) (hF : Fixed t P ctx)
    (hfr : FrOk t P (sp_V2 V s1 st.longcode e).fr) (hmach : Mach t P s)
    (hm : s.dmem =⋆ Body P (sp_W V s1 st.longcode e (fun _ => 0#64)))
    (hk : sp_Keep P s1 e s) (hlt : s1 < e) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 114 ∧
        sp_Or t P st V s1 e s1 (fun _ => 0#64) st'.data)
      ⟨s, refineProg.toExecutable.addrOf 112⟩ := by
  obtain ⟨F1, h1⟩ := fr_load hm .s48
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hmach.rsp]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  refine lp_ckpt fun s2 hs2 => ?_
  have hrcx : s2.regs.rcx.toBitVec = P.pl := by
    subst hs2
    first
      | (sp_nz; rw [show RF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl];
         exact hfr.args.lab)
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = s.dmem ∧
      s2.regs.rbp = s.regs.rbp ∧ s2.regs.rbx = s.regs.rbx ∧ s2.regs.r12 = s.regs.r12 ∧
      s2.regs.r13 = s.regs.r13 ∧ s2.regs.r14 = s.regs.r14 ∧ s2.regs.r15 = s.regs.r15 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e2
  refine .done _ ⟨rfl, ⟨by rw [e1]; exact hmach.rsp, by rw [e2]; exact hmach.df,
    by rw [e3]; exact hmach.rom, by rw [e4]; exact hmach.absent⟩, by rw [e4]; exact hm, ?_,
    hrcx, by rw [e5]; exact hk.rbp,
    ⟨by rw [e6]; exact hk.rbx, by rw [e7]; exact hk.r12, by rw [e8]; exact hk.r13,
      by rw [e9]; exact hk.r14, by rw [e10]; exact hk.r15⟩, Nat.le_refl _, Nat.le_of_lt hlt⟩
  rw [sp_wsPart_lo]
  exact NautyVerified.Spec.setRep_empty hF.nM

end A

end Track4.Fn.RefineP
