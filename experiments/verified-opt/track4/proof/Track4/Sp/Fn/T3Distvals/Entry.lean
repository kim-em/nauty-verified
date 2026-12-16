import Track4.Sp.Fn.T3Distvals.Base

/-!
# `t3s_distvals`: the guard and the prologue (indices 0 to 15, any layout)

`entry_spec`: `n ≤ work4_sz` and `n > 0`, so neither `ja` nor `jle` goes to the fallback
(index 96); the five pushes (gcc's frame slots 5 to 1, `SavedT`), `rbx = dist`, `ebp = n`,
`r13 = g->v`, `r14 = g->d`, `r12 = g->e`, `r9 = work4`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

variable [WellFormedLayout dvProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 0 to 15. -/
theorem entry_spec (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (hm : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (DX G sg L pd D dcap qSz q Qm R))
    (hrdi : t.regs.rdi.toBitVec = sg) (hdf : t.df = false) (hrdx : t.regs.rdx.toBitVec = pd) (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 30) (hn0 : 0 < n) (hnq : (n : Int) ≤ qSz) (hq0 : 0 ≤ qSz) (hq : qSz < 2 ^ 47)
    (K : ∀ vs s, SavedT t vs → B t.regs.rsp.toBitVec pd L n q t.regs.r15 s →
      s.regs.rcx = t.regs.rcx → s.regs.rsi = t.regs.rsi →
      (s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra (DX G sg L pd D dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 16⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨t, dvProg.toExecutable.addrOf 0⟩ := by
  have hK : Hd _ := K
  clear K
  obtain ⟨Fa, hFa⟩ := w4sz_load hm
  sym =>
  kstep 1
  tactic =>
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.rcx.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hrcx, signExtend_ofNat32' (by omega)]
  simp only [e1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFa ?_
    kaddr
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt st
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofInt 64 qSz := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vt; subst hvt
  have hbe := be_cond' (BitVec.ofNat 64 n) (BitVec.ofInt 64 qSz)
  have hle : (BitVec.ofNat 64 n).toNat ≤ (BitVec.ofInt 64 qSz).toNat := by
    have hq' : (BitVec.ofInt 64 qSz).toNat = qSz.toNat := by
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hq0 (by simp; omega)]
    have h3 : n ≤ qSz.toNat := (Int.le_toNat hq0).mpr hnq
    rw [BitVec.toNat_ofNat, hq', Nat.mod_eq_of_lt (by omega)]
    exact h3
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl, ← Bool.not_or, hbe, decide_eq_true hle,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 0
  kstep 1
  tactic =>
  rename_i vb _
  have hvb : vb = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self, u64_ofNat', BitVec.ofNat_toNat, hrcx]
  clear_value vb; subst hvb
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  obtain ⟨F5, hF5⟩ := slot_load hm (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm1 := slot_store hm (i := 5) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hF5 F5
  obtain ⟨F4, hF4⟩ := slot_load hm1 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm2 := slot_store hm1 (i := 4) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hF4 F4
  obtain ⟨F3, hF3⟩ := slot_load hm2 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm3 := slot_store hm2 (i := 3) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear hF3 F3
  obtain ⟨F2, hF2⟩ := slot_load hm3 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm4 := slot_store hm3 (i := 2) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear hF2 F2
  obtain ⟨F1, hF1⟩ := slot_load hm4 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hm5 := slot_store hm4 (i := 1) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  clear hF1 F1
  sym =>
  kstep 2
  tactic =>
  obtain ⟨Fb, hFb⟩ := sgv_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp8, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fb, hFb⟩ := sgd_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp24, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fb, hFb⟩ := sge_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFb ?_
    kaddr; rw [dsp32, hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFb Fb
  obtain ⟨Fa, hFa⟩ := w4_load hm5
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hFa ?_
    kaddr; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hFa Fa
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
  have hsav : SavedT t (upd (upd (upd (upd (upd vs 5 t.regs.rbx.toBitVec.toInt) 4
      t.regs.rbp.toBitVec.toInt) 3 t.regs.r12.toBitVec.toInt) 2 t.regs.r13.toBitVec.toInt) 1
      t.regs.r14.toBitVec.toInt) := by
    simp [SavedT, upd]
  refine ckpt' fun s' hs => ?_
  have hrsp : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40 := by
    subst hs; simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  have hrbp : s'.regs.rbp.toBitVec = BitVec.ofNat 64 n := by
    subst hs; show BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rcx.toNat) = _
    rw [u64_ofNat', hrcx]; apply BitVec.eq_of_toNat_eq; simp; omega
  have := hK _ s' hsav ⟨by subst hs; exact hdf, hrsp, hrbp, by subst hs; exact hrdx, by subst hs; rfl,
    by subst hs; rfl, by subst hs; rfl, by subst hs; rfl, by subst hs; rfl⟩
    (by subst hs; rfl) (by subst hs; rfl) (by subst hs; exact hm5)
  exact this
end Track4.Sp.Fn.Distvals.T3
