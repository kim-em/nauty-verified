import Track4.Sp.Fn.T3Cheapautom2.Fin

/-!
# `t3s_cheapautom2`: the cell loop `.Lc2_in` (40..51) (any layout)

`in_spec`: inside a nontrivial cell `[i, e]` (`ptn[x] > level` for `i ≤ x < e`, `ptn[e] ≤
level`), at `.Lc2_in` with (`rcx`, `r10`, `xmm0`) kept and `rax = c` (`i ≤ c < e`), `r8d = K + (c − i) + 1`, `r9d = J + (c − i)`:
either the cell's end is reached (continuation `hk` at `.Lc2_end`, 52, with `rax = e`) or the
routine returns false, which `hb` says is the model's result.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap

variable [WellFormedLayout ca2Prog]
variable {t : MachineData} {ra : Int64}

theorem in_spec {ptn : Array Nat} {level n : Nat} {p : BitVec 64} {R0 : Mem 64 → Prop}
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ (CellsAt 4 p (arrInt ptn) n ⋆ R0)))
    (hsm : ∀ x < n, ptn[x]! < 2^31) (hn : n < 2^30) (hlev : level < 2^31)
    (i e K J : Nat) (rc : UInt64 × UInt64 × ZmmValue) (b : Bool) (hie : i < e) (hen : e < n) (hpe : ptn[e]! ≤ level)
    (hmid : ∀ x, i < x → x < e → level < ptn[x]!) (hKn : K + n < 2^31) (hJK : J ≤ K)
    (hb : 5 ≤ K + (e - i) → 2 ≤ J + (e - i - 1) → b = false)
    (hk : Hk (∀ s', Frame t s' → s'.regs.rdi.toBitVec = p →
      s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level → (s'.regs.rcx, s'.regs.r10, s'.zmms.zmm0) = rc →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 e →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (K + (e - i)) →
      s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (J + (e - i - 1)) →
      Eventually (step1 ca2Prog.toExecutable) (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra b)
        ⟨s', ca2Prog.toExecutable.addrOf 52⟩)) :
    ∀ (d c : Nat) (s : MachineData), e - c = d → i ≤ c → c < e → Frame t s →
      s.regs.rdi.toBitVec = p → s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      (s.regs.rcx, s.regs.r10, s.zmms.zmm0) = rc → s.regs.rax.toBitVec = BitVec.ofNat 64 c →
      s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (K + (c - i) + 1) →
      s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (J + (c - i)) →
      Eventually (step1 ca2Prog.toExecutable) (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra b)
        ⟨s, ca2Prog.toExecutable.addrOf 40⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro c s hd hic hce hf hrdi hrsi hrcx hrax hr8 hr9
  have hcn : c + 1 < n := by omega
  obtain ⟨F, hF⟩ := Track4.Sp.CellsAt.load₃ hmem hcn
  have hpc := hsm (c + 1) hcn
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 64 (c + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax,
      one_add_ofNat64]
    rw [Nat.shiftRight_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear_value v; subst hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp (config := { zetaDelta := true }) [address_size]
    rw [hrdi, Nat.mod_eq_of_lt (show c + 1 < 18446744073709551616 by omega), addr_4 _ (c + 1) (by omega),
      hf.2.2.2]
    exact hF
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hc : (st.sf == st.of) = decide (ptn[c + 1]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat, hrsi, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hc]
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  by_cases hle : ptn[c + 1]! ≤ level
  · have hce : c + 1 = e := by
      rcases Nat.lt_or_ge (c + 1) e with h | h
      · exact absurd (hmid (c + 1) (by omega) h) (by omega)
      · omega
    subst hce
    simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hk.out _ ?_ hrdi hrsi hrcx rfl ?_ ?_
    · simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simpa [show K + (c + 1 - i) = K + (c - i) + 1 by omega] using hr8
    · simpa [show J + (c + 1 - i - 1) = J + (c - i) by omega] using hr9
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hce : c + 1 < e := by
      rcases Nat.lt_or_ge (c + 1) e with h | h
      · exact h
      · have : c + 1 = e := by omega
        subst this; omega
    sym => kstep 2; tactic =>
    rename_i v8 _ v9 _
    have hv8 : v8 = BitVec.ofNat 32 (K + (c + 1 - i) + 1) := by
      simp (config := { zetaDelta := true }) only
      rw [r32_add1 _ _ hr8]; congr 1; omega
    have hv9 : v9 = BitVec.ofNat 32 (J + (c + 1 - i)) := by
      simp (config := { zetaDelta := true }) only
      rw [r32_add1 _ _ hr9]; congr 1; omega
    clear_value v8 v9; subst hv8 hv9
    sym => kstep 1; tactic =>
    rename_i v st
    have hst : st.cf = decide (J + (c + 1 - i) < 2) := by
      simp (config := { zetaDelta := true }) only [r32, setWidth_setWidth32]
      exact b32 _ 2 (by omega) (by omega)
    clear_value v st
    sym => kstep 1; tactic =>
    simp only [hst]
    have hnext : ∀ s' : MachineData, Frame t s' → s'.regs.rdi.toBitVec = p →
        s'.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level → (s'.regs.rcx, s'.regs.r10, s'.zmms.zmm0) = rc →
        s'.regs.rax.toBitVec = BitVec.ofNat 64 (c + 1) →
        s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (K + (c + 1 - i) + 1) →
        s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (J + (c + 1 - i)) →
        Eventually (step1 ca2Prog.toExecutable) (CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R0) ra b)
          ⟨s', ca2Prog.toExecutable.addrOf 40⟩ := fun s' h1 h2 h3 h4 h5 h6 h7 =>
      ih (e - (c + 1)) (by omega) (c + 1) s' rfl (by omega) hce h1 h2 h3 h4 h5 h6 h7
    by_cases hj2 : J + (c + 1 - i) < 2
    · simp only [hj2, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hnext _ ?_ hrdi hrsi hrcx rfl (by simp) (by simp)
      simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
    · simp only [hj2, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      rename_i v' st'
      have hst' : st'.cf = decide (K + (c + 1 - i) + 1 < 5) := by
        simp (config := { zetaDelta := true }) only [r32, setWidth_setWidth32]
        exact b32 _ 5 (by omega) (by omega)
      clear_value v' st'
      sym => kstep 1; tactic =>
      simp only [hst']
      by_cases hk5 : K + (c + 1 - i) + 1 < 5
      · simp only [hk5, decide_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        refine hnext _ ?_ hrdi hrsi hrcx rfl (by simp) (by simp)
        simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]
      · simp only [hk5, decide_false, Bool.false_eq_true, ↓reduceIte]
        sym => kstep 0; tactic =>
        rw [hb (by omega) (by omega)]
        refine ret0_spec hmem _ ?_
        simp [Frame, SavedRegs, hrsp, hdf, hdmem, hsaved]

end Track3.SpCheapautom2
