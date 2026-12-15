import Track4.Sp.Fn.T3Cheapautom2.Loop

/-!
# `t3s_cheapautom2`: the whole body (any layout)

`t3s_body`: from the entry with `cheapautom_sg`'s precondition, either the routine returns
`cheapautom ptn level n` (`CheapDone`), or (`n = 0`; `digraph = 0` by the precondition) it
reaches the fallback `jmp` target `addrOf 67 + -23322` in the entry state up to the flags (`Old`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom (Hk)
open Track4 (CellsAt cellAddr)
open Track4.Sp Track4.Sp.Fn Track4.Sp.Fn.Cheap

/-- The fallback: at `tgt` (gcc's `cheapautom_sg`) in the entry state up to the flags. -/
def Old (t : MachineData) (tgt : Int64) (st : MachineState) : Prop :=
  st.pc = tgt ∧ st.data = { t with status := st.data.status }

variable [WellFormedLayout ca2Prog]

/-- **The body of `t3s_cheapautom2`**, for any placement of the code. -/
theorem t3s_body (ptn : Array Nat) (level n : Nat)
    (p : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t)
    (hrdi : t.regs.rdi.toBitVec = p)
    (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hsz : ptn.size = n) (hsm : ∀ x < n, ptn[x]! < 2^31) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 2^30) (hlev : level < 2^31) :
    Eventually (step1 ca2Prog.toExecutable)
      (fun st => CheapDone t (CellsAt 4 p (arrInt ptn) n ⋆ R) ra
        (Hex.GraphIso.Nauty.cheapautom ptn level n) st ∨
        Old t (ca2Prog.toExecutable.addrOf 67 + -23322) st)
      ⟨t, ca2Prog.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [← cheapRes_eq]
  sym => kstep 1; tactic =>
  rename_i v1 _
  have hv1 : v1 = 0#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx,
      BitVec.and_self]
  clear_value v1; subst hv1
  sym => kstep 1; tactic =>
  simp only [show (!(0#32 == BitVec.zero 32)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  sym => kstep 1; tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrcx,
      BitVec.and_self]
  clear_value vc; subst hvc
  have hmsb : (BitVec.ofNat 32 n).msb = false := msb_ofNat32 (by omega)
  simp only [hmsb]
  sym => kstep 1; tactic =>
  by_cases hn0 : n = 0
  · subst hn0
    simp only [show (false || BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    exact .done _ (Or.inr ⟨rfl, rfl⟩)
  · have hz : (false || BitVec.ofNat 32 n == BitVec.zero 32) = false := by
      simp only [Bool.false_or, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 4; tactic =>
    rw [show Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 n 0 =
      Hex.GraphIso.Nauty.cheapautom.go ptn level n 0 (0 + (n - 0)) (0 - 0) by simp]
    refine eventually_weaken _ _ _ _ (fun st h => Or.inl h)
      (setup_spec (t := t) level n hlev _ ?_ ?_ ?_ _ ⟨fun s' hf' hax hcx hsi hdi h8 h9 h10 hz => ?_⟩)
    · simp [Frame, SavedRegs, hdf]
    · exact hrsi
    · simp only [ofNat32_toNat, hrcx]
      exact signExtend_ofNat32' (by omega)
    · refine (loop2 hmem hsz hsm hlast hn hlev n 0 0 0 s' (by omega) (by omega) (Nat.le_refl _)
        (Nat.le_refl _) hf' ⟨?_, ?_, ?_, ?_, ?_, ?_, h10, hz⟩ n (by omega)).2
      · rw [hdi]; exact hrdi
      · rw [hsi]; exact hrsi
      · rw [hcx]
        simp only [ofNat32_toNat, hrcx]
        exact signExtend_ofNat32' (by omega)
      · rw [hax]; simp (config := { zetaDelta := true })
      · rw [h8]; simp (config := { zetaDelta := true })
      · rw [h9]; simp (config := { zetaDelta := true })

end Track3.SpCheapautom2
