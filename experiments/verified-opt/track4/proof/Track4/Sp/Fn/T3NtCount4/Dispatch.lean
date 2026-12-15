import Track4.Sp.Fn.T3NtCount4.Blk
import Track4.Sp.Lib.Nauty
import Track4.Sp.Fn.KStep
import Kraken.Tactics

/-!
# `t3s_ntc4`: the `di mod 16` dispatch tree (16-87)

UR's `disp_tree` (`T3Unroll/Real.lean`, there on the untrapped `ntP`), on `ntcProg`, with the
frame: only `rdx` and the flags change.
-/

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap

set_option maxRecDepth 100000

theorem u64_ofNat' (r : UInt64) : BitVec.ofNat 64 r.toNat = r.toBitVec := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [WellFormedLayout ntcProg]

set_option maxHeartbeats 1000000 in
/-- **The dispatch tree** (16-87): with `eax = 4 m` (`0 < m < 16`, the `je` at 15 not taken),
`rdx -= 4 (16 - m)` and on to copy `16 - m`. One concrete `kstep` run per `m`. -/
theorem disp_tree (m : Nat) (hm : 0 < m) (hm16 : m < 16) (s : MachineData)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 (4 * m)) :
    Eventually (step1 ntcProg.toExecutable) (fun st =>
      st.pc = ntcProg.toExecutable.addrOf (sI (16 - m)) ∧
      st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec - BitVec.ofNat 64 (4 * (16 - m)) ∧
      ∃ f, st.data = { s with regs := { s.regs with rdx := st.data.regs.rdx }, status := f })
      ⟨s, ntcProg.toExecutable.addrOf 16⟩ := by
  obtain ⟨⟨rax, rbx, rcx, rdx, rsi, rdi, rsp, rbp, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    zmms, status, df, dmem, rom⟩ := s
  obtain ⟨rax⟩ := rax
  simp only at hax; subst hax
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
    m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · -- m = 1: 3 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 2: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 3: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 4: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 5: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 6: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 7: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 8: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 9: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 10: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 11: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 12: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 13: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 14: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
  · -- m = 15: 4 tree nodes
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep
    tactic =>
    simp (config := { zetaDelta := true, decide := true }) only [↓reduceIte,
      Kraken.Effects.All]
    rename_i a b; clear b a
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, u64_ofNat'], _, rfl⟩
end
end Track4.Sp.Fn.T3NtCount4

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap

theorem and60 (D : Nat) :
    BitVec.ofNat 32 (4 * D) &&& 60#32 = BitVec.ofNat 32 (4 * (D % 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h1 : (4 * D % 2 ^ 32 &&& 60 % 2 ^ 32) < 2 ^ 6 := Nat.and_lt_two_pow _ (by decide)
  have h2 : (4 * D % 2 ^ 32 &&& 60 % 2 ^ 32) = (4 * D % 2 ^ 32 &&& 60 % 2 ^ 32) % 2 ^ 6 :=
    (Nat.mod_eq_of_lt h1).symm
  rw [h2, Nat.and_mod_two_pow, show 4 * D % 2 ^ 32 % 2 ^ 6 = 4 * (D % 16) by omega,
    show 60 % 2 ^ 32 % 2 ^ 6 = 60 from rfl, Nat.mod_eq_of_lt (show 4 * (D % 16) < 2 ^ 32 by omega)]
  have key : ∀ m < 16, 4 * m &&& 60 = 4 * m := by decide
  exact key _ (Nat.mod_lt _ (by omega))

section
variable [WellFormedLayout ntcProg]

set_option maxHeartbeats 4000000 in
/-- **The dispatch** (14-87): `andl $60, %eax` (`eax = 4 D`), then copy `0` (`je`, `16 | D`)
or the tree; `rdx -= 4 c0`, `c0 = (16 - D mod 16) mod 16`; only `rax`, `rdx` and the flags change. -/
theorem ntc_dispatch (D : Nat) (s : MachineData)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * D)) :
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = ntcProg.toExecutable.addrOf (sI ((16 - D % 16) % 16)) ∧
      m.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec - BitVec.ofNat 64 (4 * ((16 - D % 16) % 16)) ∧
      ∃ a f, m.data = { s with regs := { s.regs with rax := a, rdx := m.data.regs.rdx }, status := f })
      ⟨s, ntcProg.toExecutable.addrOf 14⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i va vaf
  have hva : va = BitVec.ofNat 32 (4 * (D % 16)) := by
    rw [← and60, ← hax]
    simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value va; subst hva
  have hm := Nat.mod_lt D (show 16 > 0 by omega)
  rcases Nat.eq_zero_or_pos (D % 16) with h0 | hpos
  · have hz : (BitVec.ofNat 32 (4 * (D % 16)) == BitVec.zero 32) = true := by rw [h0]; rfl
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    refine .done _ ⟨by rw [h0], by rw [h0]; simp, _, _, rfl⟩
  · have hz : (BitVec.ofNat 32 (4 * (D % 16)) == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [show BitVec.zero 32 = 0#32 from rfl, BitVec.toNat_ofNat] at this
      omega
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    refine eventually_trans _ _ _ _ (disp_tree (D % 16) hpos hm _ ?_) ?_
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rintro ⟨md, mpc⟩ ⟨hpc, hrdx, f, hmd⟩
      simp only at hpc hrdx hmd ⊢
      have e16 : (16 - D % 16) % 16 = 16 - D % 16 := Nat.mod_eq_of_lt (by omega)
      rw [e16]
      exact .done _ ⟨hpc, hrdx, _, f, by rw [hmd]⟩

end
end Track4.Sp.Fn.T3NtCount4
