import SgBlocksF

/-!
# Blocks of `refine_sg_pure`: the end of the bitmap sort's word loop (instructions 1025-1030)
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

variable [Kraken.WellFormedLayout sg]

/-- Instructions 1026-1029 (`.Lbwn`): `c += 64`, `++k`, `k <= d`? -/
theorem blk_bwn (s : MachineData) (c k dd : Nat) (hc : c + 64 < 2 ^ 63) (hk : k + 1 < 2 ^ 31) (hd : dd < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 c) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 k)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 dd) :
    At 1025 s (Post (if k + 1 ≤ dd then 1012 else 1030) { s.regs with
        rax := .ofBitVec (BitVec.ofNat 64 (c + 64)), rdx := .ofBitVec (BitVec.ofNat 64 (k + 1)) }
      s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 3
    tactic =>
      refine hide_flags fun S hS => ?_
      sym =>
        kstep 1
        tactic =>
          subst hS
          knorm [hrax, hrdx, hrcx, rdx_ntz k (by omega), setWidth_ofNat dd (by omega),
            setWidth_ofNat k (by omega), succ32, setWidth_ofNat (k + 1) (by omega)]
          rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 (k + 1) hk, toInt_ofNat32 dd hd, dle_nat,
            show (64#64 + BitVec.ofNat 64 c) = BitVec.ofNat 64 (c + 64) by rw [BitVec.add_comm, BitVec.ofNat_add]]
          by_cases h : k + 1 ≤ dd
          · simp only [h, decide_true, ↓reduceIte, Kraken.Effects.All]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h, decide_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
            exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Instruction 1030: `jmp .Lsorted`. -/
theorem blk_bend (s : MachineData) : At 1030 s (Post 289 s.regs s.zmms s.dmem s.df) := by
  unfold At
  sym =>
    kstep 1
    tactic => kfin

end NautyVerified.Hybrid.SgAsm
