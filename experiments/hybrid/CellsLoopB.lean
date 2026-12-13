import CellsLoopA

/-!
# The search for `cell2`
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

variable [Kraken.WellFormedLayout cells]

theorem loop_end (PT : BitVec 64) (lv : BitVec 32) (ptn : Nat → Int) (n : Nat) (r0 : Reg64s)
    (z : RegZmms) (m : DataMem) (df : Bool) (Q : MachineState → Prop) (res : Nat) (hn : n < 2 ^ 31)
    (hrsi : r0.rsi.toBitVec = PT) (hrdx : r0.rdx.toBitVec = lv.setWidth 64)
    (hld : ∀ q < n, Mem.loadInt m (PT + BitVec.ofNat 64 (4 * q)) 4 =
      some ((BitVec.ofInt 32 (ptn q)).toNat : Int))
    (hrange : ∀ q < n, -2 ^ 31 ≤ ptn q ∧ ptn q < 2 ^ 31) (hlast : ptn (n - 1) ≤ lv.toInt)
    (cont : ∀ d : MachineData, d.regs = { r0 with r9 := .ofBitVec (BitVec.ofNat 64 res) } →
      d.zmms = z → d.dmem = m → d.df = df → At 48 d Q) :
    ∀ (k j : Nat) (d : MachineData), j + 1 + k = n → j + 1 < n → cellEnd ptn lv.toInt k (j + 1) = res →
      d.regs = { r0 with r9 := .ofBitVec (BitVec.ofNat 64 j) } → d.zmms = z → d.dmem = m → d.df = df →
      At 44 d Q := by
  intro k
  induction k with
  | zero => intro j d hk hj; omega
  | succ k ih =>
    intro j d hk hj hres hd hz hm hdf
    obtain ⟨hr1, hr2⟩ := hrange (j + 1) hj
    have hp := toInt_ofInt32 (ptn (j + 1)) hr1 hr2
    refine At.seq (blk_end d PT j lv (BitVec.ofInt 32 (ptn (j + 1))) (by omega) (by rw [hd]; exact hrsi)
      (by rw [hd]) (by rw [hd]; exact hrdx) (by rw [hm]; exact hld (j + 1) hj)) ?_
    intro d' hr' hz' hm' hdf'
    rw [hp]
    simp only [cellEnd] at hres
    by_cases hc : lv.toInt < ptn (j + 1)
    · rw [if_pos hc]
      rw [if_pos hc] at hres
      have hj2 : j + 2 < n := by
        have : j + 1 ≠ n - 1 := fun e => by rw [← e] at hlast; omega
        omega
      exact ih (j + 1) d' (by omega) (by omega) hres (by rw [hr', hd]) (by rw [hz', hz]) (by rw [hm', hm])
        (by rw [hdf', hdf])
    · rw [if_neg hc]
      rw [if_neg (by omega)] at hres
      subst hres
      exact cont d' (by rw [hr', hd]) (by rw [hz', hz]) (by rw [hm', hm]) (by rw [hdf', hdf])

end NautyVerified.Hybrid.CellsAsm
