import Track4.Sp.Fn.T3Triv.Segs

/-!
# TPMC: the pick prefixes in the whole sparse program (statements only)

`SegPick963W`, `SegPick887W`: `SegPick963`, `SegPick887` with the run in `sparseProg` instead of
`tpProg` under an arbitrary layout: from `t3s_tp963` (`0x40de80`) / `t3s_tp887` (`0x40de83`) to
`t3s_tp950` (`0x40deda`, `tpProg`'s 22) with the same post. Proved in `Whole0.lean`
(`seg_pick963W`, `seg_pick887W`) from half A's `seg_pick963` / `seg_pick887` at `tpLayout`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

/-- `SegPick963` in the whole sparse program: from `0x40de80` to `0x40deda`. -/
def SegPick963W : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData),
    Fixed t P → PkScan t P st V s → st.ptn[st.queue[0]!]! ≤ P.level →
    s.regs.rbx.toBitVec = P.p2 → s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[0]! →
    s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[0]! →
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[0]!) →
    Eventually (step1 sparseProg.toExecutable) (fun m => m.pc = 0x40deda ∧
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data)
      ⟨s, 0x40de80⟩

/-- `SegPick887` in the whole sparse program: from `0x40de83` to `0x40deda`. -/
def SegPick887W : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData),
    Fixed t P → PkScan t P st V s → ∀ i < min st.queue.size 10,
    st.ptn[st.queue[i]!]! ≤ P.level → (∀ j < i, ¬ st.ptn[st.queue[j]!]! ≤ P.level) →
    s.regs.rcx.toBitVec = cellAddr 4 P.p2 i → s.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[i]! →
    s.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[i]! →
    s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[i]!) →
    Eventually (step1 sparseProg.toExecutable) (fun m => m.pc = 0x40deda ∧
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level ∧
      ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
        st.queue[RefineSt.position P.level st]! V' m.data)
      ⟨s, 0x40de83⟩

end Track4.Sp.Fn.T3Triv
