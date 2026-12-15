import BcState
import BcStep

/-!
# The model-level statement for `bestcell_core`

`CtxSpec` is what the block and loop proofs establish: from the entry state `E.s0` at
instruction 0, with the model state `st` laid out by `Ctx.Img` and the struct and read-only
inputs described by `Ctx.Ok`, the routine returns to the pushed address with the model's
result in `rax`, the callee-saved registers, `rsp + 8` and DF, and memory holding the state
that `BestcellCore.run` computes from `st` with `workperm[0..n)` and `bucket[0..n)` zeroed
(`zeroWB`, the prelude).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (r : Int) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 r ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout bc] : Prop :=
  ∀ (E : Ctx) (st st' : St) (r : Int) (ra : _root_.Int64),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.A →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img st E.s0.dmem →
    run E.P (zeroWB E.P.n st) = some (r, st') →
    Eventually (step1 bc.toExecutable) (Final E ra r st') ⟨E.s0, bc.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.BcAsm
