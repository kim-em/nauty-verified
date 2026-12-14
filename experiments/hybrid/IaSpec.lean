import IaState

/-!
# The model-level statement for `isautom_core`

`CtxSpec`: from the entry state `E.s0` at instruction 0, with the arguments in `rdi` (`g`), `rsi`
(`perm`), `edx` (`digraph`), `ecx` (`m`) and `r8d` (`n`) and the inputs described by `Ctx.Ok`, the
routine returns to the pushed address with the model's result in `rax`, the callee-saved registers,
`rsp + 8` and DF, and the entry memory.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (r : Int) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 r ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ u.data.dmem = E.s0.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout ia] : Prop :=
  ∀ (E : Ctx) (r : Int) (ra : _root_.Int64),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.g → E.s0.regs.rsi.toBitVec = E.perm →
    E.s0.regs.rdx.toBitVec.setWidth 32 = E.dg →
    E.s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.m →
    E.s0.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.n →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    run E.P = some r →
    Eventually (step1 ia.toExecutable) (Final E ra r) ⟨E.s0, ia.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.IaAsm
