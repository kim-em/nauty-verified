import PsState

/-!
# The model-level statement for `permset_core`

`CtxSpec`: from the entry state `E.s0` at instruction 0, with the arguments in `rdi` (`set1`), `rsi`
(`set2`), `edx` (`m`) and `r8` (`perm`), the inputs described by `Ctx.Ok` and the regions in
memory (`set2` with any bytes `g`), the routine returns to the pushed address with `0` in `rax`,
the callee-saved registers, `rsp + 8` and DF, and memory holding the model's `set2` (`Final`).
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PermsetCore

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (s : Nat → BitVec 64) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = 0#64 ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img (wb s) u.data.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout ps] : Prop :=
  ∀ (E : Ctx) (s : Nat → BitVec 64) (ra : _root_.Int64) (g : Nat → UInt8),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.A → E.s0.regs.rsi.toBitVec = E.B →
    E.s0.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.m →
    E.s0.regs.r8.toBitVec = E.Q →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img g E.s0.dmem →
    run E.P = some s →
    Eventually (step1 ps.toExecutable) (Final E ra s) ⟨E.s0, ps.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.PsAsm
