import PuState

/-!
# The model-level statement for `nv_put_core`

`CtxSpec`: start from the entry state `E.s0` at instruction 0, with the arguments in `rdi`
(`a`), `rsi` (`n`), `rdx` (`j`), `rcx` (`pos`) and `r8` (`buf`), the inputs described by
`Ctx.Ok`, and the regions in memory (`buf` holding the model's entry bytes). Then the routine
returns to the pushed address. `rax` holds the model's result, and the callee-saved
registers, `rsp + 8` and DF are as at entry. Memory holds the model's `buf` (`Final`).
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PutCore

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (st : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 (result st) ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img (bufOf st.buf) u.data.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout pu] : Prop :=
  ∀ (E : Ctx) (st : St) (ra : _root_.Int64),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.A → E.s0.regs.rsi.toBitVec = BitVec.ofNat 64 E.P.n →
    E.s0.regs.rdx.toBitVec = BitVec.ofNat 64 E.P.j → E.s0.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.pos →
    E.s0.regs.r8.toBitVec = E.B →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img (bufOf E.P.buf) E.s0.dmem →
    run E.P = some st →
    Eventually (step1 pu.toExecutable) (Final E ra st) ⟨E.s0, pu.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.PuAsm
