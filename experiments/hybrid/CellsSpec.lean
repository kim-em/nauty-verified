import CellsStep
import CellsNative

/-!
# From the model-level statement to `CellsNative`

`CtxSpec` is what the block and loop proofs establish: from the entry state
`E.s0` at instruction 0, with the model state `st` laid out by `Ctx.Img` and the
struct and read-only inputs described by `Ctx.Ok`, the routine returns to the
pushed address with `longcode` in `rax`, the callee-saved registers, `rsp + 8`
and DF, and memory holding the state that `run` computes.

`native_of_ctx` turns it into the agreed byte-level contract `CellsNative`.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout cells] : Prop :=
  ∀ (E : Ctx) (lc : Nat) (st st' : St) (ra : _root_.Int64),
    E.Ok lc →
    E.s0.regs.rdi.toBitVec = E.A →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img st E.s0.dmem →
    (∀ j < E.P.n, -2 ^ 31 ≤ st.ptn j ∧ st.ptn j < 2 ^ 31) →
    st.longcode = lc →
    run E.P st = some st' →
    Eventually (step1 cells.toExecutable) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode ∧
      u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
      (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
        u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
        u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
      u.data.df = E.s0.df ∧
      E.Img st' u.data.dmem) ⟨E.s0, cells.toExecutable.addrOf 0⟩

/-- The bridge to the byte-level contract (pure memory and byte reasoning). -/
theorem native_of_ctx [Kraken.WellFormedLayout cells] (h : CtxSpec) :
    CellsNative cellsProgram.toExecutable := by
  sorry

end NautyVerified.Hybrid.CellsAsm
