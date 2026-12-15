import IgState

/-!
# The model-level statement for `isautom_sg_core`

`CtxSpec`: start from the entry state `E.s0` at instruction 0, with the struct address in
`rdi`, the inputs described by `Ctx.Ok` and memory holding the model's entry state `st` (marks
below `2^16`, the counter an `int`). If the model's `run` gives `(b, st')`, the routine returns
to the pushed address with `b` (as `0`/`1`) in `rax`, the callee-saved registers, `rsp + 8`
and DF as at entry, and memory holding `st'` (`Final`).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.IsautomSgCore

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (r : Int) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 r ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout ig] : Prop :=
  ∀ (E : Ctx) (st st' : St) (b : Bool) (ra : _root_.Int64),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.A →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img st E.s0.dmem →
    (∀ x, st.mark x < 65536) → -2 ^ 31 ≤ st.val ∧ st.val < 2 ^ 31 →
    run E.P st = some (b, st') →
    Eventually (step1 ig.toExecutable) (Final E ra (if b then 1 else 0) st') ⟨E.s0, ig.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.IgAsm
