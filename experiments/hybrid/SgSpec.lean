import SgStep
import SgNative

/-!
# From the model-level statement to `SgNative`

`CtxSpec` is what the block and loop proofs establish: from the entry state `E.s0` at
instruction 0, with the model state `st` laid out by `Ctx.Img`, its contents in the
ranges of their C types (`Ranged`), and the struct and read-only inputs described by
`Ctx.Ok`, the routine returns to the pushed address with `longcode` in `rax`, the
callee-saved registers, `rsp + 8` and DF, and memory holding the state that `run`
computes.

`SgSpecProof.sg_native_of_ctx` turns it into the byte-level contract `SgNative`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

/-- `x` is an `int`. -/
abbrev I32 (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x < 2 ^ 31

/-- `x` is a `short`. -/
abbrev I16 (x : Int) : Prop := -2 ^ 15 ≤ x ∧ x < 2 ^ 15

/-- The contents decoded from bytes lie in the ranges of their C types. -/
structure Ranged (P : Par) (s : St) : Prop where
  lab : ∀ i < P.n, I32 (s.lab i)
  ptn : ∀ i < P.n, I32 (s.ptn i)
  cst : ∀ i < P.n, I32 (s.cst i)
  act : ∀ i < P.n, I32 (s.act i)
  hits : ∀ i < P.n, I32 (s.hits i)
  hcl : ∀ i < P.n, I32 (s.hcl i)
  vm1 : ∀ i < P.vm1sz, I16 (s.vm1 i)
  vm2 : ∀ i < P.vm2sz, I16 (s.vm2 i)
  numcells : I32 s.numcells
  mv1 : I32 s.mv1
  mv2 : I32 s.mv2
  stk : ∀ i < 80, I32 (s.stk i)

/-- The decoded contents are in the ranges of their C types at every index (decoding gives
    this beyond the regions too); the model lemmas of `SgModel` need it. -/
structure Wide (s : St) : Prop where
  lab : ∀ i, I32 (s.lab i)
  ptn : ∀ i, I32 (s.ptn i)
  cst : ∀ i, I32 (s.cst i)
  act : ∀ i, I32 (s.act i)
  hits : ∀ i, I32 (s.hits i)
  hcl : ∀ i, I32 (s.hcl i)
  vm1 : ∀ i, I16 (s.vm1 i)
  vm2 : ∀ i, I16 (s.vm2 i)
  stk : ∀ i, I32 (s.stk i)

/-- The routine's postcondition. -/
def Final (E : Ctx) (ra : _root_.Int64) (st' : St) (u : MachineState) : Prop :=
  u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ E.Img st' u.data.dmem

/-- The model-level contract of the routine. -/
def CtxSpec [Kraken.WellFormedLayout sg] : Prop :=
  ∀ (E : Ctx) (st st' : St) (ra : _root_.Int64),
    E.Ok →
    E.s0.regs.rdi.toBitVec = E.A →
    Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    E.Img st E.s0.dmem →
    Ranged E.P st →
    Wide st →
    Mem.loadInt E.s0.dmem (E.A + 120) 8 = some (st.longcode : Int) →
    Mem.loadInt E.s0.dmem (E.A + 140) 4 = some (st.nactive : Int) →
    run E.P st = some st' →
    Eventually (step1 sg.toExecutable) (Final E ra st') ⟨E.s0, sg.toExecutable.addrOf 0⟩

end NautyVerified.Hybrid.SgAsm
