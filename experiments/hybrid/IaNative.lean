import CellsNative
import NautyVerified.Proofs.IsautomCore.Model

/-!
# The native contract of `isautom_core`

`IaNative exe` is what the Kraken proof establishes for the linked bytes of `isautom_core`
(`exe`). From a native entry state with the five arguments in registers (`rdi` the graph, `rsi`
`perm`, the low halves of `rdx`, `rcx`, `r8` the `int`s `digraph`, `m`, `n`) and the two regions
(in the order of `IsautomCore.encode`: the graph, `perm`) laid out as `CellsMem` views, pairwise
apart, every execution returns to the pushed address. It returns the model's result in `RAX`,
preserves `RSP`, the callee-saved registers and DF, and leaves memory unchanged.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `m` and `n`, in the order of `IsautomCore.encode`. -/
def lengths (m n : Nat) : List Nat := [8 * m * n, 4 * n]

/-- The native contract of the routine `exe`. -/
def IaNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (R : List Region) (dg m n : BitVec 32) (res : Int)
    (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    R.length = 2 →
    -- the arguments
    s.data.regs.get64 .rdi = R[0]!.1 → s.data.regs.get64 .rsi = R[1]!.1 →
    (s.data.regs.get64 .rdx).setWidth 32 = dg → (s.data.regs.get64 .rcx).setWidth 32 = m →
    (s.data.regs.get64 .r8).setWidth 32 = n →
    -- the regions
    R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    IsautomCore.onBytes dg.toInt m.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧ u.data.dmem = s.data.dmem) s

end NautyVerified.Hybrid.IaAsm
