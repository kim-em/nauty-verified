import CellsNative
import NautyVerified.Proofs.CheapautomLeaf.Model

/-!
# The native contract of `cheapautom`

`CaNative exe` is what the Kraken proof establishes for the linked bytes of `cheapautom` (and of
its sparse copy `cheapautom_sg`), `exe`. From a native entry state with the four arguments in
registers (`rdi` the array `ptn`, the low halves of `rsi`, `rdx`, `rcx` the `int`s `level`,
`digraph`, `n`) and the region `ptn` (`4n` bytes when `n > 0`, none otherwise) laid out as a
`CellsMem` view, every execution returns to the pushed address. It returns the model's result in
`RAX`, preserves `RSP`, the callee-saved registers and DF, and leaves memory unchanged.
-/

namespace NautyVerified.Hybrid.CaAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `n`: `ptn` when `n > 0`. -/
def lengths (n : Nat) : List Nat := if n = 0 then [] else [4 * n]

/-- The native contract of the routine `exe`. -/
def CaNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (R : List Region) (level dg n : BitVec 32) (res : Int)
    (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the arguments
    (∀ r ∈ R, s.data.regs.get64 .rdi = r.1) →
    (s.data.regs.get64 .rsi).setWidth 32 = level → (s.data.regs.get64 .rdx).setWidth 32 = dg →
    (s.data.regs.get64 .rcx).setWidth 32 = n →
    -- the regions
    R.map (·.2.1) = lengths n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    CheapautomLeaf.onBytes level.toInt dg.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧ u.data.dmem = s.data.dmem) s

end NautyVerified.Hybrid.CaAsm
