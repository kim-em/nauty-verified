import CellsNative
import NautyVerified.Proofs.PermsetCore.Model

/-!
# The native contract of `permset_core`

`PsNative exe` is what the Kraken proof establishes for the linked bytes of `permset_core`
(`exe`). From a native entry state with the arguments in registers (`rdi` `set1`, `rsi` `set2`,
the low halves of `rdx`, `rcx` the `int`s `m`, `n`, `r8` `perm`) and the three regions (in the
order of `PermsetCore.encode`: `set1`, `set2`, `perm`) laid out as `CellsMem` views, pairwise
apart and apart from the return-address slot, every execution returns to the pushed address.
It returns the model's result (`0`) in `RAX`, preserves `RSP`, the callee-saved registers and
DF, and writes the new contents of the regions given by `PermsetCore.onBytes`, and nothing else.
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `m` and `n`, in the order of `PermsetCore.encode`. -/
def lengths (m n : Nat) : List Nat := [8 * m, 8 * m, 4 * n]

/-- The native contract of the routine `exe`. -/
def PsNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (R : List Region) (m n : BitVec 32) (res : Int)
    (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    R.length = 3 →
    -- the arguments
    s.data.regs.get64 .rdi = R[0]!.1 → s.data.regs.get64 .rsi = R[1]!.1 →
    (s.data.regs.get64 .rdx).setWidth 32 = m → (s.data.regs.get64 .rcx).setWidth 32 = n →
    s.data.regs.get64 .r8 = R[2]!.1 →
    -- the regions
    R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    PermsetCore.onBytes m.toInt n.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.PsAsm
