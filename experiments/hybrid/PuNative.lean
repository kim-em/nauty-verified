import CellsNative
import NautyVerified.Proofs.PutCore.Model

/-!
# The native contract of `nv_put_core`

`PuNative exe` is what the Kraken proof establishes for the linked bytes of `nv_put_core`
(`exe`). Start from a native entry state with the arguments in registers (`rdi` `a`, the
`long`s `n`, `j`, `pos` in `rsi`, `rdx`, `rcx`, `r8` `buf`) and the two regions (in the
order of `PutCore.encode`: `a`, `buf`) laid out as `CellsMem` views, pairwise apart and apart
from the return-address slot. Then every execution returns to the pushed address. It
returns the model's result `(k << 32) | len` in `RAX`, and it preserves `RSP`, the
callee-saved registers and DF. It writes the new contents of the regions given by
`PutCore.onBytes`, and nothing else.
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `n`, in the order of `PutCore.encode`. -/
def lengths (n : Nat) : List Nat := [4 * n, PutCore.cap]

/-- The native contract of the routine `exe`. -/
def PuNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (R : List Region) (n j pos : BitVec 64) (res : Int)
    (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    R.length = 2 →
    -- the arguments
    s.data.regs.get64 .rdi = R[0]!.1 → s.data.regs.get64 .rsi = n → s.data.regs.get64 .rdx = j →
    s.data.regs.get64 .rcx = pos → s.data.regs.get64 .r8 = R[1]!.1 →
    -- the regions
    R.map (·.2.1) = lengths n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    PutCore.onBytes n.toInt j.toInt pos.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.PuAsm
