import CellsNative
import NautyVerified.Proofs.Sparse.IsautomSgCore.Model

/-!
# The native contract of `isautom_sg_core`

`IgNative exe` is what the Kraken proof establishes for the linked bytes of `isautom_sg_core`
(`exe`). From a native entry state, with `RDI` pointing to the struct `nv_iasg` and the six
regions (in the order of `IsautomSgCore.encode`: `v`, `d`, `e`, `p`, `mark` and the struct's
`val` at offset 56) laid out as `CellsMem` views, pairwise apart, apart from the struct's
fields `0..55` and from the return-address slot, every execution returns to the pushed
address. It returns the model's result in `RAX`, preserves `RSP`, the callee-saved registers
and DF, and writes the new contents of the regions given by `IsautomSgCore.onBytes`, and
nothing else.

The struct is `struct nv_iasg` (`IsautomSgCore.fields`): five region pointers at `0, 8, .., 32`,
the `size_t` `marksz` at `40`, the `int`s `digraph 48, n 52, val 56` and the `size_t` `elen`
at `64` (which the routine does not read).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse

/-- The region lengths for `marksz`, `n` and `elen`, in the order of `IsautomSgCore.encode`. -/
def lengths (marksz n elen : Nat) : List Nat :=
  [8 * n, 4 * n, 4 * elen, 4 * n, 2 * marksz, 4]

/-- The native contract of the routine `exe`. -/
def IgNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (marksz elen : BitVec 64) (digraph n : BitVec 32) (res : Int) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: five region pointers, a `size_t` and two `int`s; `val` is the last region
    R.length = 6 →
    (∀ k < 5, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    R[5]!.1 = sa + 56 →
    Mem.loadInt s.data.dmem (sa + 40) 8 = some (marksz.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 48) 4 = some (digraph.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 52) 4 = some (n.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths marksz.toInt.toNat n.toInt.toNat elen.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 56 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 64) →
    IsautomSgCore.onBytes marksz.toInt digraph.toInt n.toInt elen.toInt (R.map regionBytes) = some (res, outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 res ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.IgAsm
