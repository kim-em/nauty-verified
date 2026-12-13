import CellsNative
import NautyVerified.Proofs.RefineTrivial.Model

/-!
# The native contract of `refine_trivial`

`TrivNative exe` is what the Kraken proof establishes for the linked bytes of
`refine_trivial` (`exe`). From a native entry state, with `RDI` pointing to the
struct and the eight regions (in the order of `RefineTrivial.encode`) laid out as
`CellsMem` views, pairwise apart, apart from the struct's read-only fields and
from the return-address slot, every execution returns to the pushed address.
It returns `longcode` in `RAX`, preserves `RSP`, the callee-saved registers
and DF, and writes the new contents of the regions given by
`RefineTrivial.onBytes`, and nothing else.

The struct is `struct nv_triv` (`RefineTrivial.fields`): six region pointers at
`0, 8, ..., 40`, the `bucket` pointer at `48`, the `int`s `level 56, m 60, n 64,
split1 68`, the region `hint` at `72` and `longcode` at `80`; the last region, `posp`,
is at `bucket + 4 (n + 2)`. The regions must avoid the loaded fields (`0..71`,
`80..87`).
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm

/-- The region lengths for `m` and `n`, in the order of `RefineTrivial.encode`. -/
def lengths (m n : Nat) : List Nat := [8 * m * n, 4 * n, 4 * n, 4, 4 * n, 8 * m, 4, 4 * n]

/-- The native contract of the routine `exe`. -/
def TrivNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (level m n split1 : BitVec 32) (lc bk : BitVec 64) (lc' : Nat) (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: six region pointers, `bucket`, four `int`s, the `hint` region and `longcode`
    R.length = 8 →
    (∀ k < 6, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    R[6]!.1 = sa + 72 →
    Mem.loadInt s.data.dmem (sa + 48) 8 = some (bk.toNat : Int) →
    R[7]!.1 = bk + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2)) →
    Mem.loadInt s.data.dmem (sa + 56) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 60) 4 = some (m.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 64) 4 = some (n.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 68) 4 = some (split1.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 80) 8 = some (lc.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 72 a ∧ ¬ Inside (sa + 80) 8 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 63) →
    RefineTrivial.onBytes level.toInt m.toInt n.toInt split1.toInt lc.toInt (R.map regionBytes) =
      some (lc', outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 lc' ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.TrivAsm
