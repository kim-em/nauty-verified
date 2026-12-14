import CellsNative
import NautyVerified.Proofs.Sparse.RefineSg.Model

/-!
# The native contract of `refine_sg_pure`

`SgNative exe` is what the Kraken proof establishes for the linked bytes of
`refine_sg_pure` (`exe`), as `CellsNative` for `refine_cells`. From a native entry state,
with `RDI` pointing to the struct `nv_sg` and the thirteen regions (in the order of
`RefineSg.encode`) laid out as `CellsMem` views, pairwise apart, apart from the struct's
read-only fields (its first 148 bytes) and from the return-address slot, every execution
returns to the pushed address. It returns `longcode` in `RAX`, preserves `RSP`, the
callee-saved registers and DF, and writes the new contents of the regions given by
`RefineSg.onBytes`, and nothing else.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse

/-- The region lengths, in the order of `RefineSg.encode`. -/
def lengths (vm1sz vm2sz elen n m : Nat) : List Nat :=
  [4 * n, 4 * n, 8 * m, 8 * n, 4 * n, 4 * elen, 4 * n, 4 * n, 4 * n, 4 * n, 2 * vm1sz, 2 * vm2sz,
   12 + 4 * 80 + 8 * 64]

/-- The native contract of the routine `exe`. -/
def SgNative (exe : Executable) : Prop :=
  ∀ (s : MachineState) (ra : _root_.Int64) (sa : BitVec 64) (R : List Region)
    (vm1sz vm2sz elen lc : BitVec 64) (level n m na init : BitVec 32) (lc' : Nat)
    (outs : List (List Nat)),
    s.pc = exe.addrOf 0 →
    s.data.regs.get64 .rdi = sa →
    Mem.loadInt s.data.dmem s.data.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int) →
    -- the struct: twelve region pointers, three `size_t`s, `longcode` and five `int`s
    R.length = 13 →
    (∀ k < 12, Mem.loadInt s.data.dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int)) →
    R[12]!.1 = sa + 148 →
    Mem.loadInt s.data.dmem (sa + 96) 8 = some (vm1sz.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 104) 8 = some (vm2sz.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 112) 8 = some (elen.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 120) 8 = some (lc.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 128) 4 = some (level.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 132) 4 = some (n.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 136) 4 = some (m.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 140) 4 = some (na.toNat : Int) →
    Mem.loadInt s.data.dmem (sa + 144) 4 = some (init.toNat : Int) →
    -- the regions
    R.map (·.2.1) = lengths vm1sz.toInt.toNat vm2sz.toInt.toNat elen.toInt.toNat n.toInt.toNat
      m.toInt.toNat →
    Holds s.data.dmem (view R (s.data.dmem[·]?)) →
    R.Pairwise Apart →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 148 a) →
    (∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - s.data.regs.rsp.toBitVec).toNat) →
    (∀ r ∈ R, r.2.1 < 2 ^ 64) →
    RefineSg.onBytes vm1sz.toInt vm2sz.toInt elen.toInt lc.toInt level.toInt n.toInt m.toInt na.toInt
      init.toInt (R.map regionBytes) = some (lc', outs) →
    Eventually (step1 exe) (fun u =>
      u.pc = ra ∧ u.data.regs.rax.toBitVec = BitVec.ofNat 64 lc' ∧
      u.data.regs.rsp = s.data.regs.rsp + 8 ∧
      (u.data.regs.rbx = s.data.regs.rbx ∧ u.data.regs.rbp = s.data.regs.rbp ∧
        u.data.regs.r12 = s.data.regs.r12 ∧ u.data.regs.r13 = s.data.regs.r13 ∧
        u.data.regs.r14 = s.data.regs.r14 ∧ u.data.regs.r15 = s.data.regs.r15) ∧
      u.data.df = s.data.df ∧
      Holds u.data.dmem (view (written R outs) (s.data.dmem[·]?))) s

end NautyVerified.Hybrid.SgAsm
