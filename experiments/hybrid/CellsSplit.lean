import CellsBlocksC
import CellsImgOps

/-!
# A cell that splits

`cell_split` runs instructions 76-190 for a nontrivial cell whose counts are not
all equal: zero and fill the buckets, scan the groups, place and copy the
vertices, fix `active`, restore the loop registers and jump back to `.Lreload`.
`cell_wf` says the model's `cell` keeps the facts the native code needs.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

/-- The facts about the model state that the native code relies on between cells. -/
structure Wf (P : Par) (s : St) : Prop where
  lab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n
  ptn : ∀ j < P.n, -2 ^ 31 ≤ s.ptn j ∧ s.ptn j < 2 ^ 31
  last : s.ptn (P.n - 1) ≤ P.level
  code : s.longcode < 32768

/-- The model's `cell` keeps `Wf`. -/
theorem cell_wf (P : Par) (st st' : St) (cell1 cell2 : Nat) (hc : cell1 < cell2) (hc2 : cell2 < P.n)
    (hlv : -2 ^ 31 ≤ P.level ∧ P.level < 2 ^ 31)
    (hwf : Wf P st) (hcell : cell P cell1 cell2 st = some st') : Wf P st' := by
  sorry

variable [Kraken.WellFormedLayout cells]

/-- Instructions 76-190: a cell `[cell1, cell2]` whose counts `cnt` (from the member
    loop, with minimum `bmin` and maximum `bmax`) are not all equal. -/
theorem cell_split {E : Ctx} {lc : Nat} (h : E.Ok lc) (st st' : St) (cell1 cell2 bmin bmax : Nat)
    (cnt : Nat → Int) (hc : cell1 < cell2) (hc2 : cell2 < E.P.n) (hwf : Wf E.P st)
    (hmem : members E.P st.lab (cell2 + 1 - cell1) cell1 st.count (E.P.n + 1) 0 = (cnt, bmin, bmax))
    (hne : bmin ≠ bmax) (hcell : cell E.P cell1 cell2 st = some st')
    (d : MachineData) (Q : MachineState → Prop)
    (hrdi : d.regs.rdi.toBitVec = E.A) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 cell1)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 bmin) (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 bmax)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) (hr10 : d.regs.r10.toBitVec = E.lab)
    (hrbx : d.regs.rbx.toBitVec = E.count) (hr15 : d.regs.r15.toBitVec = E.bucket)
    (hz12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode))
    (himg : E.Img { st with count := cnt } d.dmem)
    (cont : ∀ (d' : MachineData) (a b c e f : UInt64),
      d'.regs = { d.regs with
        rax := a, rcx := b, rdx := c, rbp := e, rsi := f,
        r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d'.zmms = { d.zmms with
        zmm8 := vx d.regs.r11.toBitVec, zmm9 := vx d.regs.r12.toBitVec,
        zmm10 := vx d.regs.r13.toBitVec, zmm11 := vx d.regs.r14.toBitVec,
        zmm12 := vx (BitVec.ofNat 64 st'.longcode) } →
      d'.df = d.df → E.Img st' d'.dmem → At 23 d' Q) :
    At 76 d Q := by
  sorry

end NautyVerified.Hybrid.CellsAsm
