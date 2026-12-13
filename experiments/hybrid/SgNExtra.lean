import SgNCell

/-!
# The extra fragments of a nontrivial split: `extra` (instructions 505-916)

`sortindirect` on the extra fragments, the push of the second fragment, the extra fragments'
`CELLSTART`s and pushes, and the exchange of the largest fragment with `v1` in `active`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- `.Lnd`'s extra fragments, from instruction 505 back to `.Lnd`. -/
theorem extra_nd (hD : Proofs.RefineSg.Dims E.P) {s t : St} {v1 v2 v3 j i hc : Nat} {d : MachineData}
    (hI : Proofs.RefineSg.Inv E.P s)
    (hF : Fn E hc d.regs d.zmms d.df) (h12 : d.regs.r12.toBitVec = E.hcl + BitVec.ofNat 64 (4 * (i + 1)))
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode) (hlc : s.longcode < 32768)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 v1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 v2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 v3) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 j)
    (hz9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive))
    (himg : E.Img s d.dmem) (hv12 : v1 < v2) (hv23 : v2 ≤ v3) (hv3j : v3 < j) (hj : j ≤ E.P.n)
    (ht : extra E.P v1 v2 v3 j s = some t)
    (Q : MachineState → Prop) (cont : ∀ d', ND E t (i + 1) hc d' → At 356 d' Q) : At 505 d Q := by
  sorry

end

end NautyVerified.Hybrid.SgAsm
