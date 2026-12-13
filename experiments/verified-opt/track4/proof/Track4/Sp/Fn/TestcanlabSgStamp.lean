import Track4.Sp.Fn.TestcanlabSgRow

/-!
# `testcanlab_sg`: the stamp test (chunk 54, indices 87..89)

`cmp $0x7cff, %cx` / `jg` to 151 (stamp at 32000: the `memset` path, `At151`), else
`add $1, %ecx` and on to the mark pass (`At90`, every mark below the new stamp).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  sub_beq_zero ofNat32_of64 toInt16 ofNatW_of64 jg_z jg_s jg_o jg_false)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

/-- `work1` inverts `lab` below `n`. Kept as a definition: as a bare hypothesis
`∀ j < n, w lab[j]! = j` in a `kstep` context it makes the step's simplification blow up. -/
def WInv (n : Nat) (lab : Array Nat) (w : Nat → Int) : Prop := ∀ j < n, w lab[j]! = j

/-- The registers at index 90 (the mark pass) with stamp `sv` in `cx`. -/
structure R90 (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (pw pm : BitVec 64)
    (i sv off deg goff : Nat) (s : MachineData) : Prop where
  tr : TR t L cl pl n s
  rbx : s.regs.rbx.toBitVec = pw
  rdi : s.regs.rdi.toBitVec = pm
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 deg
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 goff
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 off

section StampS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- Index 90: row `i`'s degrees agree, the new stamp `sv` in `cx`, every mark below it. -/
def At90 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 90 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    R90 t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    (∀ x < cap, 0 ≤ mk x ∧ mk x < sv) ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

/-- Index 151: as `At87`, the stamp at 32000. -/
def At151 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 151 ∧ ∃ (vs : Nat → Int) (w mk : Nat → Int) (v0 : Int),
    R87 t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i 32000 Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ MkOk cap 32000 mk ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 87..89: the stamp test. -/
theorem s87_spec (i : Nat) (x0 : Int) (Q : MachineState → Prop)
    (K90 : ∀ st, At90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (K151 : ∀ st, At151 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 87⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 87⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hsl, h4, hM, hv0, hi, hde, hw, hpre, hmem⟩ := h
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv := hR.rr.rcx
  have hst1 := hM.sv1
  have hst2 := hM.sv2
  have hu := hR.rr
  have hv := hR.rr.tr
  sym =>
  kstep 1
  tactic =>
  rename_i vg _
  have hvg : vg = BitVec.ofNat 16 sv - 31999#16 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrcx, ofNatW_of64 16 (by omega)]
  have hz := hvg ▸ jg_z hst1 hst2
  have hs := hvg ▸ jg_s hst1 hst2
  have ho := hvg ▸ jg_o hst1 hst2
  clear_value vg
  simp (config := { zetaDelta := true }) only [hz, hs, ho, Nat.shiftRight_zero, ofNat_toNat_bv,
    hrcx, ofNatW_of64 16 (by omega)]
  by_cases h32 : sv = 32000
  · subst h32
    simp only [show decide (32000 = 31999) = false from rfl,
      show decide (32000 < 31999) = false from rfl]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact K151 _ ⟨rfl, vs, w, mk, v0, ⟨⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hu.rbx,
      hu.rdi, hu.rbp, hu.rdx, hu.rcx⟩, hR.r8, hR.r9, hR.r10⟩, hsl, h4, hM, hi, hde, hw, hpre, hmem⟩
  · have hsf : decide (sv < 31999) = !decide (sv = 31999) := by
      by_cases h' : sv = 31999
      · simp [h']
      · simp only [h', decide_false, Bool.not_false, decide_eq_true_eq]; omega
    rw [hsf]
    sym =>
    kstep 1
    tactic =>
    simp only [jg_false, ite_false]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    refine K90 _ ⟨rfl, vs, sv + 1, w, mk, v0, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩,
      hu.rbx, hu.rdi, hu.rbp, ?_, hR.r8, hR.r9, hR.r10⟩, hsl, h4, by omega, by omega,
      fun x hx => ⟨(hM.bnd x hx).1, by have := (hM.bnd x hx).2; omega⟩, hi, hde, hw, hpre, hmem⟩
    rename_i va _
    have hva : va.toNat = sv + 1 := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hrcx, ofNatW_of64 32 (by omega)]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    show BitVec.setWidth 64 va = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hva, BitVec.toNat_ofNat]

end StampS
end Track4.Sp.Fn.TestcanlabSg
