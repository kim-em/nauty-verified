import Track4.Sp.Fn.TestcanlabSgHead
import Track4.Sp.Fn.TestcanlabSgStamp

/-!
# `testcanlab_sg`: the row head's first loads (chunk 54, indices 74..81) and `head_spec`

`head_a` (74..78: `slot 4 hi = i`, `r10 = c->v[i]`), `head_b1` (79..81: `r8 = c->d[i]`,
`rax = lab[i]`), then `head_b2`/`head_c` (`TestcanlabSgHead`). `WInv` keeps the `work1` fact
opaque during the steps.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  sub_beq_zero ofNat32_of64 toInt16)
open Track4.Sp.Fn.UpdatecanSg (store_eq toInt_bv64 setW_toInt u_jge toInt32_ofNat)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

section HeadS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 79..81: `rax = c->d`, `r8 = c->d[i]`, `rax = lab[i]`. -/
theorem head_b1 (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (v0 x0 : Int) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (K : ∀ st, At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (hRR : RR t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv s)
    (hrsi : s.regs.rsi.toBitVec = L.v)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 Rw.offsets[i]!)
    (hCR : CanonRowsI Rw n vv dv ev) (hlab : LabOk n lab) (hgo : G.offsets[lab[i]!]! < 2 ^ 40)
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int)) (hM : MkOk cap sv mk)
    (hv0 : i = 0 → v0 = sv) (hi : i < n) (hn : n < 2 ^ 30)
    (hw : ∀ j < n, w lab[j]! = j) (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 79⟩ := by
  replace hw : WInv n lab w := hw
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hRR.tr.rsp
  have hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i := hRR.rbp
  have hr13 : s.regs.r13.toBitVec = pl := hRR.tr.r13
  have hv := hRR.tr
  have hli := hlab.small i hi
  have hdl := hCR.deg i hi
  have hgl := IsautomSg.deg_le G hli
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F2, h2⟩ := cd_load hmem hi
  rw [hCR.d i hi] at h2
  obtain ⟨F3, h3⟩ := lab_load hmem hi
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by
      taddr; simp only [hsl.sl.s3, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
      rw [hrbp, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hr13, hrbp, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1 h2 F2 h3 F3
  exact head_b2 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv vs w mk v0 x0 Q
    hQ K _ ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hRR.rbx, hRR.rdi, hRR.rbp, hRR.rdx,
      hRR.rcx⟩ hrsi hr10 (sx4 (by omega)) (by simp only [arrInt]; exact sx4 (by omega)) hli hgo
    hsl h4 hM hv0 hi hn hdl hgl hw hpre hS hmem

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 74..78: `rax = c->v`, `rsi = g->v`, `slot 4 hi = i`, `r10 = c->v[i]`. -/
theorem head_a (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (v0 x0 : Int) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (K : ∀ st, At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (hRR : RR t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv s)
    (hCR : CanonRowsI Rw n vv dv ev) (hlab : LabOk n lab)
    (hof : Rw.offsets[i]! < 2 ^ 40) (hgo : G.offsets[lab[i]!]! < 2 ^ 40)
    (hsl : SlR t L cl psr n cap vs) (hM : MkOk cap sv mk)
    (hv0 : i = 0 → v0 = sv) (hi : i < n) (hn : n < 2 ^ 30)
    (hw : ∀ j < n, w lab[j]! = j) (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 74⟩ := by
  replace hw : WInv n lab w := hw
  have hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i := hRR.rbp
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hRR.tr.rsp
  have hv := hRR.tr
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 0) (by omega)
  obtain ⟨F3, h3⟩ := slot_hiF hmem (i := 4) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => simp [Int.toBytes_length]
  kstep 0
  tactic =>
  clear h1 F1 h2 F2 h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 4 (W4H (i : Int) (vs 4))) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z) := by
    rw [← hd1, store_eq (a' := cellAddr 8 (t.regs.rsp.toBitVec - 152) 4 + 4) (w := (i : Int))
      (by taddr; rw [hrsp]; try bv_omega)
      (by simp only [ofNat32_toNat, hrbp]; exact setW_toInt (by omega))]
    exact slot_store4h hmem (by omega) rfl _
  clear hd1 hmem
  have hsl' : SlR t L cl psr n cap (upd vs 4 (W4H (i : Int) (vs 4))) :=
    ⟨⟨savedOk_upd hsl.sl.sv (i := 4) (by omega) _, hsl.sl.s0, hsl.sl.s1, hsl.sl.s2, hsl.sl.s3,
      hsl.sl.s9, hsl.sl.s11⟩, hsl.s5, hsl.s6, hsl.s10⟩
  have h4 : hi4 (upd vs 4 (W4H (i : Int) (vs 4)) 4) = Int.toBytes 4 (i : Int) := by
    simp only [upd, ↓reduceIte]; exact hi_W4H _ _
  obtain ⟨F4, h5⟩ := cv_load hm1 hi
  rw [hCR.v i hi] at h5
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by
      taddr; simp only [hsl.sl.s2, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
      rw [hrbp, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F4
  exact head_b1 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv _ w mk v0 x0 Q
    hQ K _ ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hRR.rbx, hRR.rdi, hRR.rbp, hRR.rdx,
      hRR.rcx⟩
    (by simp only [hsl.sl.s0, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt])
    (ld8 (by omega)) hCR hlab hgo hsl' h4 hM hv0 hi hn hw hpre hS hm1

/-- **The row head** (74..86): either the degree-mismatch exit (`TFin`) or `At87`. -/
theorem head_spec (i : Nat) (x0 : Int) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (K : ∀ st, At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (hCR : CanonRowsI Rw n vv dv ev) (hlab : LabOk n lab) (hn : n < 2 ^ 30)
    (hoff : ∀ i < n, Rw.offsets[i]! < 2 ^ 40) (hgoff : ∀ i < n, G.offsets[i]! < 2 ^ 40)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (s : MachineData)
    (h : RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw i
      ⟨s, chunk054.toExecutable.addrOf 74⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 74⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hsl, hM, hv0, hi, hw, hpre, hmem⟩ := h
  exact head_a t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv vs w mk v0 x0 Q
    hQ K s hR hCR hlab (hoff i hi) (hgoff _ (hlab.small i hi)) hsl hM hv0 hi hn hw hpre hS hmem

end HeadS
end Track4.Sp.Fn.TestcanlabSg
