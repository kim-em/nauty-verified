import Track4.Sp.Fn.TestcanlabSgRow

/-!
# `testcanlab_sg`: the row head's loads (chunk 54, indices 74..86)

`slot 4 hi = i`, `r10 = c->v[i]`, `r8 = c->d[i]`, `r9 = g->v[lab[i]]`, `eax = g->d[lab[i]]`, then
`cmp eax, r8d` / `jne` to the degree-mismatch exit (`deg_exit`), else `At87`. Split in four
segments: `head_b2` (82..84) and `head_c` (85, 86) here; 74..81 in `TestcanlabSgHeadA`.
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
/-- Indices 85, 86: `cmp eax, r8d`, `jne` to 198. -/
theorem head_c (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (v0 x0 : Int) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (K : ∀ st, At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (hR : R87 t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!))
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int)) (hM : MkOk cap sv mk)
    (hv0 : i = 0 → v0 = sv) (hi : i < n) (hn : n < 2 ^ 30)
    (hdl : Rw.degree i ≤ n) (hgl : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ≤ n)
    (hw : ∀ j < n, w lab[j]! = j) (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 85⟩ := by
  have hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) := hR.r8
  have hu := hR.rr
  have hv := hR.rr.tr
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (Rw.degree i) -
      BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!) := by
    simp (config := { zetaDelta := true }) only [hr8, hrax, ofNat32_of64,
      UInt64.toNat_ofBitVec, BitVec.setWidth_eq, Nat.shiftRight_zero, ofNat_toNat_bv]
  have hz := hvt ▸ sub_beq_zero (a := Rw.degree i)
    (c := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!) (by omega) (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hde : Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!
  · simp only [hde, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact K _ ⟨rfl, vs, sv, w, mk, v0, ⟨⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hu.rbx,
      hu.rdi, hu.rbp, hu.rdx, hu.rcx⟩, hR.r8, hR.r9, hR.r10⟩, hsl, h4, hM, hv0, hi, hde, hw, hpre, hmem⟩
  · simp only [hde, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact eventually_weaken _ _ _ _ hQ (deg_exit t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b
      cap cap1 Rw i sv vs w mk v0 x0 _ ⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩ hu.rcx hu.rdx
      hr8 hrax hsl h4 hM hv0 hi hn hde hdl hgl hpre hS hmem)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 82..84: `r9 = g->v[lab[i]]`, `rsi = g->d`, `eax = g->d[lab[i]]`. -/
theorem head_b2 (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (v0 x0 : Int) (Q : MachineState → Prop)
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (K : ∀ st, At87 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (hRR : RR t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv s)
    (hrsi : s.regs.rsi.toBitVec = L.v)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 Rw.offsets[i]!)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 lab[i]!)
    (hli : lab[i]! < n) (hgo : G.offsets[lab[i]!]! < 2 ^ 40)
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int)) (hM : MkOk cap sv mk)
    (hv0 : i = 0 → v0 = sv) (hi : i < n) (hn : n < 2 ^ 30)
    (hdl : Rw.degree i ≤ n) (hgl : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ≤ n)
    (hw : ∀ j < n, w lab[j]! = j) (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 82⟩ := by
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hRR.tr.rsp
  have hv := hRR.tr
  obtain ⟨F1, h1⟩ := gv_load hmem hli
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F3, h3⟩ := gd_load hmem hli
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsi, hrax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by
      taddr; simp only [hsl.sl.s1, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
      rw [hrax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1 h2 F2 h3 F3
  exact head_c t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv vs w mk v0 x0 Q
    hQ K _ ⟨⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hRR.rbx, hRR.rdi, hRR.rbp, hRR.rdx,
      hRR.rcx⟩, hr8, ld8 (by omega), hr10⟩ (zx4 (by omega)) hsl h4 hM hv0 hi hn hdl hgl hw hpre hS hmem

end HeadS
end Track4.Sp.Fn.TestcanlabSg
