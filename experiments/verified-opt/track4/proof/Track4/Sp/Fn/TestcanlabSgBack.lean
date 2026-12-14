import Track4.Sp.Fn.TestcanlabSgMs

/-!
# `testcanlab_sg`: back from the stamp overflow's `memset` (chunk 54, indices 160..166)

Reload `r10`, `r9`, `r8d` (sign-extended) from the frame, `rdi = rax` (`vmark1`), stamp 1,
`jmp` to the mark pass (`At90`, every mark 0).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

section BackS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 160..166: back from `memset`, on to the mark pass with stamp 1. -/
theorem ms_back_spec (i : Nat) (x0 : Int) (vs : Nat → Int) (w : Nat → Int) (v0 : Int)
    (hn : n < 2 ^ 30) (hlab : LabOk n lab) (s : MachineData)
    (hT : TR t L cl pl n s) (hrbx : s.regs.rbx.toBitVec = BitVec.ofInt 64 (b .work1))
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i)
    (hrax : s.regs.rax.toBitVec = BitVec.ofInt 64 (b .vmark1))
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int))
    (h7 : vs 7 = (BitVec.ofNat 64 Rw.offsets[i]!).toInt)
    (h8 : vs 8 = (BitVec.ofNat 64 G.offsets[lab[i]!]!).toInt)
    (h9 : Int.toBytes 4 (vs 9) = Int.toBytes 4 (Rw.degree i : Int)) (hi : i < n)
    (hde : Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!)
    (hw : WInv n lab w) (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) (fun _ => 0) cap) (cell 2 vmark1ValA v0)
        (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (At90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i)
      ⟨s, chunk054.toExecutable.addrOf 160⟩ := by
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hT.rsp
  have hdl : Rw.degree i ≤ n := hde ▸ IsautomSg.deg_le G (hlab.small i hi)
  obtain ⟨F7, g7⟩ := slot_load hmem (i := 7) (by omega)
  obtain ⟨F8, g8⟩ := slot_load hmem (i := 8) (by omega)
  obtain ⟨F9, g9⟩ := slot_lo4 hmem (i := 9) (by omega) h9
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq g7 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq g8 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq g9 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, vs, 1, w, fun _ => 0, v0, ⟨⟨hT.df, hT.rsp, hT.r12, hT.r13, hT.r14, hT.r15⟩,
    hrbx, ?_, hrbp, ?_, ?_, ?_, ?_⟩, hsl, h4, Nat.le_refl _, by omega,
    fun _ _ => ⟨Int.le_refl _, by simp⟩, hi, hde, hw, hpre, hmem⟩
  · exact hrax
  · rfl
  · simp only [sx4 (show Rw.degree i < 2 ^ 31 by omega)]
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl, h8, BitVec.ofInt_toInt]
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl, h7, BitVec.ofInt_toInt]

end BackS
end Track4.Sp.Fn.TestcanlabSg
