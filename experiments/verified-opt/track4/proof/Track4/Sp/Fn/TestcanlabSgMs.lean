import Track4.Sp.Fn.TestcanlabSgStamp

/-!
# `testcanlab_sg`: the stamp overflow (chunk 54, indices 151..166)

`cmpq $0, vmark1_sz` / `je` (not taken: `vmark1_sz = cap ≥ n > 0`), spill `r8d`, `r9`, `r10`,
`call memset(vmark1, 0, 2 * cap)` (`MsCall`); back from it (`ms_back_spec`): reload, `rdi = rax`,
stamp 1, on to `At90` with every mark 0.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc storeInt_congr
  beq_zero_ofNat)
open Track4.Sp.Fn.UpdatecanSg (store_eq setW_toInt W4)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

section MsS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- At the call of `memset(vmark1, 0, 2 * cap)` (index 159). -/
def MsCall (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 160 + -34195 ∧ ∃ (vs : Nat → Int) (w mk : Nat → Int) (v0 : Int),
    ZT t L cl pl n 160 st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofInt 64 (b .work1) ∧
    st.data.regs.rbp.toBitVec = BitVec.ofNat 64 i ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧ st.data.regs.rdx.toBitVec.toNat = 2 * cap ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧
    vs 7 = (BitVec.ofNat 64 Rw.offsets[i]!).toInt ∧ vs 8 = (BitVec.ofNat 64 G.offsets[lab[i]!]!).toInt ∧
    Int.toBytes 4 (vs 9) = Int.toBytes 4 (Rw.degree i : Int) ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk054.toExecutable.addrOf 160) vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

theorem slr_spill {vs : Nat → Int} (h : SlR t L cl psr n cap vs) (d a e : Int) :
    SlR t L cl psr n cap (upd (upd (upd vs 9 (W4 d (vs 9))) 8 a) 7 e) := by
  obtain ⟨⟨hsv, h0, h1, h2, h3, h9, h11⟩, h5, h6, h10⟩ := h
  refine ⟨⟨savedOk_upd (savedOk_upd (savedOk_upd hsv (i := 9) (by omega) _) (i := 8) (by omega) _)
    (i := 7) (by omega) _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [upd, show (0 : Nat) ≠ 7 by decide, show (0 : Nat) ≠ 8 by decide,
      show (0 : Nat) ≠ 9 by decide, show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 8 by decide,
      show (1 : Nat) ≠ 9 by decide, show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 8 by decide,
      show (2 : Nat) ≠ 9 by decide, show (3 : Nat) ≠ 7 by decide, show (3 : Nat) ≠ 8 by decide,
      show (3 : Nat) ≠ 9 by decide, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide,
      show (11 : Nat) ≠ 7 by decide, show (11 : Nat) ≠ 8 by decide, show (11 : Nat) ≠ 9 by decide,
      show (5 : Nat) ≠ 7 by decide, show (5 : Nat) ≠ 8 by decide, show (5 : Nat) ≠ 9 by decide,
      show (6 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 8 by decide, show (6 : Nat) ≠ 9 by decide,
      show (10 : Nat) ≠ 7 by decide, show (10 : Nat) ≠ 8 by decide, show (10 : Nat) ≠ 9 by decide,
      ↓reduceIte, hi_W4, *]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 151..159: to the `memset` call. -/
theorem ms_call_spec (i : Nat) (x0 : Int) (hcap : n ≤ cap) (hcb : 2 * cap < 2 ^ 64) (hn : n < 2 ^ 30)
    (hlab : LabOk n lab) (s : MachineData)
    (h : At151 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 151⟩) :
    Eventually (step1 chunk054.toExecutable)
      (MsCall t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i)
      ⟨s, chunk054.toExecutable.addrOf 151⟩ := by
  obtain ⟨-, vs, w, mk, v0, hR, hsl, h4, hM, hi, hde, hw, hpre, hmem⟩ := h
  replace hw : WInv n lab w := hw
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hR.rr.tr.rsp
  have hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) := hR.r8
  have hu := hR.rr
  have hv := hR.rr.tr
  have hdl : Rw.degree i ≤ n := hde ▸ IsautomSg.deg_le G (hlab.small i hi)
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 6) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 cap := by
    simp (config := { zetaDelta := true }) only [hsl.s6, ofInt_ofBytes_toBytes 64 8 rfl]
    rw [BitVec.sub_zero, BitVec.ofInt_natCast]
  have hz : (vt == BitVec.zero 64) = false := by
    rw [hvt, beq_zero_ofNat (by omega)]; simp only [decide_eq_false_iff_not]; omega
  clear_value vt
  subst hvt
  simp (config := { zetaDelta := true }) only [hz]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_false]
  clear h1 F1
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 10) (by omega)
  obtain ⟨F3, h3⟩ := slot_lo4 hmem (i := 9) (by omega) rfl
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2 h3 F3
  generalize hd9 : Mem.storeInt _ _ _ _ = d9
  have hm9 : d9 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 9 (W4 (Rw.degree i : Int) (vs 9))) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z) := by
    rw [← hd9, store_eq (a' := cellAddr 8 (t.regs.rsp.toBitVec - 152) 9) (w := (Rw.degree i : Int))
      (by taddr; rw [hrsp]; try bv_omega)
      (by simp only [ofNat32_toNat, hr8]; exact setW_toInt (by omega))]
    exact slot_store4 hmem (by omega) rfl _
  clear hd9 hmem
  obtain ⟨F4, g4⟩ := slot_load hm9 (i := 8) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq g4 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm8 := slot_store hm9 (i := 8) (by omega) (a := s.regs.rsp.toBitVec + 64#64)
    (by rw [hrsp, cellAddr]; try bv_omega) s.regs.r9.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 64#64) _ _ (by taddr)]
  generalize Mem.storeInt _ _ _ _ = d8 at hm8 ⊢
  clear g4 F4 hm9
  obtain ⟨F5, g5⟩ := slot_load hm8 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq g5 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm7 := slot_store hm8 (i := 7) (by omega) (a := s.regs.rsp.toBitVec + 56#64)
    (by rw [hrsp, cellAddr]; try bv_omega) s.regs.r10.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 56#64) _ _ (by taddr)]
  generalize Mem.storeInt _ _ _ _ = d7 at hm7 ⊢
  clear g5 F5 hm8
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm7)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 160 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r9; subst hr9
  have hm6 := call_mem hm7 (chunk054.toExecutable.addrOf 160)
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  refine .done _ ⟨rfl, _, w, mk, v0, ⟨hv.df, ?_, hv.r12, hv.r13, hv.r14, hv.r15⟩, hu.rbx, hu.rbp,
    hu.rdi, ?_, ?_, slr_spill t L cl psr cap hsl _ _ _, by simp only [upd, ↓reduceIte,
      show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 8 by decide, show (4 : Nat) ≠ 9 by decide, h4],
    by simp only [upd, ↓reduceIte]; exact congrArg BitVec.toInt hR.r10,
    by simp only [upd, ↓reduceIte, show (8 : Nat) ≠ 7 by decide]; exact congrArg BitVec.toInt hR.r9,
    by simp only [upd, ↓reduceIte, show (9 : Nat) ≠ 7 by decide, show (9 : Nat) ≠ 8 by decide, lo_W4],
    hi, hde, hw, hpre, hm6⟩
  · show t.regs.rsp.toBitVec - 160 = t.regs.rsp.toBitVec - BitVec.ofNat 64 160; rfl
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl, hsl.s10]
    rw [show (2 : Int) * (cap : Int) = ((2 * cap : Nat) : Int) by omega, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat]
    omega

end MsS
end Track4.Sp.Fn.TestcanlabSg
