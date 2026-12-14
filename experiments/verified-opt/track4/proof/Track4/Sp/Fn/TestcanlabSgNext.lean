import Track4.Sp.Fn.TestcanlabSgMark

/-!
# `testcanlab_sg`: the next row or `return 0` (chunk 54, indices 131..141)

`rbp += 1`, `edx = 1`, `cmp %rbp, n`: back to the row head (`RowAt (i + 1)`), or (all rows
without outcome) `vmark1_val = cx`, `*samerows = n` and `return 0` (`scan_all`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  ofNat32_of64 toInt16)
open Track4.Sp.Fn.UpdatecanSg (store_eq toInt32_ofNat)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

set_option maxRecDepth 100000 in
theorem c54a137 : chunk054.toExecutable.addrOf 137 = 0x409ea1 := by decide

section NextS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 137: `*samerows = n`, `return 0`. -/
theorem all_exit (sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (x0 : Int) (s : MachineData)
    (hR : TR t L cl pl n s) (hsl : SlR t L cl psr n cap vs) (hM : MkOk cap sv mk) (hn : n < 2 ^ 30)
    (hr : Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab = (0, n))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw)
      ⟨s, chunk054.toExecutable.addrOf 137⟩ := by
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F2, h2⟩ := slot_hi4 hmem (i := 9) (by omega) hsl.sl.s9
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1 h2 F2
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 x0).At psr) ⋆ F := by
    unfold TX at hmem; simp only [sep_comm_l _ (cell 4 psr x0) _] at hmem
    exact ⟨_, rest_load hmem⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofInt_ofBytes_toBytes 64 8 rfl, hsl.sl.s11, BitVec.ofInt_toInt,
        ofNat_toNat_bv, ofInt_zero64])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr (n : Int)) b Z) := by
    rw [← hd1, store_eq (a' := psr) (w := (n : Int)) ?_ ?_]
    · exact ps_store hmem _
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofInt_ofBytes_toBytes 64 8 rfl, hsl.sl.s11, BitVec.ofInt_toInt,
        ofNat_toNat_bv, ofInt_zero64]
    · rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
      have e : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e]; exact toInt32_ofNat (by omega)
  clear hd1 hmem
  exact eventually_weaken _ _ _ _ (fun st h => fin_of t ra G sg L c cl pl psr lab Z nde nv lens vv dv
    ev b cap cap1 Rw hM hr h) (exit0_spec t _ ra vs hsl.sl.sv _ hR.rsp hR.df hm1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 131: row `i` without outcome; the next row, or `return 0`. -/
theorem next_spec (i : Nat) (x0 : Int) (Q : MachineState → Prop) (hn : n < 2 ^ 30)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (KR : ∀ st, RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev (cell 4 psr x0) b cap cap1 Rw
      (i + 1) st → Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : At131 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 131⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 131⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hrbx, hrdi, hrbp, hrcx, hsl, hM, hi, hw, hpre, hmem⟩ := h
  replace hw : WInv n lab w := hw
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hR.rsp
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 5) (by omega)
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vb _ vt _
  have hvb : vb = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrbp, ← BitVec.ofNat_add, Nat.add_comm]
  clear_value vb
  subst hvb
  have hz : (vt == BitVec.zero 64) = decide (n = i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofInt_ofBytes_toBytes 64 8 rfl, hsl.s5, BitVec.ofInt_natCast]
    exact sub64_beq_zero (by omega) (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  clear h1 F1
  by_cases hl : n = i + 1
  · simp only [hl, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨F2, h2⟩ := st_load hmem
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h2 ?_
      simp only [address_size, rip_addr, c54a137]; decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    clear h2 F2
    generalize hd1 : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
          (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x0) b Z) := by
      rw [← hd1, store_eq (a' := vmark1ValA) (w := (sv : Int))
        (by simp only [address_size, rip_addr, c54a137]; decide)
        (by rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := hM.sv2; omega), toInt16 (by have := hM.sv2; omega)])]
      exact st_store hmem _
    clear hd1 hmem
    have hr := scan_all hS (fun i' hi' => hpre i' (by omega))
    exact eventually_weaken _ _ _ _ hQ (all_exit t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b
      cap cap1 Rw sv vs w mk x0 _ ⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩ hsl hM hn hr hm1)
  · simp only [hl, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    refine KR _ ⟨rfl, vs, sv, w, mk, v0, ⟨⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩, hrbx, hrdi,
      rfl, ?_, hrcx⟩, hsl, hM, fun h => absurd h (by omega), by omega, hw, hpre, hmem⟩
    rfl

end NextS
end Track4.Sp.Fn.TestcanlabSg
