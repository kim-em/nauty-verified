import Track4.Sp.Fn.TestcanlabSgInv

/-!
# `testcanlab_sg`: the row head (chunk 54, indices 74..86) and the degree-mismatch exit (198..209)

`TFin`: the procedure's end, `eax = (testcanlab g R lab).1`, `*samerows = .2`, the stamp written
back with all marks below it. `deg_exit` (index 198: `vmark1_val = cx` if a row was done,
`*samerows = i`, `jge` to `return 1`, else `return -1`); `At87`, the state after the row's loads (74..86) when the degrees agree.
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

set_option maxRecDepth 100000 in
theorem c54a202 : chunk054.toExecutable.addrOf 202 = 0x409f60 := by decide

section TFinS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- The end of `testcanlab_sg`. -/
def TFin (st : MachineState) : Prop :=
  ∃ (w mk : Nat → Int) (sv : Nat), MkOk cap sv mk ∧
    TDone t (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int))
      (cell 4 psr ((Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).2 : Int)) b Z) ra
      (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab).1 st

/-- From the exit lemmas' `TDone` to `TFin`, once the result is known. -/
theorem fin_of {w mk : Nat → Int} {sv : Nat} (hM : MkOk cap sv mk) {v : Int} {i : Nat}
    (hr : Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab = (v, i)) {st : MachineState}
    (h : TDone t (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int))
      (cell 4 psr (i : Int)) b Z) ra v st) :
    TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st :=
  ⟨w, mk, sv, hM, by rw [hr]; exact h⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 202: `*samerows = i`, `cmp eax, r8d`, `jge` to `return 1` (184), else `return -1`. -/
theorem deg_tail (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (x0 : Int) (s : MachineData)
    (hR : TR t L cl pl n s)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!))
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int)) (hM : MkOk cap sv mk)
    (hi : i < n) (hn : n < 2 ^ 30)
    (hdl : Rw.degree i ≤ n) (hgl : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ≤ n)
    (hr : Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab =
      (if Rw.degree i < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! then -1 else 1, i))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw)
      ⟨s, chunk054.toExecutable.addrOf 202⟩ := by
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F2, h2⟩ := slot_hi4 hmem (i := 4) (by omega) h4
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
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr (i : Int)) b Z) := by
    rw [← hd1, store_eq (a' := psr) (w := (i : Int)) ?_ ?_]
    · exact ps_store hmem _
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofInt_ofBytes_toBytes 64 8 rfl, hsl.sl.s11, BitVec.ofInt_toInt,
        ofNat_toNat_bv, ofInt_zero64]
    · rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
      have e : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e]; exact toInt32_ofNat (by omega)
  clear hd1 hmem
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (Rw.degree i) -
      BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!) := by
    simp (config := { zetaDelta := true }) only [hr8, hrax, ofNat32_toNat, ofNat32_of64,
      UInt64.toNat_ofBitVec, BitVec.setWidth_eq, Nat.shiftRight_zero, ofNat_toNat_bv]
  clear_value vt
  subst hvt
  sym =>
  kstep 1
  tactic =>
  have e8 : BitVec.ofNat 32 s.regs.r8.toNat = BitVec.ofNat 32 (Rw.degree i) := by
    rw [← UInt64.toNat_toBitVec, hr8, ofNat32_of64]
  have ea : BitVec.ofNat 32 s.regs.rax.toNat =
      BitVec.ofNat 32 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!) := by
    rw [← UInt64.toNat_toBitVec, hrax, ofNat32_of64]
  simp only [e8, ea, u_jge _ _ (show Rw.degree i < 2147483648 by omega)
    (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! < 2147483648 by omega)]
  by_cases hge : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ≤ Rw.degree i
  · simp only [decide_eq_true hge, ite_true]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    exact eventually_weaken _ _ _ _ (fun st h => fin_of t ra G sg L c cl pl psr lab Z nde nv lens vv dv
      ev b cap cap1 Rw hM (by rw [hr, if_neg (by omega)]) h)
      (exit1_spec t _ ra vs hsl.sl.sv _ hR.rsp hR.df hm1)
  · simp only [decide_eq_false hge, Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    exact eventually_weaken _ _ _ _ (fun st h => fin_of t ra G sg L c cl pl psr lab Z nde nv lens vv dv
      ev b cap cap1 Rw hM (by rw [hr, if_pos (by omega)]) h)
      (exitm_spec t _ ra vs hsl.sl.sv _ hR.rsp hR.df hm1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 198 (degrees differ): `vmark1_val = cx` if `dl`, `*samerows = i`, `jge` to
`return 1` (184), else `return -1` (208). -/
theorem deg_exit (i sv : Nat) (vs : Nat → Int) (w mk : Nat → Int) (v0 x0 : Int) (s : MachineData)
    (hR : TR t L cl pl n s) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (if i = 0 then 0 else 1))
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!))
    (hsl : SlR t L cl psr n cap vs) (h4 : hi4 (vs 4) = Int.toBytes 4 (i : Int)) (hM : MkOk cap sv mk)
    (hv0 : i = 0 → v0 = sv) (hi : i < n) (hn : n < 2 ^ 30)
    (hdeg : Rw.degree i ≠ (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!)
    (hdl : Rw.degree i ≤ n) (hgl : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ≤ n)
    (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)) :
    Eventually (step1 chunk054.toExecutable)
      (TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw)
      ⟨s, chunk054.toExecutable.addrOf 198⟩ := by
  have hr := scan_first hS hi hpre (NautyVerified.Proofs.Sparse.rowCode.eq_def .. ▸ by
    simp only [hdeg, ne_eq, not_false_eq_true, ↓reduceIte] :
    rowCode (.ofGraph G) Rw lab i = some (if Rw.degree i < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! then -1 else 1))
  replace hr : Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab =
      (if Rw.degree i < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! then -1 else 1, i) := hr
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  by_cases hi0 : i = 0
  · have hz : (vt == BitVec.zero 8) = true := by
      simp (config := { zetaDelta := true }) only [hrdx, hi0, ↓reduceIte, BitVec.and_self]; rfl
    clear_value vt
    simp (config := { zetaDelta := true }) only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    rw [hv0 hi0] at hmem
    exact deg_tail t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv vs w mk x0 _
      ⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩ hr8 hrax hsl h4 hM hi hn hdl hgl hr hmem
  · have hz : (vt == BitVec.zero 8) = false := by
      simp (config := { zetaDelta := true }) only [hrdx, hi0, ↓reduceIte, BitVec.and_self]; rfl
    clear_value vt
    simp (config := { zetaDelta := true }) only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨F1, h1⟩ := st_load hmem
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h1 ?_
      simp only [address_size, rip_addr, c54a202]; decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    clear h1 F1
    generalize hd1 : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
        (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
          (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x0) b Z) := by
      rw [← hd1, store_eq (a' := vmark1ValA) (w := (sv : Int))
        (by simp only [address_size, rip_addr, c54a202]; decide)
        (by rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := hM.sv2; omega), toInt16 (by have := hM.sv2; omega)])]
      exact st_store hmem _
    clear hd1 hmem
    exact deg_tail t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i sv vs w mk x0 _
      ⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩ hr8 hrax hsl h4 hM hi hn hdl hgl hr hm1

/-- The registers at index 87 (degrees equal). -/
structure R87 (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (pw pm : BitVec 64)
    (i sv off deg goff : Nat) (s : MachineData) : Prop where
  rr : RR t L cl pl n pw pm i sv s
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 deg
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 goff
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 off

/-- Index 87: row `i`'s degrees agree. -/
def At87 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 87 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    R87 t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ MkOk cap sv mk ∧
    (i = 0 → v0 = sv) ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

theorem zx4 {v : Nat} (h : v < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) = BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem ld8 {v : Nat} (h : v < 2 ^ 63) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (v : Int))) = BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]

end TFinS
end Track4.Sp.Fn.TestcanlabSg
