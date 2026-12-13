import Track4.Sp.Fn.TestcanlabSgCand

/-!
# `testcanlab_sg`: the row's outcome (chunk 54, indices 128..130 and 167..185)

`cmp %r12d, %r9d` / `jne`: `mina = n` means no outcome (`At131`, `row_none`). Otherwise
`vmark1_val = cx`, `*samerows = i`, and the final pass over stored row `i` (`FinL j`, loop
at 174): a stored entry still marked and below `mina` returns `-1` (`row_lt`), else after the
row `1` (`row_gt`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  sub_beq_zero ofNat32_of64 beq_zero_ofNat toInt16 ofNatW_of64)
open Track4.Sp.Fn.UpdatecanSg (store_eq u_jge toInt32_ofNat)
open NautyVerified.Proofs.Sparse (rowCode Scan stored candidate)

attribute [local instance] chunk054_layout

set_option maxRecDepth 100000 in
theorem c54a171 : chunk054.toExecutable.addrOf 171 = 0x409f0f := by decide

/-- `jb` after `cmp b, a` (64-bit): the borrow. -/
theorem cf_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).unsigned !=
      (BitVec.ofNat 64 a).unsigned - (BitVec.ofNat 64 b).unsigned) = decide (a < b) := by
  by_cases h : a < b
  · simp only [h, decide_true, bne_iff_ne, ne_eq, BitVec.unsigned, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega
  · simp only [h, decide_false, bne_eq_false_iff_eq, BitVec.unsigned, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega

section FinS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- Index 167: as `At128`, `mina ≠ n`. -/
def At167 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 167 ∧
  ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int) (mina : Nat),
    RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 mina ∧ 0 < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    UnP n cap (fun k => decide (k ∈ stored Rw i)) mk sv (candidate (.ofGraph G) lab i) mina ∧
    mina ≠ n ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

/-- Index 174: entry `j` of stored row `i` in the final pass. -/
def FinL (i j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 174 ∧
  ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (mina : Nat),
    TR t L cl pl n st.data ∧ st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rcx.toBitVec = BitVec.ofNat 64 sv ∧
    st.data.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 mina ∧
    st.data.regs.r11.toBitVec = cellAddr 4 cl.e Rw.offsets[i]! ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 j ∧ j < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    UnP n cap (fun k => decide (k ∈ stored Rw i)) mk sv (candidate (.ofGraph G) lab i) mina ∧
    mina ≠ n ∧
    (∀ j' < j, mk Rw.neighbors[Rw.offsets[i]! + j']! = sv → mina ≤ Rw.neighbors[Rw.offsets[i]! + j']!) ∧
    i < n ∧ Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int))
        (cell 4 psr (i : Int)) b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 128..130: `mina = n` (no outcome, `At131`) or the final pass (`At167`). -/
theorem c128_spec (i : Nat) (x0 : Int) (Q : MachineState → Prop) (hn : n < 2 ^ 30)
    (K131 : ∀ st, At131 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (K167 : ∀ st, At167 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : At128 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 128⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 128⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, mina, hR, hr9, hd0, hsl, h4, hs1, hs2, hU, hi, hde, hw, hpre,
    hmem⟩ := h
  have hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n := hR.tr.r12
  replace hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 mina := hr9
  have hv := hR.tr
  have hmn : mina ≤ n := hU.2.1 ▸ unmark_snd_le _
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 mina - BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hr9, hr12, ofNat32_toNat, ofNat32_of64,
      UInt64.toNat_ofBitVec, BitVec.setWidth_eq, Nat.shiftRight_zero, ofNat_toNat_bv]
  have hz : (vt == BitVec.zero 32) = decide (mina = n) := by
    rw [hvt]; exact sub_beq_zero (by omega) (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hm : mina = n
  · simp only [hm, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    refine K131 _ ⟨rfl, vs, sv, w, mk, v0, ⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx,
      hR.rdi, hR.rbp, hR.rcx, hsl, ⟨hs1, hs2, fun x hx => hU.2.2 x hx⟩, hi, hw, fun i' hi' => ?_, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | hi'
    · exact hpre i' hi'
    · subst hi'; exact row_none hde hU hm
  · simp only [hm, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact K167 _ ⟨rfl, vs, sv, w, mk, v0, mina, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩,
      hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, hr9, hd0, hsl, h4, hs1, hs2, hU, hm, hi, hde,
      hpre, hmem⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 167..173: `vmark1_val = cx`, `*samerows = i`, `j = 0`. -/
theorem f167_spec (i : Nat) (x0 : Int) (hn : n < 2 ^ 30) (s : MachineData)
    (h : At167 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 167⟩) :
    Eventually (step1 chunk054.toExecutable)
      (FinL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i 0)
      ⟨s, chunk054.toExecutable.addrOf 167⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, mina, hR, hr9, hd0, hsl, h4, hs1, hs2, hU, hm, hi, hde, hpre,
    hmem⟩ := h
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152 := hR.tr.rsp
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv := hR.rcx
  have hv := hR.tr
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F2, h2⟩ := slot_hi4 hmem (i := 4) (by omega) h4
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1 h2 F2
  obtain ⟨F3, h3⟩ := st_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c54a171]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr x0) b Z) := by
    rw [← hd1, store_eq (a' := vmark1ValA) (w := (sv : Int))
      (by simp only [address_size, rip_addr, c54a171]; decide)
      (by rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), toInt16 (by omega)])]
    exact st_store hmem _
  clear hd1 hmem
  obtain ⟨F4, h4'⟩ : ∃ F, dm1 =⋆ Eq ((Int.toBytes 4 x0).At psr) ⋆ F := by
    unfold BodyMem TX at hm1; simp only [sep_comm_l _ (cell 4 psr x0) _] at hm1
    exact ⟨_, rest_load hm1⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4' (by
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofInt_ofBytes_toBytes 64 8 rfl, hsl.sl.s11, BitVec.ofInt_toInt,
        ofNat_toNat_bv, ofInt_zero64])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h4' F4
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int)) (cell 4 psr (i : Int)) b Z) := by
    rw [← hd2, store_eq (a' := psr) (w := (i : Int)) ?_ ?_]
    · exact ps_store hm1 _
    · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
        ofInt_disp_zero, BitVec.add_zero, ofInt_ofBytes_toBytes 64 8 rfl, hsl.sl.s11, BitVec.ofInt_toInt,
        ofNat_toNat_bv, ofInt_zero64]
    · rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, ofNat_toNat_bv]
      have e : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e]; exact toInt32_ofNat (by omega)
  clear hd2 hm1
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, vs, sv, w, mk, mina, ⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rdi,
    hrcx, hR.r8, hr9, hR.r11, ?_, hd0, hsl, hs1, hs2, hU, hm, fun _ h => absurd h (Nat.not_lt_zero _),
    hi, hde, hpre, hm2⟩
  simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 180..185: `j += 1`; `jb` back to 174, else `return 1` (`row_gt`). -/
theorem fin_tail (i j sv mina : Nat) (vs : Nat → Int) (w mk : Nat → Int) (Q : MachineState → Prop)
    (hCR : CanonRowsI Rw n vv dv ev) (hn : n < 2 ^ 30)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (KF : j + 1 < Rw.degree i → ∀ st,
      FinL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i (j + 1) st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData) (hT : TR t L cl pl n s)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1))
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i))
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 mina)
    (hr11 : s.regs.r11.toBitVec = cellAddr 4 cl.e Rw.offsets[i]!)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j) (hj : j < Rw.degree i)
    (hsl : SlR t L cl psr n cap vs) (hs1 : 1 ≤ sv) (hs2 : sv ≤ 32000)
    (hU : UnP n cap (fun k => decide (k ∈ stored Rw i)) mk sv (candidate (.ofGraph G) lab i) mina)
    (hm : mina ≠ n)
    (hnone : ∀ j' < j + 1, mk Rw.neighbors[Rw.offsets[i]! + j']! = sv →
      mina ≤ Rw.neighbors[Rw.offsets[i]! + j']!)
    (hi : i < n) (hde : Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]!)
    (hpre : ∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (sv : Int))
        (cell 4 psr (i : Int)) b Z)) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 180⟩ := by
  have hdl : Rw.degree i ≤ n := hCR.deg i hi
  sym =>
  kstep 2
  kstep 1
  tactic =>
  rename_i va _ vt _
  have hva : va = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrax, ← BitVec.ofNat_add, Nat.add_comm]
  clear_value va
  subst hva
  have hvt : vt = BitVec.ofNat 64 (j + 1) - BitVec.ofNat 64 (Rw.degree i) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hr8]
  clear_value vt
  subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [Nat.shiftRight_zero, ofNat_toNat_bv, hr8,
    cf_ofNat (j + 1) (Rw.degree i) (by omega) (by omega)]
  by_cases hj1 : j + 1 < Rw.degree i
  · simp only [decide_eq_true hj1, ite_true]
    sym =>
    kstep 0
    tactic =>
    exact KF hj1 _ ⟨rfl, vs, sv, w, mk, mina, ⟨hT.df, hT.rsp, hT.r12, hT.r13, hT.r14, hT.r15⟩, hrdi,
      hrcx, hr8, hr9, hr11, rfl, hj1, hsl, hs1, hs2, hU, hm, hnone, hi, hde, hpre, hmem⟩
  · simp only [decide_eq_false hj1, Bool.false_eq_true, ite_false]
    have hin := row_in hCR hi
    have hr := scan_first hS hi hpre (row_gt hde hU hm (fun e h1 h2 => hCR.small e (by
        change e < Rw.offsets[i]! + Rw.degree i at h2; omega))
      (fun e h1 h2 hmk => by
        change e < Rw.offsets[i]! + Rw.degree i at h2
        have := hnone (e - Rw.offsets[i]!) (by omega)
        rw [show Rw.offsets[i]! + (e - Rw.offsets[i]!) = e by omega] at this
        exact this hmk))
    sym =>
    kstep 0
    kstep 1
    tactic =>
    exact eventually_weaken _ _ _ _ (fun st h => hQ _ (fin_of t ra G sg L c cl pl psr lab Z nde nv lens
      vv dv ev b cap cap1 Rw ⟨hs1, hs2, hU.2.2⟩ hr h))
      (exit1_spec t _ ra vs hsl.sl.sv _ hT.rsp hT.df hmem)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 174: entry `j` of stored row `i`; still marked and below `mina`: `return -1`. -/
theorem fin_step (i j : Nat) (Q : MachineState → Prop) (hcap : n ≤ cap)
    (hCR : CanonRowsI Rw n vv dv ev) (hsz : Rw.neighbors.size = G.neighbors.size) (hn : n < 2 ^ 30)
    (hoff : Rw.offsets[i]! < 2 ^ 40)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st)
    (KF : j + 1 < Rw.degree i → ∀ st,
      FinL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i (j + 1) st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : FinL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j
      ⟨s, chunk054.toExecutable.addrOf 174⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 174⟩ := by
  obtain ⟨-, vs, sv, w, mk, mina, hT, hrdi, hrcx, hr8, hr9, hr11, hrax, hj, hsl, hs1, hs2, hU, hm,
    hnone, hi, hde, hpre, hmem⟩ := h
  replace hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 mina := hr9
  replace hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) := hrdi
  replace hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv := hrcx
  replace hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) := hr8
  replace hr11 : s.regs.r11.toBitVec = cellAddr 4 cl.e Rw.offsets[i]! := hr11
  replace hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j := hrax
  have hin := row_in hCR hi
  have hbl := hCR.base_le
  have hdl : Rw.degree i ≤ n := hCR.deg i hi
  have hk : Rw.offsets[i]! + j < baseRows Rw n := by omega
  have hev := hCR.e _ hk
  have hsm := hCR.small _ hk
  have hmn : mina ≤ n := hU.2.1 ▸ unmark_snd_le _
  have hb := hU.2.2 Rw.neighbors[Rw.offsets[i]! + j]! (by omega)
  obtain ⟨F1, h1⟩ := ce_load hmem (j := Rw.offsets[i]! + j) (by omega)
  rw [hev] at h1
  obtain ⟨F3, h3⟩ := mk_load hmem (i := Rw.neighbors[Rw.offsets[i]! + j]!) (by omega)
  generalize he : Rw.neighbors[Rw.offsets[i]! + j]! = e at h1 h3 hsm hb
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq h1 (by taddr; rw [hr11, hrax, mulc]; simp only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show e < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 16) = decide (mk e = sv) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofInt_ofBytes_toBytes 16 2 rfl]
    rw [← UInt64.toNat_toBitVec, hrcx, ofNatW_of64 16 (by omega)]
    exact cmp16m_beq hb.1 hb.2 (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  clear h1 F1 h3 F3
  by_cases hmk : mk e = sv
  · simp only [hmk, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 1
    tactic =>
    rename_i vt2 _
    have e9' : BitVec.ofNat 32 s.regs.r9.toBitVec.toNat = BitVec.ofNat 32 mina := by
      rw [hr9, ofNat32_of64]
    have e9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 mina := by
      rw [← UInt64.toNat_toBitVec, hr9, ofNat32_of64]
    have hvt2 : vt2 = BitVec.ofNat 32 mina - BitVec.ofNat 32 e := by
      simp (config := { zetaDelta := true }) only [hr9, ofNat32_toNat, ofNat32_of64,
        UInt64.toNat_ofBitVec, BitVec.setWidth_eq, Nat.shiftRight_zero, ofNat_toNat_bv]
    clear_value vt2
    subst hvt2
    sym =>
    kstep 1
    tactic =>
    simp only [Nat.shiftRight_zero, ofNat_toNat_bv, UInt64.toNat_ofBitVec, ofNat32_of64, e9, e9',
      u_jg mina e (by omega) (by omega)]
    by_cases hlt : e < mina
    · simp only [decide_eq_true hlt, ite_true]
      have hr := scan_first hS hi hpre (row_lt hde hU hm (e := Rw.offsets[i]! + j)
        ⟨by omega, by change _ < Rw.offsets[i]! + Rw.degree i; omega⟩ (he ▸ hsm) (he ▸ hmk) (he ▸ hlt))
      sym =>
      kstep 0
      kstep 1
      tactic =>
      exact eventually_weaken _ _ _ _ (fun st h => hQ _ (fin_of t ra G sg L c cl pl psr lab Z nde nv lens
        vv dv ev b cap cap1 Rw ⟨hs1, hs2, hU.2.2⟩ hr h))
        (exitm_spec t _ ra vs hsl.sl.sv _ hT.rsp hT.df hmem)
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      tactic =>
      exact fin_tail t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j sv mina vs w mk
        Q hCR hn hS hQ KF _ ⟨hT.df, hT.rsp, hT.r12, hT.r13, hT.r14, hT.r15⟩ hrdi hrcx hr8 hr9 hr11 hrax hj
        hsl hs1 hs2 hU hm (fun j' hj' hmk' => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
          · exact hnone j' hj' hmk'
          · subst hj'; rw [he]; omega) hi hde hpre hmem
  · simp only [hmk, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact fin_tail t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j sv mina vs w mk
      Q hCR hn hS hQ KF _ ⟨hT.df, hT.rsp, hT.r12, hT.r13, hT.r14, hT.r15⟩ hrdi hrcx hr8 hr9 hr11 hrax hj
      hsl hs1 hs2 hU hm (fun j' hj' hmk' => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | hj'
        · exact hnone j' hj' hmk'
        · subst hj'; rw [he] at hmk'; exact absurd hmk' hmk) hi hde hpre hmem

/-- The final pass. -/
theorem fin_loop (i : Nat) (Q : MachineState → Prop) (hcap : n ≤ cap)
    (hCR : CanonRowsI Rw n vv dv ev) (hsz : Rw.neighbors.size = G.neighbors.size) (hn : n < 2 ^ 30)
    (hoff : Rw.offsets[i]! < 2 ^ 40)
    (hS : Scan n (rowCode (.ofGraph G) Rw lab) (Hex.GraphIso.Nauty.Sparse.testcanlab (.ofGraph G) Rw lab))
    (hQ : ∀ st, TFin t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw st → Q st) :
    ∀ k j st, Rw.degree i - j = k →
      FinL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j st →
      Eventually (step1 chunk054.toExecutable) Q st := by
  intro k
  induction k with
  | zero =>
    intro j st hk h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := h
    omega
  | succ k ih =>
    intro j ⟨d, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact fin_step t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j Q hcap hCR hsz
      hn hoff hS hQ (fun _ st h' => ih (j + 1) st (by omega) h') d h

/-- The candidate loop. -/
theorem cand_loop (i : Nat) (x0 : Int) (Q : MachineState → Prop) (hcap : n ≤ cap) (hcap1 : n ≤ cap1)
    (hn : n < 2 ^ 30) (hlab : LabOk n lab) (hgoff : G.offsets[lab[i]!]! < 2 ^ 40)
    (K128 : ∀ st, At128 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st) :
    ∀ k j st, Rw.degree i - j = k →
      CandL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i j st →
      Eventually (step1 chunk054.toExecutable) Q st := by
  intro k
  induction k with
  | zero =>
    intro j st hk h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := h
    omega
  | succ k ih =>
    intro j ⟨d, pc⟩ hk h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact cand_step t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j x0 Q hcap hcap1
      hn hlab hgoff (fun _ st h' => ih (j + 1) st (by omega) h') K128 d h

end FinS
end Track4.Sp.Fn.TestcanlabSg
