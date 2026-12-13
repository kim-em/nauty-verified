import Track4.Sp.Fn.TestcanlabSgMark

/-!
# `testcanlab_sg`: the candidate pass (chunk 54, indices 104..127)

For each entry `v` of `g`'s row `lab[i]`, `k = work1[v]` (`= inverse[v]`): a marked `k` is
unmarked (`mk k := 0`), an unmarked one lowers `mina` (`cmovg`). The loop at 116 (`CandL j`)
follows `UnP` over the candidate prefix; at 128 (`At128`) the whole candidate row is done.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  sub_beq_zero ofNat32_of64 beq_zero_ofNat toInt16 cell_sub_beq ofNatW_of64)
open Track4.Sp.Fn.UpdatecanSg (store_eq u_jge toInt32_ofNat)
open NautyVerified.Proofs.Sparse (rowCode Scan stored candidate)

attribute [local instance] chunk054_layout

/-- `cmp %cx, (mem)`: the mark minus the stamp is zero iff they agree. -/
theorem cmp16m_beq {x : Int} {st : Nat} (h0 : 0 ≤ x) (h1 : x ≤ st) (h2 : st < 2 ^ 15) :
    (BitVec.ofInt 16 x - BitVec.ofNat 16 st == BitVec.zero 16) = decide (x = st) := by
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [BitVec.ofInt_natCast]
  have hy : y ≤ st := by omega
  by_cases h : y = st
  · subst h; simp
  · have hne : (BitVec.ofNat 16 y - BitVec.ofNat 16 st == BitVec.zero 16) = false := by
      rw [beq_eq_false_iff_ne]; intro he; apply h
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_sub] at this; omega
    rw [hne, eq_comm, decide_eq_false_iff_not]; omega

/-- `jg` / `cmovg` after `cmp b, a` (32-bit, both below `2^31`): taken iff `b < a`. -/
theorem u_jg (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    (!(BitVec.ofNat 32 a - BitVec.ofNat 32 b == BitVec.zero 32) &&
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ==
        ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
          (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt))) = decide (b < a) := by
  rw [u_jge a b ha hb, sub_beq_zero (by omega) (by omega)]
  by_cases h : a = b
  · subst h; simp
  · by_cases h' : b ≤ a
    · simp only [decide_eq_false h, decide_eq_true h', Bool.not_false, Bool.and_true]
      exact (decide_eq_true (by omega)).symm
    · simp only [decide_eq_false h', Bool.and_false]
      exact (decide_eq_false (by omega)).symm

/-- `work1` is `inverse lab` below `n`. -/
theorem winv_get {n : Nat} {lab : Array Nat} {w : Nat → Int} (hlab : LabOk n lab) (hw : WInv n lab w)
    (x : Nat) (hx : x < n) : w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int) := by
  have hinj := NautyVerified.Spec.surj_inj (n := n) (f := fun i => lab[i]!) hlab.small
    (fun v hv => by obtain ⟨j, hj, he⟩ := hlab.surj v hv; exact ⟨j, hj, he⟩)
  obtain ⟨j, hj, rfl⟩ := hlab.surj x hx
  rw [hw j hj, Hex.GraphIso.Nauty.Sparse.inverse_get hlab.size hinj hj (hlab.small j hj)]

section CandS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- Index 116: entry `j` of `g`'s row `lab[i]` to test. -/
def CandL (x0 : Int) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 116 ∧
  ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int) (mina : Nat),
    RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 mina ∧
    st.data.regs.rax.toBitVec = cellAddr 4 L.e (G.offsets[lab[i]!]! + j) ∧
    st.data.regs.r10.toBitVec = cellAddr 4 L.e (G.offsets[lab[i]!]! + Rw.degree i) ∧ j < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    UnP n cap (fun k => decide (k ∈ stored Rw i)) mk sv
      ((List.range' G.offsets[lab[i]!]! j).map
        (fun j => (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]!))
      mina ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    WInv n lab w ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

/-- Index 128: both passes of row `i` done (`mina` in `r9`). -/
def At128 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 128 ∧
  ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int) (mina : Nat),
    RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 mina ∧ 0 < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    UnP n cap (fun k => decide (k ∈ stored Rw i)) mk sv (candidate (.ofGraph G) lab i) mina ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    WInv n lab w ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 104..108: set up the candidate loop (`mina = n`). -/
theorem c104_spec (i : Nat) (x0 : Int) (hn : n < 2 ^ 30) (hlab : LabOk n lab)
    (hgoff : G.offsets[lab[i]!]! < 2 ^ 40) (s : MachineData)
    (h : At104 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 104⟩) :
    Eventually (step1 chunk054.toExecutable)
      (CandL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i 0)
      ⟨s, chunk054.toExecutable.addrOf 104⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hr9, hd0, hsl, h4, hs1, hs2, hmk, hi, hde, hw, hpre, hmem⟩ := h
  replace hw : WInv n lab w := hw
  have hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) := hR.r8
  have hr14 : s.regs.r14.toBitVec = L.e := hR.tr.r14
  have hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n := hR.tr.r12
  have hv := hR.tr
  have hdl : Rw.degree i ≤ n := hde ▸ IsautomSg.deg_le G (hlab.small i hi)
  sym =>
  kstep 5
  tactic =>
  refine .done _ ⟨rfl, vs, sv, w, mk, v0, n, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩,
    hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, ?_, ?_, ?_, hd0, hsl, h4, hs1, hs2,
    unP_nil hmk, hi, hde, hw, hpre, hmem⟩
  · show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toNat) = _
    rw [← UInt64.toNat_toBitVec, hr12, ofNat32_of64]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · taddr
    rw [hr14, hr9, mulc, Nat.add_zero]
  · taddr
    simp only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hr14, hr9, hr8, ← BitVec.ofNat_add, mulc, Nat.add_comm (Rw.degree i)]

theorem cmov_val {k mina : Nat} (hk : k < 2 ^ 32) (hm : mina < 2 ^ 32) :
    BitVec.setWidth 64 (if decide (k < mina) = true then BitVec.ofNat 32 k else BitVec.ofNat 32 mina) =
      BitVec.ofNat 64 (if k < mina then k else mina) := by
  by_cases h : k < mina
  · simp only [h, decide_true, ite_true]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 116: test entry `j` of `g`'s row `lab[i]`. -/
theorem cand_step (i j : Nat) (x0 : Int) (Q : MachineState → Prop) (hcap : n ≤ cap) (hcap1 : n ≤ cap1)
    (hn : n < 2 ^ 30) (hlab : LabOk n lab) (hgoff : G.offsets[lab[i]!]! < 2 ^ 40)
    (KC : j + 1 < Rw.degree i → ∀ st,
      CandL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i (j + 1) st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (K128 : ∀ st, At128 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : CandL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i j
      ⟨s, chunk054.toExecutable.addrOf 116⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 116⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, mina, hR, hr9, hrax, hr10, hj, hsl, h4, hs1, hs2, hU, hi, hde, hw,
    hpre, hmem⟩ := h
  have hrbx : s.regs.rbx.toBitVec = BitVec.ofInt 64 (b .work1) := hR.rbx
  have hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) := hR.rdi
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv := hR.rcx
  have hv := hR.tr
  have hli := hlab.small i hi
  have hdl : Rw.degree i ≤ n := hde ▸ IsautomSg.deg_le G hli
  have hop := IsautomSg.off_deg G hli
  have hle := G.offset_le (show lab[i]! + 1 ≤ n by omega)
  have hk : G.offsets[lab[i]!]! + j < G.neighbors.size := by omega
  have hvn := IsautomSg.nbr_lt G hk
  have hmn := unmark_snd_le (M0 := fun k => decide (k ∈ stored Rw i)) (n := n)
    ((List.range' G.offsets[lab[i]!]! j).map
      (fun j => (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]!))
  rw [← hU.2.1] at hmn
  have hkn := Hex.GraphIso.Nauty.Sparse.inverse_lt hlab.size (show 0 < n by omega)
    ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[lab[i]!]! + j))
  have hwk := winv_get hlab hw _ hvn
  have hb := hU.2.2 ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[lab[i]!]! + j)]!) (by omega)
  have hU' := fun hk' hm => range'_map_succ (fun j => (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]!)
    G.offsets[lab[i]!]! j ▸ unP_marked hU (by exact_mod_cast hs1) hk' hm
  have hV' := fun hk' hm => range'_map_succ (fun j => (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j]!)
    G.offsets[lab[i]!]! j ▸ unP_unmarked hU hk' hm
  clear hU
  obtain ⟨F1, h1⟩ := ge_load hmem hk
  generalize (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[lab[i]!]! + j)]! = k at hkn hwk hU' hV' hb
  generalize (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[lab[i]!]! + j) = v at hvn hwk h1
  obtain ⟨F2, h2⟩ := w_load hmem (i := v) (by omega)
  rw [hwk] at h2
  obtain ⟨F3, h3⟩ := mk_load hmem (i := k) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrax]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show v < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hrbx, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show k < 2 ^ 31 by omega)]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 16) = decide (mk k = sv) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofInt_ofBytes_toBytes 16 2 rfl]
    rw [← UInt64.toNat_toBitVec, hrcx, ofNatW_of64 16 (by omega)]
    exact cmp16m_beq hb.1 hb.2 (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hm : mk k = sv
  · simp only [hm, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 2
    kstep 1
    case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrdi, mulc])
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hV : Mem.storeInt _ _ _ _ = dm
    have hm' := mk_store' G sg L c cl pl lab Z nde nv lens vv dv ev b cap hmem (k := k) (by omega) hV
      (by taddr; rw [hrdi, mulc]) (v' := 0) (by simp (config := { zetaDelta := true }))
    clear hV h1 F1 h2 F2 h3 F3 hmem
    sym =>
    kstep 1
    tactic =>
    rename_i va _ vc _
    have hva : va = cellAddr 4 L.e (G.offsets[lab[i]!]! + j + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hrax]; simp only [cellAddr]; bv_omega
    clear_value va
    subst hva
    have hz2 : (vc == BitVec.zero 64) = decide (4 * (G.offsets[lab[i]!]! + j + 1) =
        4 * (G.offsets[lab[i]!]! + Rw.degree i)) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hr10]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
    clear_value vc
    simp (config := { zetaDelta := true }) only [hz2]
    by_cases hj1 : j + 1 = Rw.degree i
    · have hd : decide (4 * (G.offsets[lab[i]!]! + j + 1) =
          4 * (G.offsets[lab[i]!]! + Rw.degree i)) = true := by
        simp only [decide_eq_true_eq]; omega
      simp only [hd, Bool.not_true]
      sym =>
      kstep 1
      tactic =>
      simp only [Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      tactic =>
      exact K128 _ ⟨rfl, vs, sv, w, _, v0, mina,
        ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, hr9, by omega, hsl, h4, hs1, hs2,
        by rw [candidate_eq, ← hde, ← hj1]; exact hU' hkn hm, hi, hde, hw, hpre, hm'⟩
    · have hd : decide (4 * (G.offsets[lab[i]!]! + j + 1) =
          4 * (G.offsets[lab[i]!]! + Rw.degree i)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hd, Bool.not_false]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_true]
      sym =>
      kstep 0
      tactic =>
      exact KC (by omega) _ ⟨rfl, vs, sv, w, _, v0, mina,
        ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, hr9, rfl, hr10, by omega, hsl, h4,
        hs1, hs2, hU' hkn hm, hi, hde, hw, hpre, hm'⟩
  · simp only [hm, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    kstep 2
    tactic =>
    rename_i vt2 _
    have e9' : BitVec.ofNat 32 s.regs.r9.toBitVec.toNat = BitVec.ofNat 32 mina := by
      rw [hr9, ofNat32_of64]
    have e9 : BitVec.ofNat 32 s.regs.r9.toNat = BitVec.ofNat 32 mina := by
      rw [← UInt64.toNat_toBitVec, hr9, ofNat32_of64]
    have hvt2 : vt2 = BitVec.ofNat 32 mina - BitVec.ofNat 32 k := by
      simp (config := { zetaDelta := true }) only [hr9, ofNat32_toNat, ofNat32_of64,
        UInt64.toNat_ofBitVec, BitVec.setWidth_eq, Nat.shiftRight_zero, ofNat_toNat_bv]
      exact congrArg (· - BitVec.ofNat 32 k) e9'
    clear_value vt2
    subst hvt2
    sym =>
    kstep 1
    tactic =>
    simp only [Nat.shiftRight_zero, ofNat_toNat_bv, UInt64.toNat_ofBitVec, ofNat32_of64, e9, e9',
      u_jg mina k (by omega) (by omega), cmov_val (show k < 2 ^ 32 by omega) (show mina < 2 ^ 32 by omega)]
    sym =>
    kstep 1
    kstep 1
    tactic =>
    rename_i va _ vc _
    have hva : va = cellAddr 4 L.e (G.offsets[lab[i]!]! + j + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hrax]; simp only [cellAddr]; bv_omega
    clear_value va
    subst hva
    have hz2 : (vc == BitVec.zero 64) = decide (4 * (G.offsets[lab[i]!]! + j + 1) =
        4 * (G.offsets[lab[i]!]! + Rw.degree i)) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hr10]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
    clear_value vc
    simp (config := { zetaDelta := true }) only [hz2]
    by_cases hj1 : j + 1 = Rw.degree i
    · have hd : decide (4 * (G.offsets[lab[i]!]! + j + 1) =
          4 * (G.offsets[lab[i]!]! + Rw.degree i)) = true := by
        simp only [decide_eq_true_eq]; omega
      simp only [hd]
      sym =>
      kstep 1
      tactic =>
      simp only [ite_true]
      sym =>
      kstep 0
      tactic =>
      exact K128 _ ⟨rfl, vs, sv, w, mk, v0, if k < mina then k else mina,
        ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩,
        (by simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
          UInt64.toNat_ofBitVec, ofNat32_of64, e9, e9', u_jg mina k (by omega) (by omega),
          cmov_val (show k < 2 ^ 32 by omega) (show mina < 2 ^ 32 by omega)]), by omega, hsl, h4, hs1, hs2,
        by rw [candidate_eq, ← hde, ← hj1]; exact hV' hkn hm, hi, hde, hw, hpre, hmem⟩
    · have hd : decide (4 * (G.offsets[lab[i]!]! + j + 1) =
          4 * (G.offsets[lab[i]!]! + Rw.degree i)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [hd]
      sym =>
      kstep 1
      tactic =>
      simp only [Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      tactic =>
      exact KC (by omega) _ ⟨rfl, vs, sv, w, mk, v0, if k < mina then k else mina,
        ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩,
        (by simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
          UInt64.toNat_ofBitVec, ofNat32_of64, e9, e9', u_jg mina k (by omega) (by omega),
          cmov_val (show k < 2 ^ 32 by omega) (show mina < 2 ^ 32 by omega)]), rfl, hr10, by omega, hsl, h4, hs1, hs2, hV' hkn hm, hi, hde, hw, hpre, hmem⟩

end CandS
end Track4.Sp.Fn.TestcanlabSg
