import Track4.Sp.Fn.UpdatecanSgDisp

/-!
# `updatecan_sg`: the rows (chunk 48, indices 68..136)

`row_spec` (index 68): row `i = sr + j` gets `c->v[i] = k`, `c->d[i] = degree lab[i]` and the
relabelled neighbours `work1[g->e[g->v[lab i] + jj]]`. The weighted copy (indices 79..99) is
not reached: `r12 = g->w = 0` (`SgAt`: the cell at `sg + 40` is `0`), so the `je` at index 78 is
always taken.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC rest_load rest_store sep_conv
  slot_load slot_store sep_at_eq storeInt_congr ptr_bv sx4 mulc sub64_beq_zero beq_zero_ofNat)

attribute [local instance] chunk048_layout

/-- `jg` after `cmp c, a` (32-bit, both below `2^31`): `c < a`. -/
theorem u_jg (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    (!(BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) &&
      (BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb == ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
        (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt)) = decide (c < a) := by
  have h1 := u_jle a c ha hc
  revert h1
  cases (BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb <;>
    cases ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt) <;>
    cases (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) <;>
    intro h1 <;> simp at h1 ⊢ <;> omega

section Rows
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (Z : Mem 64 → Prop) (lens : Nat → Int) (vs : Nat → Int) (b : NausparseF → Int)
  (cap : Nat) (w : Nat → Int) (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int)

theorem off_le {x : Nat} (hx : x < n) :
    G.offsets[x]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree x ≤ G.neighbors.size := by
  have h1 := G.offset_mono (show x ≤ x + 1 by omega) (by omega : x + 1 ≤ n)
  have h2 := G.offset_mono (show x + 1 ≤ n by omega) (Nat.le_refl n)
  rw [Hex.SparseGraph.offset_last] at h2
  show G.offsets[x]! + (G.offsets[x + 1]! - G.offsets[x]!) ≤ _
  omega

/-- Inside row `sr + j` after `c->v[i]`, `c->d[i]` and the loads of `g->d`, `g->v` (index 120). -/
def H120 (j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 120 ∧ ∃ vv dv ev,
    RR t pl n cl (BitVec.ofInt 64 (b .work1)) (sr + j) (SS G lab sr Rw j) st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (DG G lab sr j) ∧
    st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (G.offsets[lab[sr + j]!]!) ∧
    RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev ∧ vv (sr + j) = SS G lab sr Rw j ∧
    dv (sr + j) = DG G lab sr j ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 68: `c->v[i] = k`, `c->d[i] = g->d[lab[i]]`, `rsi = g->v[lab[i]]`; the `je` at 78
(`g->w == NULL`) is taken. -/
theorem head_spec (Q : MachineState → Prop) (j : Nat) (s : MachineData) (hj : sr + j < n)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab)
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (hsl : SlOk t L cl vs)
    (h : RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j
      ⟨s, chunk048.toExecutable.addrOf 68⟩)
    (K : ∀ st, H120 t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 68⟩ := by
  obtain ⟨-, vv, dv, ev, hR, hI, hmem⟩ := h
  have hli := hlab.small (sr + j) hj
  have hSj : SS G lab sr Rw j ≤ SS G lab sr Rw (n - sr) := ss_mono G lab sr Rw (by omega)
  have hdg := IsautomSg.deg_le G hli
  have hof := off_le G hli
  obtain ⟨F1, h1⟩ := lab_load hmem (i := sr + j) hj
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 1) (by omega)
  rw [hsl.s1] at h2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by saddr; rw [hR.rbx, hR.r10, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (v := lab[sr + j]!) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  clear h1 h2 F1 F2
  obtain ⟨F3, h3⟩ := cv_load hmem (i := sr + j) hj
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by saddr; rw [hR.r13, hR.r10, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w
      (upd vv (sr + j) (SS G lab sr Rw j : Int)) dv ev := by
    rw [← hd1, store_eq (a' := cellAddr 8 cl.v (sr + j)) (w := (SS G lab sr Rw j : Int))
      (by saddr; rw [hR.r13, hR.r10, mulc]) (by rw [hR.r15]; exact toInt_ofNat64 (by omega))]
    exact cv_store hmem hj _
  clear hd1 hmem
  obtain ⟨F4, h4⟩ := slot_load hm1 (i := 0) (by omega)
  rw [hsl.s0] at h4
  obtain ⟨F5, h5⟩ := gd_load hm1 (i := lab[sr + j]!) hli
  obtain ⟨F6, h6⟩ := cd_load hm1 (i := sr + j) hj
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by saddr; rw [mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (v := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[sr + j]!) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by saddr; rw [hR.r14, hR.r10, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h4 h5 h6 F4 F5 F6
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w
      (upd vv (sr + j) (SS G lab sr Rw j : Int)) (upd dv (sr + j) (DG G lab sr j : Int)) ev := by
    rw [← hd2, store_eq (a' := cellAddr 4 cl.d (sr + j)) (w := (DG G lab sr j : Int))
      (by saddr; rw [hR.r14, hR.r10, mulc])
      (by simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[sr + j]! < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[sr + j]! < 2 ^ 64 by omega)]
          exact toInt32_ofNat (by omega))]
    exact cd_store hm1 hj _
  clear hd2 hm1
  obtain ⟨F7, h7⟩ := lab_load hm2 (i := sr + j) hj
  obtain ⟨F8, h8⟩ := gv_load hm2 (i := lab[sr + j]!) hli
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7 (by saddr; rw [hR.rbx, hR.r10, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (v := lab[sr + j]!) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h8 (by saddr; rw [mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  clear h7 h8 F7 F8
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 64) = true := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self]
    rw [show s.regs.r12.toBitVec = 0#64 from hR.r12]; rfl
  clear_value vt
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_true]
  sym =>
  kstep 0
  tactic =>
  exact K _ ⟨rfl, _, _, ev, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.rdi, hR.r10,
    hR.r15⟩, rfl, rfl, RowInv.vd_upd G lab sr Rw vv0 dv0 ev0 hI _ _, by simp [upd], by simp [upd], hm2⟩

/-- The copy loop's head (index 129) at entry `jj` of row `sr + j`. -/
def CopyAt (j jj : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 129 ∧ ∃ vv dv ev,
    RR t pl n cl (BitVec.ofInt 64 (b .work1)) (sr + j) (SS G lab sr Rw j) st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 (DG G lab sr j) ∧
    st.data.regs.r8.toBitVec = cellAddr 4 L.e (G.offsets[lab[sr + j]!]!) ∧
    st.data.regs.rsi.toBitVec = cellAddr 4 cl.e (SS G lab sr Rw j) ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 jj ∧
    RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev ∧ vv (sr + j) = SS G lab sr Rw j ∧
    dv (sr + j) = DG G lab sr j ∧ (∀ k < jj, ev (SS G lab sr Rw j + k) = NB G lab sr j k) ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

/-- Row `sr + j` written, `k` advanced (index 102). -/
def TailAt (j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 102 ∧ ∃ vv dv ev,
    RR t pl n cl (BitVec.ofInt 64 (b .work1)) (sr + j) (SS G lab sr Rw (j + 1)) st.data ∧
    RowInv G lab sr Rw vv0 dv0 ev0 (j + 1) vv dv ev ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 120: degree `0` skips to the tail; otherwise set up the copy loop. -/
theorem h120_spec (Q : MachineState → Prop) (j : Nat) (s : MachineData) (hj : sr + j < n)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab)
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (hsl : SlOk t L cl vs)
    (h : H120 t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j
      ⟨s, chunk048.toExecutable.addrOf 120⟩)
    (KC : ∀ st, 0 < DG G lab sr j →
      CopyAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j 0 st →
      Eventually (step1 chunk048.toExecutable) Q st)
    (KT : ∀ st, TailAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 120⟩ := by
  obtain ⟨-, vv, dv, ev, hR, hrdx, hrsi, hI, hv, hd, hmem⟩ := h
  have hli := hlab.small (sr + j) hj
  have hdg := IsautomSg.deg_le G hli
  have hof := off_le G hli
  have hrdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 (DG G lab sr j) := hrdx
  have hrsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 (G.offsets[lab[sr + j]!]!) := hrsi
  have hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (SS G lab sr Rw j) := hR.r15
  have hSj : SS G lab sr Rw j ≤ SS G lab sr Rw (n - sr) := ss_mono G lab sr Rw (by omega)
  clear hrdx hrsi
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  rw [hsl.s2] at h2; rw [hsl.s3] at h3
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 64) = decide (DG G lab sr j = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.and_self]
    rw [hrdx']; exact beq_zero_ofNat (by omega)
  clear_value vt
  simp only [hz]
  by_cases h0 : DG G lab sr j = 0
  · simp only [h0, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact KT _ ⟨rfl, vv, dv, ev, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.rdi,
      hR.r10, by
        show s.regs.r15.toBitVec = _
        rw [ss_succ]; simp only [DG] at h0 ⊢; rw [h0, Nat.add_zero]; exact hr15⟩,
      RowInv.succ G lab sr Rw vv0 dv0 ev0 hI hv hd (fun jj hjj => absurd hjj (by
        simp only [DG] at hjj h0; omega)), hmem⟩
  · simp only [h0, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hR.rsp]; try bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
    sym =>
    kstep 1
    tactic =>
    saddr
    rw [hrsi', mulc]
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq h3 (by saddr; rw [hR.rsp]; try bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
    sym =>
    kstep 1
    tactic =>
    saddr
    rw [hr15, mulc]
    sym =>
    kstep 2
    tactic =>
    refine KC _ (Nat.pos_of_ne_zero h0) ⟨rfl, vv, dv, ev, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.rdi,
      hR.r10, hR.r15⟩, hrdx', rfl, rfl, ?_, hI, hv, hd, fun k hk => absurd hk (Nat.not_lt_zero _),
      hmem⟩
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl

theorem cell_add (k : Nat) (a : BitVec 64) (x y : Nat) :
    cellAddr k a x + BitVec.ofNat 64 (y * k) = cellAddr k a (x + y) := by
  unfold cellAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_comm y]

theorem cell_add' (k : Nat) (a : BitVec 64) (x y : Nat) :
    cellAddr k a x + BitVec.ofNat 64 (k * y) = cellAddr k a (x + y) := by
  unfold cellAddr; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem val32 {v : Nat} (h : v < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
      (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int))))).toNat).toNat).toInt = v := by
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
  exact toInt32_ofNat h

/-- The copy loop done (index 100), `rax` = the degree. -/
def C100 (j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 100 ∧ ∃ vv dv ev,
    RR t pl n cl (BitVec.ofInt 64 (b .work1)) (sr + j) (SS G lab sr Rw j) st.data ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 (DG G lab sr j) ∧
    RowInv G lab sr Rw vv0 dv0 ev0 (j + 1) vv dv ev ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One entry of the copy loop: `c->e[k + jj] = work1[g->e[g->v[lab i] + jj]]`. -/
theorem copy_step (j jj : Nat) (s : MachineData) (hj : sr + j < n) (hjj : jj < DG G lab sr j)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab) (hcap : n ≤ cap)
    (hw : ∀ x < n, w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int))
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size)
    (h : CopyAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j jj
      ⟨s, chunk048.toExecutable.addrOf 129⟩) :
    Eventually (step1 chunk048.toExecutable)
      (fun st => (jj + 1 < DG G lab sr j ∧
          CopyAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j (jj + 1) st) ∨
        (jj + 1 = DG G lab sr j ∧ C100 t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st))
      ⟨s, chunk048.toExecutable.addrOf 129⟩ := by
  obtain ⟨-, vv, dv, ev, hR, hrdx, hr8, hrsi, hrax, hI, hv, hd, he, hmem⟩ := h
  have hli := hlab.small (sr + j) hj
  have hof := off_le G hli
  have hS1 : SS G lab sr Rw (j + 1) ≤ SS G lab sr Rw (n - sr) := ss_mono G lab sr Rw (by omega)
  rw [ss_succ] at hS1
  have hdj : jj < (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[sr + j]! := hjj
  have hidx : G.offsets[lab[sr + j]!]! + jj < G.neighbors.size := by omega
  have hnb := IsautomSg.nbr_lt G hidx
  have hrdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 (DG G lab sr j) := hrdx
  have hrax' : s.regs.rax.toBitVec = BitVec.ofNat 64 jj := hrax
  clear hrdx hrax
  obtain ⟨F1, h1⟩ := ge_load hmem hidx
  obtain ⟨F2, h2⟩ := w_load hmem (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[lab[sr + j]!]! + jj)) (by omega)
  rw [hw _ hnb] at h2
  have hNB := Hex.GraphIso.Nauty.Sparse.inverse_lt hlab.size (show 0 < n by omega)
    ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (G.offsets[lab[sr + j]!]! + jj))
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 (ev (SS G lab sr Rw j + jj))).At
      (cellAddr 4 cl.e (SS G lab sr Rw j + jj))) ⋆ F := by
    have hm' := hmem
    unfold RM UX at hm'
    simp only [sep_comm_l _ (CellsAt 4 cl.e ev G.neighbors.size) _] at hm'
    exact CellsAt.load (rest_load hm') (show SS G lab sr Rw j + jj < G.neighbors.size by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by
    saddr; rw [hr8, hrax', mulc]; first | exact (cell_add' _ _ _ _).symm | exact (cell_add _ _ _ _).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (v := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    (G.offsets[lab[sr + j]!]! + jj)) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hR.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by
    saddr; rw [hrsi, hrax', mulc]; first | exact (cell_add' _ _ _ _).symm | exact (cell_add _ _ _ _).symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 h3 F1 F2 F3
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv
      (upd ev (SS G lab sr Rw j + jj) (NB G lab sr j jj : Int)) := by
    rw [← hd1, store_eq (a' := cellAddr 4 cl.e (SS G lab sr Rw j + jj)) (w := (NB G lab sr j jj : Int))
      (by saddr; rw [hrsi, hrax', mulc]; first | exact cell_add' _ _ _ _ | exact cell_add _ _ _ _)
      (val32 (v := (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph
        G).neighbor (G.offsets[lab[sr + j]!]! + jj)]!) (by omega))]
    exact ce_store hmem (by simp only [SS, DG] at hS1 hfit hjj ⊢; omega) _
  clear hd1 hmem
  have hI' := RowInv.ev_upd G lab sr Rw vv0 dv0 ev0 hI (e := SS G lab sr Rw j + jj) (by omega)
    (NB G lab sr j jj : Int)
  have he' : ∀ k < jj + 1, upd ev (SS G lab sr Rw j + jj) (NB G lab sr j jj : Int)
      (SS G lab sr Rw j + k) = NB G lab sr j k := fun k hk => by
    by_cases hk' : k = jj
    · subst hk'; simp [upd]
    · simp only [upd, show SS G lab sr Rw j + k ≠ SS G lab sr Rw j + jj by omega, ite_false]
      exact he k (by omega)
  have hv' : vv (sr + j) = SS G lab sr Rw j := hv
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 64 (jj + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hrax', BitVec.ofNat_add, BitVec.add_comm]
  have hz : (v2 == BitVec.zero 64) = decide (jj + 1 = DG G lab sr j) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hrdx', hrax', BitVec.add_comm, ← BitVec.ofNat_add]
    exact sub64_beq_zero (by omega) (by omega)
  clear_value v2 v1
  subst hv1
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hc1 : jj + 1 = DG G lab sr j
  · simp only [decide_eq_true hc1, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inr ⟨hc1, rfl, vv, dv, _, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14,
      hR.rdi, hR.r10, hR.r15⟩, by simp only [DG] at hc1 ⊢; rw [← hc1],
      RowInv.succ G lab sr Rw vv0 dv0 ev0 hI' hv hd
      (fun k hk => he' k (by simp only [DG] at hk hc1; omega)), hm1⟩)
  · simp only [decide_eq_false hc1, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    exact .done _ (Or.inl ⟨by omega, rfl, vv, dv, _, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13,
      hR.r14, hR.rdi, hR.r10, hR.r15⟩, hrdx', hr8, hrsi, rfl, hI', hv, hd, he', hm1⟩)

/-- The copy loop from entry `jj` to its end. -/
theorem copy_loop (j : Nat) (hj : sr + j < n)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab) (hcap : n ≤ cap)
    (hw : ∀ x < n, w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int))
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (Q : MachineState → Prop)
    (K : ∀ st, C100 t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    ∀ d jj, jj + d = DG G lab sr j → jj < DG G lab sr j → ∀ s,
      CopyAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j jj
        ⟨s, chunk048.toExecutable.addrOf 129⟩ →
      Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 129⟩ := by
  intro d
  induction d with
  | zero => intro jj h1 h2; omega
  | succ d ih =>
    intro jj hd hjj s h
    refine eventually_trans _ _ _ _ (copy_step t ra G sg L c cl pl lab sr Z lens vs b cap w Rw
      vv0 dv0 ev0 j jj s hj hjj hn hnde hlab hcap hw hfit h) ?_
    rintro ⟨s', pc'⟩ (⟨hlt, hA⟩ | ⟨-, hD⟩)
    · have hpc : pc' = chunk048.toExecutable.addrOf 129 := hA.1
      subst hpc
      exact ih (jj + 1) (by omega) hlt s' hA
    · exact K _ hD

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 100: `k += degree`. -/
theorem c100_spec (Q : MachineState → Prop) (j : Nat) (s : MachineData) (hj : sr + j < n)
    (h : C100 t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j
      ⟨s, chunk048.toExecutable.addrOf 100⟩)
    (K : ∀ st, TailAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 100⟩ := by
  obtain ⟨-, vv, dv, ev, hR, hrax, hI, hmem⟩ := h
  have hrax' : s.regs.rax.toBitVec = BitVec.ofNat 64 (DG G lab sr j) := hrax
  have hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (SS G lab sr Rw j) := hR.r15
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 64 (SS G lab sr Rw (j + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrax', hr15, ss_succ, BitVec.ofNat_add]; exact BitVec.add_comm _ _
  clear_value v1
  subst hv1
  exact K _ ⟨rfl, vv, dv, ev, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.rdi,
    hR.r10, rfl⟩, hI, hmem⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 102: `i++`, `jg` back to the row head or out to the exit. -/
theorem tail_spec (Q : MachineState → Prop) (j : Nat) (s : MachineData) (hj : sr + j < n)
    (hn : n < 2 ^ 30)
    (h : TailAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j
      ⟨s, chunk048.toExecutable.addrOf 102⟩)
    (K1 : ∀ st, sr + j + 1 < n →
      RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 (j + 1) st →
      Eventually (step1 chunk048.toExecutable) Q st)
    (K2 : ∀ st, RowEnd t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 102⟩ := by
  obtain ⟨-, vv, dv, ev, hR, hI, hmem⟩ := h
  have hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (sr + j) := hR.r10
  have hrbpb : s.regs.rbp.toBitVec.toNat = n := by
    rw [show s.regs.rbp.toBitVec = _ from hR.rbp, BitVec.toNat_ofNat]; omega
  have hrbpn : s.regs.rbp.toNat = n := by rw [← UInt64.toNat_toBitVec, hrbpb]
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 64 (sr + j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hr10, BitVec.add_comm, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  clear_value v1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 (sr + j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, hrbpb,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sr + j + 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  clear_value vt
  subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [hrbpn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sr + j + 1 < 2 ^ 64 by omega),
    u_jg n (sr + j + 1) (by omega) (by omega)]
  by_cases hlt : sr + j + 1 < n
  · simp only [decide_eq_true hlt, ite_true]
    exact K1 _ hlt ⟨rfl, vv, dv, ev, ⟨hR.df, hR.rsp, hR.rbx, hR.rbp, hR.r12, hR.r13, hR.r14, hR.rdi,
      by rw [Nat.add_assoc], hR.r15⟩, hI, hmem⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact K2 _ ⟨rfl, hR.df, hR.rsp, vv, dv, ev, by rw [show n - sr = j + 1 by omega]; exact hI, hmem⟩

/-- One row, head to tail. -/
theorem row_one (Q : MachineState → Prop) (j : Nat) (st : MachineState) (hj : sr + j < n)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab) (hcap : n ≤ cap)
    (hw : ∀ x < n, w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int))
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (hsl : SlOk t L cl vs)
    (h : RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st)
    (K1 : ∀ st, sr + j + 1 < n →
      RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 (j + 1) st →
      Eventually (step1 chunk048.toExecutable) Q st)
    (K2 : ∀ st, RowEnd t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q st := by
  obtain ⟨s, pc⟩ := st
  have hpc : pc = chunk048.toExecutable.addrOf 68 := h.1
  subst hpc
  have KT : ∀ st, TailAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st := by
    rintro ⟨s', pc'⟩ hT
    have hpc : pc' = chunk048.toExecutable.addrOf 102 := hT.1
    subst hpc
    exact tail_spec t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 Q j s' hj hn hT K1 K2
  refine head_spec t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 Q j s hj hn hnde hlab
    hfit hsl h ?_
  rintro ⟨s1, pc1⟩ hH
  have hpc : pc1 = chunk048.toExecutable.addrOf 120 := hH.1
  subst hpc
  refine h120_spec t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 Q j s1 hj hn hnde hlab
    hfit hsl hH ?_ KT
  rintro ⟨s2, pc2⟩ hd0 hC
  have hpc : pc2 = chunk048.toExecutable.addrOf 129 := hC.1
  subst hpc
  refine copy_loop t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j hj hn hnde hlab hcap
    hw hfit Q ?_ (DG G lab sr j) 0 (Nat.zero_add _) hd0 s2 hC
  rintro ⟨s3, pc3⟩ hD
  have hpc : pc3 = chunk048.toExecutable.addrOf 100 := hD.1
  subst hpc
  exact c100_spec t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 Q j s3 hj hD KT

/-- All rows from `sr + j` on. -/
theorem row_loop (Q : MachineState → Prop)
    (hn : n < 2 ^ 30) (hnde : G.neighbors.size < 2 ^ 38) (hlab : LabOk n lab) (hcap : n ≤ cap)
    (hw : ∀ x < n, w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int))
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (hsl : SlOk t L cl vs)
    (K2 : ∀ st, RowEnd t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    ∀ d j, sr + j + d = n → sr + j < n → ∀ st,
      RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 j st →
      Eventually (step1 chunk048.toExecutable) Q st := by
  intro d
  induction d with
  | zero => intro j h1 h2; omega
  | succ d ih =>
    intro j hd hj st h
    exact row_one t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 Q j st hj hn hnde hlab
      hcap hw hfit hsl h (fun st' hlt hA => ih (j + 1) (by omega) hlt st' hA) K2

/-- The exit's frame. -/
abbrev XU (vv dv ev : Nat → Int) : Mem 64 → Prop :=
  UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
    (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z

/-- From `INVLAB`'s end (index 59) to the return: the rows rewritten. -/
theorem rows_exit (s : MachineData) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hsr : sr ≤ n)
    (hnde : G.neighbors.size < 2 ^ 38) (hsz : Rw.neighbors.size = G.neighbors.size)
    (hRw : CanonRowsI Rw sr vv0 dv0 ev0) (hlab : LabOk n lab) (hcap : n ≤ cap)
    (hfit : SS G lab sr Rw (n - sr) ≤ G.neighbors.size) (hsl : SlOk t L cl vs)
    (h : InvDone t ra G sg L c cl pl lab sr Z lens vv0 dv0 ev0 vs b cap
      ⟨s, chunk048.toExecutable.addrOf 59⟩) :
    Eventually (step1 chunk048.toExecutable) (fun st => ∃ w vv dv ev,
      RowInv G lab sr Rw vv0 dv0 ev0 (n - sr) vv dv ev ∧
      UpdDone t (XU G sg L c cl pl lab Z lens b cap w vv dv ev) ra st)
      ⟨s, chunk048.toExecutable.addrOf 59⟩ := by
  obtain ⟨-, w, hR, hwl, hmem⟩ := h
  have hinj := NautyVerified.Spec.surj_inj (n := n) (f := fun i => lab[i]!) hlab.small
    (fun v hv => by obtain ⟨j, hj, he⟩ := hlab.surj v hv; exact ⟨j, hj, he⟩)
  have hw : ∀ x < n, w x = ((Hex.GraphIso.Nauty.Sparse.inverse n lab)[x]! : Int) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := hlab.surj x hx
    rw [hwl j hj, Hex.GraphIso.Nauty.Sparse.inverse_get hlab.size hinj hj (hlab.small j hj)]
  have KE : ∀ st, RowEnd t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 st →
      Eventually (step1 chunk048.toExecutable) (fun st => ∃ w vv dv ev,
        RowInv G lab sr Rw vv0 dv0 ev0 (n - sr) vv dv ev ∧
        UpdDone t (XU G sg L c cl pl lab Z lens b cap w vv dv ev) ra st) st := by
    rintro ⟨s', pc'⟩ ⟨hpc, hdf, hrsp, vv, dv, ev, hI, hm⟩
    simp only at hpc; subst hpc
    exact eventually_trans _ _ _ _ (exit_spec t _ ra vs hsl.sv s' hrsp hdf hm)
      fun st hD => .done _ ⟨w, vv, dv, ev, hI, hD⟩
  exact disp_spec t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 _ s hn0 hn hsr hnde hsz
    hRw hR hmem (fun st hlt hA => row_loop t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0
      _ hn hnde hlab hcap hw hfit hsl KE (n - sr) 0 (by omega) (by omega) st hA) KE

end Rows

end Track4.Sp.Fn.UpdatecanSg
