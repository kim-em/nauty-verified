import Track4.Sp.Fn.UpdatecanSgInv
import Track4.Sp.Fn.UpdatecanSgExit

/-!
# `updatecan_sg`: the row invariant and the `samerows` dispatch (chunk 48, indices 59..67)

`disp_spec` (index 59): `samerows = 0` starts at row 0 with `k = 0`; otherwise
`k = c->v[sr-1] + c->d[sr-1] = baseRows R sr`, and `samerows = n` goes straight to the exit.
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

/-- `jge` after `cmp b, a` (32-bit, both below `2^31`): `b ≤ a`. -/
theorem u_jge (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb ==
      ((BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt !=
        (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = decide (b ≤ a) := by
  rw [toInt32_ofNat ha, toInt32_ofNat hb]
  by_cases h : b ≤ a
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, toInt32_ofNat (by omega), BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_true h]
    have : ¬ 2 ^ 31 ≤ (a - b) % 2 ^ 32 := by omega
    simp [this]
    omega
  · have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (2 ^ 32 - (b - a)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e, BitVec.msb_eq_decide]
    have hti : (BitVec.ofNat 32 (2 ^ 32 - (b - a))).toInt = (a : Int) - b := by
      rw [BitVec.toInt_eq_toNat_bmod]; simp only [BitVec.toNat_ofNat]
      rw [Int.bmod_def]; omega
    rw [hti]
    simp only [BitVec.toNat_ofNat, decide_eq_false h]
    have : 2 ^ 31 ≤ (2 ^ 32 - (b - a)) % 2 ^ 32 := by omega
    simp [this]

/-- `jle` after `cmp c, a` (32-bit, both below `2^31`): `a ≤ c`. -/
theorem u_jle (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    (((BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb != ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt)) ||
      (BitVec.ofNat 32 a - BitVec.ofNat 32 c) == BitVec.zero 32) = decide (a ≤ c) := by
  have h1 := u_jge a c ha hc
  have h2 : (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
    by_cases h : a = c
    · subst h; simp [BitVec.zero]
    · simp only [decide_eq_false h, beq_eq_false_iff_ne, ne_eq, BitVec.zero]
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at this
      omega
  rw [h2]
  revert h1
  cases (BitVec.ofNat 32 a - BitVec.ofNat 32 c).msb <;>
    cases ((BitVec.ofNat 32 a - BitVec.ofNat 32 c).toInt !=
      (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 c).toInt) <;>
    intro h1 <;> simp at h1 ⊢ <;> omega

theorem beq32_ofNat {x : Nat} (h : x < 2 ^ 32) :
    (BitVec.ofNat 32 x == BitVec.zero 32) = decide (x = 0) := by
  by_cases hx : x = 0
  · subst hx; rfl
  · simp only [hx, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; have := congrArg BitVec.toNat he; simp at this; omega

theorem neg4_toInt : (-4 : Int64).toInt = -4 := by simp
theorem neg8_toInt : (-8 : Int64).toInt = -8 := by simp

theorem ofInt_negNat (c : Nat) : BitVec.ofInt 64 (-(c : Int)) = -BitVec.ofNat 64 c := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

theorem addr_mc (a : BitVec 64) (c : Nat) {i : Nat} (h : 0 < i) :
    a + BitVec.ofNat 64 (c * (i - 1)) =
      a + BitVec.ofNat 64 i * BitVec.ofInt 64 (c : Int) + BitVec.ofInt 64 (-(c : Int)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [ofInt_negNat, BitVec.ofInt_natCast, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_mul,
    BitVec.one_mul, Nat.mul_comm, BitVec.ofNat_mul, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_right_neg, BitVec.add_zero]

theorem addr_m4 (a : BitVec 64) {i : Nat} (h : 0 < i) (_hi : i < 2 ^ 40) :
    a + BitVec.ofNat 64 (4 * (i - 1)) =
      a + BitVec.ofNat 64 i * BitVec.ofInt 64 ((4 : Nat) : Int) + BitVec.ofInt 64 (-4 : Int64).toInt := by
  rw [neg4_toInt]; exact addr_mc a 4 h

theorem addr_m8 (a : BitVec 64) {i : Nat} (h : 0 < i) (_hi : i < 2 ^ 40) :
    a + BitVec.ofNat 64 (8 * (i - 1)) =
      a + BitVec.ofNat 64 i * BitVec.ofInt 64 ((8 : Nat) : Int) + BitVec.ofInt 64 (-8 : Int64).toInt := by
  rw [neg8_toInt]; exact addr_mc a 8 h

section Rows
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (Z : Mem 64 → Prop) (lens : Nat → Int) (vs : Nat → Int) (b : NausparseF → Int)
  (cap : Nat) (w : Nat → Int) (Rw : Hex.GraphIso.Nauty.Sparse.Rows n) (vv0 dv0 ev0 : Nat → Int)

/-- Row `k` of the rewritten part starts here. -/
abbrev SS (k : Nat) : Nat :=
  startRows (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) lab sr (baseRows Rw sr) k

/-- Degree of row `sr + k`. -/
abbrev DG (k : Nat) : Nat := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[sr + k]!

/-- The `jj`th relabelled neighbour of row `sr + k`. -/
abbrev NB (k jj : Nat) : Nat :=
  (Hex.GraphIso.Nauty.Sparse.inverse n lab)[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
    ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).offsets[lab[sr + k]!]! + jj)]!

/-- The arrays after `j` rewritten rows. -/
structure RowInv (j : Nat) (vv dv ev : Nat → Int) : Prop where
  v0 : ∀ x < sr, vv x = vv0 x
  d0 : ∀ x < sr, dv x = dv0 x
  e0 : ∀ e < baseRows Rw sr, ev e = ev0 e
  v : ∀ k < j, vv (sr + k) = SS G lab sr Rw k
  d : ∀ k < j, dv (sr + k) = DG G lab sr k
  e : ∀ k < j, ∀ jj < DG G lab sr k, ev (SS G lab sr Rw k + jj) = NB G lab sr k jj

/-- The registers at the row head (index 68), row `i`, start `k`. -/
structure RR (pl : BitVec 64) (n : Nat) (cl : SgLoc) (p : BitVec 64) (i k : Nat)
    (s : MachineData) : Prop where
  df : s.df = false
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  rbx : s.regs.rbx.toBitVec = pl
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 n
  r12 : s.regs.r12.toBitVec = 0#64
  r13 : s.regs.r13.toBitVec = cl.v
  r14 : s.regs.r14.toBitVec = cl.d
  rdi : s.regs.rdi.toBitVec = p
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 i
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 k

/-- The body's memory with the store's arrays `vv dv ev`. -/
abbrev RM (vv dv ev : Nat → Int) : Mem 64 → Prop :=
  BodyMem t.regs.rsp.toBitVec vs ra
    (UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
      (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z)

/-- The row head (index 68) at row `sr + j`. -/
def RowAt (j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 68 ∧ ∃ vv dv ev,
    RR t pl n cl (BitVec.ofInt 64 (b .work1)) (sr + j) (SS G lab sr Rw j) st.data ∧
    RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

/-- At the exit (index 106) with all rows rewritten. -/
def RowEnd (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 106 ∧ st.data.df = false ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 ∧ ∃ vv dv ev,
    RowInv G lab sr Rw vv0 dv0 ev0 (n - sr) vv dv ev ∧
    st.data.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv dv ev

set_option maxRecDepth 100000 in
theorem c48a64 : chunk048.toExecutable.addrOf 64 = 0x4092f2 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 59: the `samerows` dispatch. -/
theorem disp_spec (Q : MachineState → Prop) (s : MachineData) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hsr : sr ≤ n)
    (hnde : G.neighbors.size ≤ 2 ^ 38) (hsz : Rw.neighbors.size = G.neighbors.size)
    (hRw : CanonRowsI Rw sr vv0 dv0 ev0)
    (hR : IR t sg c pl sr n cl (BitVec.ofInt 64 (b .work1)) n s)
    (hmem : s.dmem =⋆ RM t ra G sg L c cl pl lab Z lens vs b cap w vv0 dv0 ev0)
    (K1 : ∀ st, sr < n → RowAt t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 0 st →
      Eventually (step1 chunk048.toExecutable) Q st)
    (K2 : ∀ st, RowEnd t ra G sg L c cl pl lab sr Z lens vs b cap w Rw vv0 dv0 ev0 st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 59⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 32) = decide (sr = 0) := by
    simp (config := { zetaDelta := true }) only [hR.u.rdx, BitVec.and_self, Nat.shiftRight_zero,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sr < 2 ^ 64 by omega)]
    exact beq32_ofNat (by omega)
  clear_value vt
  simp only [hz]
  by_cases h0 : sr = 0
  · simp only [h0, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 4
    tactic =>
    have hS : SS G lab sr Rw 0 = 0 := by simp [startRows, baseRows, h0]
    refine K1 _ (by omega) ⟨rfl, vv0, dv0, ev0, ⟨hR.u.df, hR.u.rsp, hR.u.rbx, hR.u.rbp, hR.u.r12,
      hR.u.r13, hR.u.r14, hR.rdi, ?_, ?_⟩, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩, hmem⟩
    · simp (config := { zetaDelta := true }) only [h0, BitVec.xor_self]; rfl
    · simp (config := { zetaDelta := true }) only [hS, BitVec.xor_self]; rfl
  · simp only [h0, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    have hrdxn : s.regs.rdx.toNat = sr := by
      rw [← UInt64.toNat_toBitVec, hR.u.rdx, BitVec.toNat_ofNat]; omega
    have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 sr) = BitVec.ofNat 64 sr :=
      signExtend_ofNat32 (by omega)
    have e1 := hRw.d (sr - 1) (by omega)
    have e2 := hRw.v (sr - 1) (by omega)
    obtain ⟨F4, h4⟩ := ns_load' hmem .work1
    obtain ⟨F5, h5⟩ := cd_load hmem (i := sr - 1) (by omega)
    obtain ⟨F6, h6⟩ := cv_load hmem (i := sr - 1) (by omega)
    rw [e1] at h5; rw [e2] at h6
    sym =>
    kstep 2
    tactic =>
    simp only [hrdxn, hsx]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h4 ?_
      simp only [address_size, rip_addr, c48a64]; decide
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h5 ?_
      saddr
      rw [hR.u.r14]
      exact addr_m4 _ (by omega) (by omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hdg := hRw.deg (sr - 1) (by omega)
    simp only [sx4 (v := Rw.degree (sr - 1)) (by omega)]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h6 ?_
      saddr
      rw [hR.u.r13]
      exact addr_m8 _ (by omega) (by omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v15 _
    have hbase : Rw.degree (sr - 1) + Rw.offsets[sr - 1]! = SS G lab sr Rw 0 := by
      have hm := hRw.mono (sr - 1) (by omega)
      rw [show sr - 1 + 1 = sr by omega] at hm
      simp only [SS, startRows, baseRows, h0, ite_false, Hex.GraphIso.Nauty.Sparse.Rows.degree,
        show sr - 1 + 1 = sr by omega]
      omega
    have hv15 : v15 = BitVec.ofNat 64 (SS G lab sr Rw 0) := by
      simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
      rw [← BitVec.ofNat_add, Nat.add_comm, hbase]
    clear_value v15
    subst hv15
    sym =>
    kstep 1
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 sr := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        hR.u.rbp, hR.u.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show sr < 2 ^ 64 by omega)]
    clear_value vt
    subst hvt
    sym =>
    kstep 1
    tactic =>
    have hrbpn : s.regs.rbp.toNat = n := by
      rw [← UInt64.toNat_toBitVec, hR.u.rbp, BitVec.toNat_ofNat]; omega
    simp only [hrbpn, hrdxn, u_jle n sr (by omega) (by omega)]
    by_cases hns : n ≤ sr
    · simp only [decide_eq_true hns, ite_true]
      sym =>
      kstep 0
      tactic =>
      have hsn : sr = n := by omega
      exact K2 _ ⟨rfl, hR.u.df, hR.u.rsp, vv0, dv0, ev0, ⟨fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega),
        fun k hk => absurd hk (by omega)⟩, hmem⟩
    · simp only [decide_eq_false hns, Bool.false_eq_true, ite_false]
      sym =>
      kstep 0
      tactic =>
      refine K1 _ (by omega) ⟨rfl, vv0, dv0, ev0, ⟨hR.u.df, hR.u.rsp, hR.u.rbx, hR.u.rbp,
        hR.u.r12, hR.u.r13, hR.u.r14, ?_, rfl, rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, hmem⟩
      simp only [ofInt_ofBytes_toBytes 64 8 rfl]

theorem ss_succ (k : Nat) : SS G lab sr Rw (k + 1) = SS G lab sr Rw k + DG G lab sr k := rfl

theorem ss_mono {k k' : Nat} (h : k ≤ k') : SS G lab sr Rw k ≤ SS G lab sr Rw k' :=
  start_mono' _ _ _ _ h

theorem ss_base (k : Nat) : baseRows Rw sr ≤ SS G lab sr Rw k :=
  ss_mono G lab sr Rw (Nat.zero_le k)

theorem RowInv.ev_upd {j : Nat} {vv dv ev : Nat → Int}
    (h : RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev) {e : Nat} (he : SS G lab sr Rw j ≤ e)
    (x : Int) : RowInv G lab sr Rw vv0 dv0 ev0 j vv dv (upd ev e x) := by
  refine ⟨h.v0, h.d0, fun e' he' => ?_, h.v, h.d, fun k hk jj hjj => ?_⟩
  · have := ss_base G lab sr Rw j
    simp only [upd, show e' ≠ e by omega, ite_false]; exact h.e0 e' he'
  · have h1 := ss_mono G lab sr Rw (show k + 1 ≤ j by omega)
    rw [ss_succ] at h1
    simp only [upd, show SS G lab sr Rw k + jj ≠ e by omega, ite_false]; exact h.e k hk jj hjj

theorem RowInv.vd_upd {j : Nat} {vv dv ev : Nat → Int}
    (h : RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev) (x y : Int) :
    RowInv G lab sr Rw vv0 dv0 ev0 j (upd vv (sr + j) x) (upd dv (sr + j) y) ev := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, h.e0, fun k hk => ?_, fun k hk => ?_, h.e⟩
  · simp only [upd, show i ≠ sr + j by omega, ite_false]; exact h.v0 i hi
  · simp only [upd, show i ≠ sr + j by omega, ite_false]; exact h.d0 i hi
  · simp only [upd, show sr + k ≠ sr + j by omega, ite_false]; exact h.v k hk
  · simp only [upd, show sr + k ≠ sr + j by omega, ite_false]; exact h.d k hk

theorem RowInv.succ {j : Nat} {vv dv ev : Nat → Int}
    (h : RowInv G lab sr Rw vv0 dv0 ev0 j vv dv ev) (hv : vv (sr + j) = SS G lab sr Rw j)
    (hd : dv (sr + j) = DG G lab sr j)
    (he : ∀ jj < DG G lab sr j, ev (SS G lab sr Rw j + jj) = NB G lab sr j jj) :
    RowInv G lab sr Rw vv0 dv0 ev0 (j + 1) vv dv ev := by
  refine ⟨h.v0, h.d0, h.e0, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rcases Nat.lt_or_ge k j with h' | h'
    · exact h.v k h'
    · rw [show k = j by omega]; exact hv
  · rcases Nat.lt_or_ge k j with h' | h'
    · exact h.d k h'
    · rw [show k = j by omega]; exact hd
  · rcases Nat.lt_or_ge k j with h' | h'
    · exact h.e k h'
    · rw [show k = j by omega]; exact he

end Rows

end Track4.Sp.Fn.UpdatecanSg
