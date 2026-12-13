import Track4.Sp.Fn.TestcanlabSgStamp

/-!
# `testcanlab_sg`: the mark pass (chunk 54, indices 90..103)

`test r8, r8` / `je` to 131 (an empty row has no outcome, `At131`), else mark every entry of
stored row `i` with the stamp (`MarkL j`, the loop at 98) and go on to the candidate pass
(`At104`, `MarkP` over the whole stored row).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero
  beq_zero_ofNat toInt16 cell_sub_beq)
open Track4.Sp.Fn.UpdatecanSg (store_eq)
open NautyVerified.Proofs.Sparse (rowCode Scan)

attribute [local instance] chunk054_layout

theorem rw_chain {n : Nat} {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int}
    (hCR : CanonRowsI Rw n vv dv ev) (i : Nat) :
    ∀ k, i + k ≤ n → Rw.offsets[i]! ≤ Rw.offsets[i + k]!
  | 0, _ => Nat.le_refl _
  | k + 1, h => Nat.le_trans (rw_chain hCR i k (by omega)) (hCR.mono (i + k) (by omega))

/-- Stored row `i` lies below `baseRows Rw n`. -/
theorem row_in {n : Nat} {Rw : Hex.GraphIso.Nauty.Sparse.Rows n} {vv dv ev : Nat → Int}
    (hCR : CanonRowsI Rw n vv dv ev) {i : Nat} (hi : i < n) :
    Rw.offsets[i]! + Rw.degree i ≤ baseRows Rw n := by
  have h1 := hCR.mono i hi
  have h2 := rw_chain hCR (i + 1) (n - (i + 1)) (by omega)
  rw [show i + 1 + (n - (i + 1)) = n by omega] at h2
  unfold baseRows; rw [if_neg (by omega)]
  show Rw.offsets[i]! + (Rw.offsets[i + 1]! - Rw.offsets[i]!) ≤ _
  omega

/-- The registers through the mark and candidate passes of row `i`. -/
structure RM (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (pw pm : BitVec 64)
    (i sv off deg goff : Nat) (s : MachineData) : Prop where
  tr : TR t L cl pl n s
  rbx : s.regs.rbx.toBitVec = pw
  rdi : s.regs.rdi.toBitVec = pm
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 deg
  r11 : s.regs.r11.toBitVec = cellAddr 4 cl.e off

section MarkS
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- Index 131: row `i` has no outcome; next row or return 0. -/
def At131 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 131 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    TR t L cl pl n st.data ∧ st.data.regs.rbx.toBitVec = BitVec.ofInt 64 (b .work1) ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rbp.toBitVec = BitVec.ofNat 64 i ∧ st.data.regs.rcx.toBitVec = BitVec.ofNat 64 sv ∧
    SlR t L cl psr n cap vs ∧ MkOk cap sv mk ∧ i < n ∧ (∀ j < n, w lab[j]! = j) ∧
    (∀ i' < i + 1, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

/-- Index 98: entry `j` of stored row `i` to mark. -/
def MarkL (x0 : Int) (i j : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 98 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 G.offsets[lab[i]!]! ∧
    st.data.regs.r10.toBitVec = BitVec.ofNat 64 (Rw.offsets[i]! + Rw.degree i) ∧
    st.data.regs.rax.toBitVec = cellAddr 4 cl.e (Rw.offsets[i]! + j) ∧
    st.data.regs.rsi.toBitVec = cellAddr 4 cl.e (Rw.offsets[i]! + Rw.degree i) ∧ j < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    MarkP n cap mk sv ((List.range' Rw.offsets[i]! j).map (Rw.neighbors[·]!)) ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

/-- Index 104: stored row `i` (non-empty) marked; the candidate pass next. -/
def At104 (x0 : Int) (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 104 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv Rw.offsets[i]!
      (Rw.degree i) G.offsets[lab[i]!]! st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 G.offsets[lab[i]!]! ∧ 0 < Rw.degree i ∧
    SlR t L cl psr n cap vs ∧ hi4 (vs 4) = Int.toBytes 4 (i : Int) ∧ 1 ≤ sv ∧ sv ≤ 32000 ∧
    MarkP n cap mk sv ((List.range' Rw.offsets[i]! (Rw.degree i)).map (Rw.neighbors[·]!)) ∧ i < n ∧
    Rw.degree i = (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree lab[i]! ∧
    (∀ j < n, w lab[j]! = j) ∧ (∀ i' < i, rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) (cell 4 psr x0) b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 90..97: an empty row goes to 131, otherwise set up the mark loop. -/
theorem m90_spec (i : Nat) (x0 : Int) (Q : MachineState → Prop) (hcap : n ≤ cap)
    (hCR : CanonRowsI Rw n vv dv ev) (hn : n < 2 ^ 30) (hoff : Rw.offsets[i]! < 2 ^ 40)
    (K131 : ∀ st, At131 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (KM : ∀ st, MarkL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i 0 st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : At90 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i
      ⟨s, chunk054.toExecutable.addrOf 90⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 90⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hsl, h4, hs1, hs2, hmk, hi, hde, hw, hpre, hmem⟩ := h
  have hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (Rw.degree i) := hR.r8
  have hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 Rw.offsets[i]! := hR.r10
  have hr15 : s.regs.r15.toBitVec = cl.e := hR.tr.r15
  have hv := hR.tr
  have hdl : Rw.degree i ≤ n := hCR.deg i hi
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hz : (vt == BitVec.zero 64) = decide (Rw.degree i = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.and_self]
    rw [hr8]; exact beq_zero_ofNat (by omega)
  clear_value vt
  simp (config := { zetaDelta := true }) only [hz]
  by_cases hd0 : Rw.degree i = 0
  · simp only [hd0, decide_true]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    refine K131 _ ⟨rfl, vs, sv, w, mk, v0, ⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx,
      hR.rdi, hR.rbp, hR.rcx, hsl, ⟨hs1, hs2, fun x hx => ⟨(hmk x hx).1, Int.le_of_lt (hmk x hx).2⟩⟩,
      hi, hw, fun i' hi' => ?_, hmem⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | hi'
    · exact hpre i' hi'
    · subst hi'
      refine NautyVerified.Proofs.Sparse.rowCode_none hde ?_
      simp only [NautyVerified.Proofs.Sparse.pass]
      rw [candidate_eq, ← hde, hd0]; rfl
  · simp only [hd0, decide_false]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    kstep 5
    tactic =>
    refine KM _ ⟨rfl, vs, sv, w, mk, v0, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx,
      hR.rdi, hR.rbp, hR.rcx, hR.r8, ?_⟩, hR.r9, ?_, ?_, ?_, by omega, hsl, h4, hs1, hs2,
      markP_nil hcap hmk, hi, hde, hw, hpre, hmem⟩
    · taddr
      rw [hr15, hr10, mulc]
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hr10, hr8, ← BitVec.ofNat_add, Nat.add_comm (Rw.degree i)]
    · taddr
      rw [hr15, hr10, mulc, Nat.add_zero]
    · taddr
      simp only [Nat.shiftRight_zero, ofNat_toNat_bv]
      rw [hr15, hr10, hr8, ← BitVec.ofNat_add, mulc, Nat.add_comm (Rw.degree i)]

theorem mk_store' {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {W ST PS : Mem 64 → Prop}
    {p : BitVec 64} {mk : Nat → Int} {k : Nat}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p mk cap) ST PS b Z))
    (hk : k < cap) {a : BitVec 64} {v v' : Int} (hm : m.storeInt a 2 v = m') (ha : a = cellAddr 2 p k)
    (hv : v = v') :
    m' =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p (upd mk k v') cap) ST PS b Z) := by
  subst ha hv hm; exact mk_store h hk _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 98: mark entry `j` of stored row `i`. -/
theorem mark_step (i j : Nat) (x0 : Int) (Q : MachineState → Prop) (hcap : n ≤ cap)
    (hCR : CanonRowsI Rw n vv dv ev) (hsz : Rw.neighbors.size = G.neighbors.size) (hn : n < 2 ^ 30)
    (hoff : Rw.offsets[i]! < 2 ^ 40)
    (KM : j + 1 < Rw.degree i → ∀ st,
      MarkL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i (j + 1) st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (K104 : ∀ st, At104 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st)
    (s : MachineData)
    (h : MarkL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i j
      ⟨s, chunk054.toExecutable.addrOf 98⟩) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 98⟩ := by
  obtain ⟨-, vs, sv, w, mk, v0, hR, hr9, hr10, hrax, hrsi, hj, hsl, h4, hs1, hs2, hmk, hi, hde, hw,
    hpre, hmem⟩ := h
  have hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) := hR.rdi
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv := hR.rcx
  have hv := hR.tr
  have hin := row_in hCR hi
  have hbl := hCR.base_le
  have hdl : Rw.degree i ≤ n := hCR.deg i hi
  have hk : Rw.offsets[i]! + j < baseRows Rw n := by omega
  have hev := hCR.e _ hk
  have hsm := hCR.small _ hk
  obtain ⟨F1, h1⟩ := ce_load hmem (j := Rw.offsets[i]! + j) (by omega)
  rw [hev] at h1
  obtain ⟨F3, h3⟩ := mk_load hmem (i := Rw.neighbors[Rw.offsets[i]! + j]!) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hrax]; rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4 (show Rw.neighbors[Rw.offsets[i]! + j]! < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by taddr; rw [hrdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm := mk_store' G sg L c cl pl lab Z nde nv lens vv dv ev b cap hmem
    (k := Rw.neighbors[Rw.offsets[i]! + j]!) (by omega) hV (by taddr; rw [hrdi, mulc]) (v' := sv)
    (by rw [← UInt64.toNat_toBitVec, hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      toInt16 (by omega)])
  clear hV h1 F1 h3 F3 hmem
  sym =>
  kstep 1
  tactic =>
  rename_i va _ vc _
  have hva : va = cellAddr 4 cl.e (Rw.offsets[i]! + j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrax]; simp only [cellAddr]; bv_omega
  clear_value va
  subst hva
  have hz : (vc == BitVec.zero 64) = decide (4 * (Rw.offsets[i]! + Rw.degree i) =
      4 * (Rw.offsets[i]! + j + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv]
    rw [hrsi]; simp only [cellAddr]; exact cell_sub_beq _ (by omega) (by omega)
  clear_value vc
  simp (config := { zetaDelta := true }) only [hz]
  have hinv := range'_map_succ (Rw.neighbors[·]!) Rw.offsets[i]! j ▸ markP_step hmk (k :=
    Rw.neighbors[Rw.offsets[i]! + j]!) (by exact_mod_cast Nat.zero_le _)
  have hRM : RM t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv
      Rw.offsets[i]! (Rw.degree i) G.offsets[lab[i]!]! s :=
    ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩
  by_cases hj1 : j + 1 = Rw.degree i
  · have hd : decide (4 * (Rw.offsets[i]! + Rw.degree i) = 4 * (Rw.offsets[i]! + j + 1)) = true := by
      simp only [decide_eq_true_eq]; omega
    simp only [hd, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact K104 _ ⟨rfl, vs, sv, w, _, v0, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩, hR.rbx,
      hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, hr9, by omega, hsl, h4, hs1, hs2, hj1 ▸ hinv, hi, hde,
      hw, hpre, hm⟩
  · have hd : decide (4 * (Rw.offsets[i]! + Rw.degree i) = 4 * (Rw.offsets[i]! + j + 1)) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [hd, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact KM (by omega) _ ⟨rfl, vs, sv, w, _, v0, ⟨⟨hv.df, hv.rsp, hv.r12, hv.r13, hv.r14, hv.r15⟩,
      hR.rbx, hR.rdi, hR.rbp, hR.rcx, hR.r8, hR.r11⟩, hr9, hr10, rfl, hrsi, by omega, hsl, h4, hs1,
      hs2, hinv, hi, hde, hw, hpre, hm⟩

/-- The mark loop. -/
theorem mark_loop (i : Nat) (x0 : Int) (Q : MachineState → Prop) (hcap : n ≤ cap)
    (hCR : CanonRowsI Rw n vv dv ev) (hsz : Rw.neighbors.size = G.neighbors.size) (hn : n < 2 ^ 30)
    (hoff : Rw.offsets[i]! < 2 ^ 40)
    (K104 : ∀ st, At104 t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i st →
      Eventually (step1 chunk054.toExecutable) Q st) :
    ∀ k j st, Rw.degree i - j = k →
      MarkL t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw x0 i j st →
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
    exact mark_step t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev b cap cap1 Rw i j x0 Q hcap hCR
      hsz hn hoff (fun _ st h' => ih (j + 1) st (by omega) h') K104 d h

end MarkS
end Track4.Sp.Fn.TestcanlabSg
