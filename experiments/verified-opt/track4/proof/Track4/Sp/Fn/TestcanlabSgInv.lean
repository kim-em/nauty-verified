import Track4.Sp.Fn.TestcanlabSgAlloc
import NautyVerified.Spec.Processnode
import Track4.Sp.Fn.TestcanlabSgModel

/-!
# `testcanlab_sg`: `INVLAB` and the row loop's setup (chunk 54, indices 51..74)

`s51_spec` (index 51: `ecx = n`, the `n <= 0` exit at 54 not taken as `n > 0`, `rbx = work1`,
`eax = 0`), `inv_step`/`inv_loop` (58..63: `work1[lab[i]] = i`), `s64_spec` (64..73: slot 5 = `n`,
`ebp = edx = 0`, `rdi = vmark1`, `ecx = vmark1_val`, slot 10 = `2 vmark1_sz`) to the row head.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq ptr_bv sx4 mulc sub64_beq_zero)
open Track4.Sp.Fn.UpdatecanSg (store_eq toInt_bv64 setW_toInt)

attribute [local instance] chunk054_layout

set_option maxRecDepth 100000 in
theorem c54a56 : chunk054.toExecutable.addrOf 56 = 0x409d87 := by decide

/-- The registers of the `INVLAB` loop at iteration `i`. -/
structure IR (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (p : BitVec 64) (i : Nat)
    (s : MachineData) : Prop where
  tr : TR t L cl pl n s
  rbx : s.regs.rbx.toBitVec = p
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 i

section Inv
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (vs : Nat → Int) (cap1 : Nat)

/-- The loop head (index 58) at iteration `i`. -/
def InvAt (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 58 ∧ ∃ w : Nat → Int,
    IR t L cl pl n (BitVec.ofInt 64 (b .work1)) i st.data ∧ (∀ j < i, w lab[j]! = j) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        MK ST PS b Z)

/-- After the loop (index 64). -/
def InvDone (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 64 ∧ ∃ w : Nat → Int,
    IR t L cl pl n (BitVec.ofInt 64 (b .work1)) n st.data ∧ (∀ j < n, w lab[j]! = j) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        MK ST PS b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 51 to the loop head: `ecx = n`, `jle` (54) not taken, `rbx = work1`, `eax = 0`. -/
theorem s51_spec (psr : BitVec 64) (Q : MachineState → Prop) (w : Nat → Int) (s : MachineData)
    (hR : TR t L cl pl n s) (hsl : SlT t L cl psr n vs) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        MK ST PS b Z))
    (K : ∀ st, InvAt t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1 0 st →
      Eventually (step1 chunk054.toExecutable) Q st) :
    Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 51⟩ := by
  obtain ⟨F1, h1⟩ := slot_hi4 hmem (i := 9) (by omega) hsl.s9
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp
  have hz : (vt == BitVec.zero 32) = false := by
    rw [hvt]; simp only [beq_eq_false_iff_ne, ne_eq]; intro he
    have := congrArg BitVec.toNat he; simp at this; omega
  have hs : vt.msb = false := by
    rw [hvt, BitVec.msb_eq_decide]; simp; omega
  clear_value vt
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  obtain ⟨F4, h4⟩ := ns_load hmem .work1
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    simp only [address_size, rip_addr, c54a56]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  refine K _ ⟨rfl, w, ⟨⟨hR.df, hR.rsp, hR.r12, hR.r13, hR.r14, hR.r15⟩, ?_, ?_⟩,
    fun j hj => absurd hj (Nat.not_lt_zero _), hmem⟩
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self, ofNat_toNat_bv]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One iteration: `work1[lab[i]] = i`, `i + 1`, `jne`. -/
theorem inv_step (i : Nat) (hi : i < n) (hn : n < 2 ^ 30) (hcap : n ≤ cap1) (hlab : LabOk n lab)
    (hinj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b) (s : MachineData)
    (h : InvAt t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1 i
      ⟨s, chunk054.toExecutable.addrOf 58⟩) :
    Eventually (step1 chunk054.toExecutable)
      (fun st => (i + 1 < n ∧ InvAt t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1
          (i + 1) st) ∨
        (i + 1 = n ∧ InvDone t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1 st))
      ⟨s, chunk054.toExecutable.addrOf 58⟩ := by
  obtain ⟨-, w, hR, hw, hmem⟩ := h
  have hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i := hR.rax
  have hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 n := hR.tr.r12
  have hli := hlab.small i hi
  obtain ⟨F1, h1⟩ := lab_load hmem hi
  obtain ⟨F2, h2⟩ := w_load hmem (i := lab[i]!) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hR.tr.r13, hR.rax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (v := lab[i]!) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hR.rbx, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 F1 F2
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) (upd w lab[i]! (i : Int)) cap1) MK ST PS b Z) := by
    rw [← hd1, store_eq (a' := cellAddr 4 (BitVec.ofInt 64 (b .work1)) lab[i]!) (w := (i : Int))
      (by taddr; rw [hR.rbx, mulc])
      (by simp only [ofNat32_toNat, hrax]; exact setW_toInt (by omega))]
    exact w_store hmem (by omega) _
  clear hd1 hmem
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hrax, BitVec.ofNat_add, BitVec.add_comm]
  have hz : (v2 == BitVec.zero 64) = decide (n = i + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64]
    rw [hr12, hrax]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
    exact sub64_beq_zero (by omega) (by omega)
  clear_value v2 v1
  subst hv1
  simp (config := { zetaDelta := true }) only [hz]
  have hw' : ∀ j < i + 1, upd w lab[i]! (i : Int) lab[j]! = j := fun j hj => by
    by_cases hji : j = i
    · subst hji; simp [upd]
    · have hne : lab[j]! ≠ lab[i]! := fun he => hji (hinj j i (by omega) hi he)
      simp only [upd, hne, ↓reduceIte]; exact hw j (by omega)
  have hu := hR.tr
  by_cases hc1 : n = i + 1
  · simp only [hc1, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inr ⟨by first | omega | trivial, rfl, _, ⟨⟨hu.df, hu.rsp, hu.r12, hu.r13,
      hu.r14, hu.r15⟩, hR.rbx, by rw [hc1]⟩, by rw [hc1]; exact hw', hm1⟩)
  · simp only [hc1, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    exact .done _ (Or.inl ⟨by first | omega | trivial, rfl, _, ⟨⟨hu.df, hu.rsp, hu.r12, hu.r13,
      hu.r14, hu.r15⟩, hR.rbx, rfl⟩, hw', hm1⟩)

/-- The whole `INVLAB` loop. -/
theorem inv_loop (hn : n < 2 ^ 30) (hcap : n ≤ cap1) (hlab : LabOk n lab)
    (Q : MachineState → Prop)
    (K : ∀ st, InvDone t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1 st →
      Eventually (step1 chunk054.toExecutable) Q st) :
    ∀ d i, i + d = n → i < n → ∀ s,
      InvAt t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS b vs cap1 i
        ⟨s, chunk054.toExecutable.addrOf 58⟩ →
      Eventually (step1 chunk054.toExecutable) Q ⟨s, chunk054.toExecutable.addrOf 58⟩ := by
  have hinj := NautyVerified.Spec.surj_inj (n := n) (f := fun i => lab[i]!) hlab.small
    (fun v hv => by obtain ⟨j, hj, he⟩ := hlab.surj v hv; exact ⟨j, hj, he⟩)
  intro d
  induction d with
  | zero => intro i h1 h2; omega
  | succ d ih =>
    intro i hd hi s h
    refine eventually_trans _ _ _ _ (inv_step t ra G sg L c cl pl lab Z nde nv lens vv dv ev MK ST PS
      b vs cap1 i hi hn hcap hlab hinj s h) ?_
    rintro ⟨s', pc'⟩ (⟨hlt, hA⟩ | ⟨-, hD⟩)
    · have hpc : pc' = chunk054.toExecutable.addrOf 58 := hA.1
      subst hpc
      exact ih (i + 1) (by omega) hlt s' hA
    · exact K _ hD

end Inv
/-! ## The row head (index 74) -/

/-- The registers at the row head, row `i`, stamp `sv` in `cx`. -/
structure RR (t : MachineData) (L cl : SgLoc) (pl : BitVec 64) (n : Nat) (pw pm : BitVec 64)
    (i sv : Nat) (s : MachineData) : Prop where
  tr : TR t L cl pl n s
  rbx : s.regs.rbx.toBitVec = pw
  rdi : s.regs.rdi.toBitVec = pm
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i
  rdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (if i = 0 then 0 else 1)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 sv

/-- The slots in the row loop. -/
structure SlR (t : MachineData) (L cl : SgLoc) (psr : BitVec 64) (n cap : Nat) (vs : Nat → Int) :
    Prop where
  sl : SlT t L cl psr n vs
  s5 : vs 5 = n
  s6 : vs 6 = cap
  s10 : vs 10 = 2 * cap

/-- The marks and the stamp: every mark below `cap` in `[0, sv]`, `1 <= sv <= 32000`. -/
structure MkOk (cap sv : Nat) (mk : Nat → Int) : Prop where
  sv1 : 1 ≤ sv
  sv2 : sv ≤ 32000
  bnd : ∀ x < cap, 0 ≤ mk x ∧ mk x ≤ sv

section Row
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl psr : BitVec 64) (lab : Array Nat)
  (Z : Mem 64 → Prop) (nde nv : Int) (lens vv dv ev : Nat → Int)
  (PS : Mem 64 → Prop) (b : NausparseF → Int) (cap cap1 : Nat)
  (Rw : Hex.GraphIso.Nauty.Sparse.Rows n)

/-- **The row head** (index 74) at row `i`: `work1` holds the inverse of `lab`, every earlier
row has no outcome; `vmark1_val` in memory is `v0`, the stamp `sv` is in `cx`, and they agree
before the first row (gcc writes `cx` back only on leaving the loop). -/
def RowAt (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk054.toExecutable.addrOf 74 ∧ ∃ (vs : Nat → Int) (sv : Nat) (w mk : Nat → Int) (v0 : Int),
    RR t L cl pl n (BitVec.ofInt 64 (b .work1)) (BitVec.ofInt 64 (b .vmark1)) i sv st.data ∧
    SlR t L cl psr n cap vs ∧ MkOk cap sv mk ∧ (i = 0 → v0 = sv) ∧ i < n ∧
    (∀ j < n, w lab[j]! = j) ∧
    (∀ i' < i, NautyVerified.Proofs.Sparse.rowCode (.ofGraph G) Rw lab i' = none) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA v0) PS b Z)

set_option maxRecDepth 100000 in
theorem c54a69 : chunk054.toExecutable.addrOf 69 = 0x409db6 := by decide
set_option maxRecDepth 100000 in
theorem c54a70 : chunk054.toExecutable.addrOf 70 = 0x409dbd := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 64..73: slot 5 = `n`, `ebp = edx = 0`, `rdi = vmark1`, `ecx = vmark1_val`,
slot 10 = `2 cap`, to the row head at row 0. -/
theorem s64_spec (vs : Nat → Int) (v0 : Nat) (mk : Nat → Int) (s : MachineData)
    (hsl : SlT t L cl psr n vs) (hs6 : vs 6 = cap) (hcap : n ≤ cap) (hcapl : cap < 2 ^ 46)
    (hn0 : 0 < n) (hn : n < 2 ^ 30) (hM : MkOk cap v0 mk)
    (h : InvDone t ra G sg L c cl pl lab Z nde nv lens vv dv ev
      (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (v0 : Int)) PS b vs cap1
      ⟨s, chunk054.toExecutable.addrOf 64⟩) :
    Eventually (step1 chunk054.toExecutable)
      (RowAt t ra G sg L c cl pl psr lab Z nde nv lens vv dv ev PS b cap cap1 Rw 0)
      ⟨s, chunk054.toExecutable.addrOf 64⟩ := by
  obtain ⟨-, w, hR, hw, hmem⟩ := h
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by taddr; rw [hR.tr.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by taddr; rw [hR.tr.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h2 F2
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec (upd vs 5 (n : Int)) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (v0 : Int)) PS b Z) := by
    rw [← hd1]; exact slot_store' hmem (by omega) (by taddr; rw [hR.tr.rsp]; try bv_omega)
      (by rw [hR.tr.r12, toI64 (by omega)])
  clear hd1 hmem
  obtain ⟨F3, h3⟩ := ns_load hm1 .vmark1
  obtain ⟨F4, h4⟩ := st_load hm1
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr, c54a69]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    simp only [address_size, rip_addr, c54a70]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3 h4 F4
  have hsl' : SlT t L cl psr n (upd vs 5 (n : Int)) :=
    ⟨savedOk_upd hsl.sv (i := 5) (by omega) _, hsl.s0, hsl.s1, hsl.s2, hsl.s3, hsl.s9, hsl.s11⟩
  obtain ⟨F5, h5⟩ := slot_hi4 hm1 (i := 9) (by omega) hsl'.s9
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by taddr; rw [hR.tr.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h5 F5
  obtain ⟨F6, h6⟩ := slot_load hm1 (i := 10) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by taddr; rw [hR.tr.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h6 F6
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec (upd (upd vs 5 (n : Int)) 10 (2 * cap : Nat)) ra
      (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap1)
        (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk cap) (cell 2 vmark1ValA (v0 : Int)) PS b Z) := by
    rw [← hd2]; refine slot_store' hm1 (by omega) (by taddr; rw [hR.tr.rsp]; try bv_omega) ?_
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, upd,
      show (6 : Nat) ≠ 5 by decide, ↓reduceIte, hs6, ofInt_ofBytes_toBytes 64 8 rfl]
    rw [BitVec.ofInt_natCast, ← BitVec.ofNat_add, toI64 (by omega)]; push_cast; omega
  clear hd2 hm1
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, v0, w, mk, v0, ?_, ?_, hM, fun _ => rfl, hn0, hw,
    fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩
  rotate_left
  · exact ⟨⟨savedOk_upd hsl'.sv (i := 10) (by omega) _, hsl.s0, hsl.s1, hsl.s2, hsl.s3,
      hsl.s9, hsl.s11⟩, by simp [upd], by simp [upd, hs6], by simp [upd]⟩
  refine ⟨⟨hR.tr.df, hR.tr.rsp, ?_, hR.tr.r13, hR.tr.r14, hR.tr.r15⟩, hR.rbx, ?_, ?_, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only []
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp; omega
  · simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 ↑v0)))) = _
    rw [ofInt_ofBytes_toBytes 16 2 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := hM.sv2; omega

end Row

end Track4.Sp.Fn.TestcanlabSg
