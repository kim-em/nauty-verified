import Track4.Sp.Fn.UpdatecanSgAlloc
import NautyVerified.Spec.Processnode

/-!
# `updatecan_sg`: `canong->nde`, `canong->nv` and `INVLAB` (chunk 48, indices 44..58)

`s44_spec`: `canong->nde = g->nde`, `canong->nv = n`, the `n <= 0` exit (index 49) not taken
(`n > 0`), `rdi = work1`, `eax = 0`. `inv_loop`: `work1[lab[i]] = i` for `i < n` (index 53..58),
leaving `work1[x] = (inverse n lab)[x]` for `x < n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem CallMem Fr SgS VC DC EC rest_load rest_store sep_conv
  slot_load slot_store sep_at_eq storeInt_congr ptr_bv sx4 mulc sub64_beq_zero)

attribute [local instance] chunk048_layout

/-- The registers of the `INVLAB` loop at iteration `i`. -/
structure IR (t : MachineData) (sg c pl : BitVec 64) (sr n : Nat) (cl : SgLoc) (p : BitVec 64)
    (i : Nat) (s : MachineData) : Prop where
  u : U31 t sg c pl sr n cl s
  rdi : s.regs.rdi.toBitVec = p
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 i

set_option maxRecDepth 100000 in
theorem c48a51 : chunk048.toExecutable.addrOf 51 = 0x4092c5 := by decide

section Inv
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (c : BitVec 64) (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (sr : Nat)
  (Z : Mem 64 → Prop) (lens vv dv ev : Nat → Int) (vs : Nat → Int) (b : NausparseF → Int)
  (cap : Nat)

/-- The loop head (index 54) at iteration `i`. -/
def InvAt (i : Nat) (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 53 ∧ ∃ w : Nat → Int,
    IR t sg c pl sr n cl (BitVec.ofInt 64 (b .work1)) i st.data ∧ (∀ j < i, w lab[j]! = j) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z)

/-- After the loop (index 59). -/
def InvDone (st : MachineState) : Prop :=
  st.pc = chunk048.toExecutable.addrOf 59 ∧ ∃ w : Nat → Int,
    IR t sg c pl sr n cl (BitVec.ofInt 64 (b .work1)) n st.data ∧ (∀ j < n, w lab[j]! = j) ∧
    st.data.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 44 to the loop head. -/
theorem s44_spec (Q : MachineState → Prop) (nde nv : Int) (w : Nat → Int) (s : MachineData)
    (hR : U31 t sg c pl sr n cl s) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hnde : G.neighbors.size < 2 ^ 40)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z))
    (K : ∀ st, InvAt t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap 0 st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 44⟩ := by
  obtain ⟨F1, h1⟩ := sgn_load' hmem
  obtain ⟨F2, h2⟩ := (by unfold UX CS at hmem; simp only [sep_assoc,
    sep_comm_l _ (cell 4 (c + 16) nv) _] at hmem; exact ⟨_, rest_load hmem⟩ :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes 4 nv).At (c + 16)) ⋆ F)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by saddr; rw [hR.r8]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hR.r15]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 F1 F2
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab nde (n : Int) lens vv dv ev (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z) := by
    rw [← hd1, store_eq (a' := c + 16) (w := (n : Int)) (by saddr; rw [hR.r15]; try rfl)
      (by simp only [ofNat32_toNat, hR.rbp]; exact setW_toInt (by omega))]
    exact nv_store hmem _
  clear hd1 hmem
  obtain ⟨F3, h3⟩ := (by unfold UX CS at hm1; simp only [sep_assoc,
    sep_comm_l _ (cell 8 c nde) _] at hm1; exact ⟨_, rest_load hm1⟩ :
    ∃ F, dm1 =⋆ Eq ((Int.toBytes 8 nde).At c) ⋆ F)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by saddr; rw [hR.r15]; try rfl)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h3 F3
  generalize hd2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) w cap) b Z) := by
    rw [← hd2, store_eq (a' := c) (w := (G.neighbors.size : Int)) (by saddr; rw [hR.r15]; try rfl)
      (by simp only [ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
          exact toInt_ofNat64 (by omega))]
    exact nde_store hm1 _
  clear hd2 hm1
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hR.rbp, BitVec.and_self, Track4.Sp.IO.ofNat32_toNat]
    apply BitVec.eq_of_toNat_eq; simp; try omega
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
  obtain ⟨F4, h4⟩ := ns_load' hm2 .work1
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h4 ?_
    simp only [address_size, rip_addr, c48a51]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  refine K _ ⟨rfl, w, ⟨⟨hR.df, hR.rsp, hR.r8, hR.r15, hR.rbx, hR.rdx, hR.rcx, hR.rbp, hR.r12, hR.r13,
    hR.r14⟩, ?_, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _), hm2⟩
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self, ofNat_toNat_bv]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One iteration: `work1[lab[i]] = i`, `i + 1`, `jne`. -/
theorem inv_step (i : Nat) (hi : i < n) (hn : n < 2 ^ 30) (hcap : n ≤ cap) (hlab : LabOk n lab)
    (hinj : ∀ a b, a < n → b < n → lab[a]! = lab[b]! → a = b) (s : MachineData)
    (h : InvAt t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap i ⟨s, chunk048.toExecutable.addrOf 53⟩) :
    Eventually (step1 chunk048.toExecutable)
      (fun st => (i + 1 < n ∧ InvAt t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap (i + 1) st) ∨
        (i + 1 = n ∧ InvDone t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap st))
      ⟨s, chunk048.toExecutable.addrOf 53⟩ := by
  obtain ⟨-, w, hR, hw, hmem⟩ := h
  have hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i := hR.rax
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 n := hR.u.rcx
  have hli := hlab.small i hi
  obtain ⟨F1, h1⟩ := lab_load hmem hi
  obtain ⟨F2, h2⟩ := w_load hmem (i := lab[i]!) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq h1 (by saddr; rw [hR.u.rbx, hR.rax, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4 (v := lab[i]!) (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by saddr; rw [hR.rdi, mulc])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 h2 F1 F2
  generalize hd1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (UX G sg L c cl pl lab (G.neighbors.size : Int) (n : Int) lens vv dv ev
        (CellsAt 4 (BitVec.ofInt 64 (b .work1)) (upd w lab[i]! (i : Int)) cap) b Z) := by
    rw [← hd1, store_eq (a' := cellAddr 4 (BitVec.ofInt 64 (b .work1)) lab[i]!) (w := (i : Int))
      (by saddr; rw [hR.rdi, mulc])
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
    rw [hrcx, hrax]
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
  by_cases hc1 : n = i + 1
  · simp only [hc1, decide_true, Bool.not_true]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ite_false]
    sym =>
    kstep 0
    tactic =>
    have hu := hR.u
    exact .done _ (Or.inr ⟨by first | omega | trivial, rfl, _, ⟨⟨hu.df, hu.rsp, hu.r8, hu.r15, hu.rbx,
      hu.rdx, hu.rcx, hu.rbp, hu.r12, hu.r13, hu.r14⟩, hR.rdi, by rw [hc1]⟩, by rw [hc1]; exact hw', hm1⟩)
  · simp only [hc1, decide_false, Bool.not_false]
    sym =>
    kstep 1
    tactic =>
    simp only [ite_true]
    sym =>
    kstep 0
    tactic =>
    have hu := hR.u
    exact .done _ (Or.inl ⟨by first | omega | trivial, rfl, _, ⟨⟨hu.df, hu.rsp, hu.r8, hu.r15, hu.rbx,
      hu.rdx, hu.rcx, hu.rbp, hu.r12, hu.r13, hu.r14⟩, hR.rdi, rfl⟩, hw', hm1⟩)

/-- The whole `INVLAB` loop. -/
theorem inv_loop (hn : n < 2 ^ 30) (hcap : n ≤ cap) (hlab : LabOk n lab)
    (Q : MachineState → Prop)
    (K : ∀ st, InvDone t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap st →
      Eventually (step1 chunk048.toExecutable) Q st) :
    ∀ d i, i + d = n → i < n → ∀ s,
      InvAt t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap i ⟨s, chunk048.toExecutable.addrOf 53⟩ →
      Eventually (step1 chunk048.toExecutable) Q ⟨s, chunk048.toExecutable.addrOf 53⟩ := by
  have hinj := NautyVerified.Spec.surj_inj (n := n) (f := fun i => lab[i]!) hlab.small
    (fun v hv => by obtain ⟨j, hj, he⟩ := hlab.surj v hv; exact ⟨j, hj, he⟩)
  intro d
  induction d with
  | zero => intro i h1 h2; omega
  | succ d ih =>
    intro i hd hi s h
    refine eventually_trans _ _ _ _ (inv_step t ra G sg L c cl pl lab sr Z lens vv dv ev vs b cap i
      hi hn hcap hlab hinj s h) ?_
    rintro ⟨s', pc'⟩ (⟨hlt, hA⟩ | ⟨-, hD⟩)
    · have hpc : pc' = chunk048.toExecutable.addrOf 53 := hA.1
      subst hpc
      exact ih (i + 1) (by omega) hlt s' hA
    · exact K _ hD

end Inv

end Track4.Sp.Fn.UpdatecanSg
