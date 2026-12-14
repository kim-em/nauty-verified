import Track4.Sp.Fn.IsautomSgMark

/-!
# `isautom_sg`: the stamp overflow (`RESETMARKS1`'s `memset`)

`L409c10` (index 122): the stamp reached 32000. `vmark1_sz > 0` (it is at least `n > 0`), so
the `je` at index 124 (`cmpq $0, 0x8(%rsp)`, skip the `memset`) is not taken. Spill the live
registers, `memset(vmark1, 0, 2 * vmark1_sz)` (index 132); back at 133, reload them, stamp 1,
`jmp L409b7a` (index 64).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

section Ms
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

/-- The callee-saved registers through row `c` (kept by `memset`). -/
structure CS (c : Nat) (s : MachineData) : Prop where
  df : s.df = false
  rbp : s.regs.rbp.toBitVec = pp
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 c
  r15 : s.regs.r15.toBitVec.setWidth 8 = 0#8
  r13 : s.regs.r13.toBitVec.setWidth 8 = 1#8
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c)
  r14 : s.regs.r14.toBitVec = BitVec.ofNat 64 G.offsets[c]!

/-- The spilled registers in slots 3..7. -/
structure Spill (c : Nat) (vs : Nat → Int) : Prop where
  s3 : vs 3 = (BitVec.ofNat 64 G.offsets[perm[c]!]!).toInt
  s4 : vs 4 = L.v.toInt
  s5 : vs 5 = L.d.toInt
  s6 : vs 6 = L.e.toInt
  s7 : vs 7 = (BitVec.ofNat 64 n).toInt

/-- At the call of `memset(vmark1, 0, 2 * vmark1_sz)`. -/
def MsCall (c : Nat) (st : MachineState) : Prop :=
  st.pc = chunk053.toExecutable.addrOf 133 + -33517 ∧
    ∃ (vs : Nat → Int) (val0 : Nat) (mk : Nat → Int),
    LOk t G sg L perm b vs ∧ CS G pp c st.data ∧ Spill G L perm c vs ∧ RowF G perm c ∧
    st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 128 ∧
    st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .vmark1) ∧
    st.data.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧
    st.data.regs.rdx.toBitVec.toNat = 2 * (b .vmark1Sz).toNat ∧
    1 ≤ val0 ∧ val0 ≤ 32000 ∧
    st.data.dmem =⋆ CallMem t.regs.rsp.toBitVec (chunk053.toExecutable.addrOf 133) vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 122 to the `memset` call. -/
theorem ms_call_spec (c : Nat) (s : MachineData)
    (h : At122 t ra G sg L pp perm Z b c ⟨s, chunk053.toExecutable.addrOf 122⟩) :
    Eventually (step1 chunk053.toExecutable) (MsCall t ra G sg L pp perm Z b c)
      ⟨s, chunk053.toExecutable.addrOf 122⟩ := by
  obtain ⟨-, vs, val0, mk, hL, hR, hF, hrdi, hrdx, hM, hv1, hv2, hmem⟩ := h
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  have hn0 := hL.n0
  have hnc := hL.ncap
  have hcb := hL.mpb
  have hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 := hR.rsp
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [hL.s1, ofInt_ofBytes_toBytes 64 8 rfl]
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
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  obtain ⟨F7, g7⟩ := slot_load hmem (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g7 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm7 := slot_store hmem (i := 7) (by omega) (a := s.regs.rsp.toBitVec + 56#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r11.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 56#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = d7 at hm7 ⊢
  clear g7 F7 h1 F1 h2 F2
  obtain ⟨F6, g6⟩ := slot_load hm7 (i := 6) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g6 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm6 := slot_store hm7 (i := 6) (by omega) (a := s.regs.rsp.toBitVec + 48#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.rcx.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 48#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = d6 at hm6 ⊢
  clear g6 F6 hm7
  obtain ⟨F5, g5⟩ := slot_load hm6 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g5 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm5 := slot_store hm6 (i := 5) (by omega) (a := s.regs.rsp.toBitVec + 40#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r10.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 40#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = d5 at hm5 ⊢
  clear g5 F5 hm6
  obtain ⟨F4, g4⟩ := slot_load hm5 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g4 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm4 := slot_store hm5 (i := 4) (by omega) (a := s.regs.rsp.toBitVec + 32#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r9.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 32#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = d4 at hm4 ⊢
  clear g4 F4 hm5
  obtain ⟨F3, g3⟩ := slot_load hm4 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g3 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hm3 := slot_store hm4 (i := 3) (by omega) (a := s.regs.rsp.toBitVec + 24#64)
    (by rw [hR.rsp, cellAddr]; try bv_omega) s.regs.r8.toBitVec.toInt
  rw [storeInt_congr (a' := s.regs.rsp.toBitVec + 24#64) _ _ (by saddr)]
  generalize Mem.storeInt _ _ _ _ = d3 at hm3 ⊢
  clear g3 F3 hm4
  obtain ⟨bs, hbs, hc⟩ := Owned.elim (cret_load hm3)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r9
  have hr9 : r9 = t.regs.rsp.toBitVec - 128 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r9; subst hr9
  have hm4 := call_mem hm3 (chunk053.toExecutable.addrOf 133)
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨e9, e10, e11, e12, e13, e14⟩ := hL.sv
  refine .done _ ⟨rfl, _, val0, mk,
    { hL with
      sv := ⟨by simp [upd, e9], by simp [upd, e10], by simp [upd, e11], by simp [upd, e12],
        by simp [upd, e13], by simp [upd, e14]⟩
      s1 := by simp [upd, hL.s1]
      s2 := by simp [upd, hL.s2] },
    ⟨hR.df, hR.rbp, hR.r12, hR.r15, hR.r13, hR.rbx, hR.r14⟩,
    ⟨by simp [upd]; exact congrArg BitVec.toInt hR.r8, by simp [upd]; exact congrArg BitVec.toInt hR.r9,
      by simp [upd]; exact congrArg BitVec.toInt hR.r10,
      by simp [upd]; exact congrArg BitVec.toInt hR.rcx,
      by simp [upd]; exact congrArg BitVec.toInt hR.r11⟩, hF, rfl, hrdi, ?_, ?_, hv1, hv2, hm4⟩
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl, hL.s2, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Back from `memset` (index 133): reload the spilled registers, `vmark1 = memset(...)`, stamp
1, `jmp L409b7a`. -/
theorem ms_back_spec (c : Nat) (s : MachineData) (vs : Nat → Int) (val0 : Nat)
    (hL : LOk t G sg L perm b vs) (hC : CS G pp c s) (hS : Spill G L perm c vs) (hF : RowF G perm c)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120)
    (hrax : s.regs.rax.toBitVec = BitVec.ofInt 64 (b .vmark1)) (hv1 : 1 ≤ val0) (hv2 : val0 ≤ 32000)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) (fun _ => 0) (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) (At64 t ra G sg L pp perm Z b c)
      ⟨s, chunk053.toExecutable.addrOf 133⟩ := by
  obtain ⟨F3, g3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, g4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, g5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨F6, g6⟩ := slot_load hmem (i := 6) (by omega)
  obtain ⟨F7, g7⟩ := slot_load hmem (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g3 (by saddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g4 (by saddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g5 (by saddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g6 (by saddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq g7 (by saddr; rw [hrsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, vs, 1, val0, fun _ => 0, hL,
    ⟨hC.df, hrsp, hC.rbp, ?_, ?_, ?_, ?_, hC.r12, hC.r15, hC.r13, hC.rbx, hC.r14, ?_⟩, hF, hrax,
    rfl, Nat.le_refl _, by omega, fun _ _ => ⟨Int.le_refl _, by simp⟩, hv1, hv2, hmem⟩ <;>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, hS.s3, hS.s4, hS.s5, hS.s6, hS.s7, BitVec.ofInt_toInt]

end Ms
end Track4.Sp.Fn.IsautomSg
