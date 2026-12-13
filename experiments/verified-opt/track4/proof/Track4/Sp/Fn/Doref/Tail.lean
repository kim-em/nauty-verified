import Track4.Sp.Fn.Doref.Slots

/-!
# `doref`: after `refproc`

From the return address `refRet` (index 76): `add $32, %rsp; test %rbx, %rbx; je L407750`. `rbx`
holds `invarproc`, `NULL` by the precondition, so the jump is taken and the `invarproc` block
(`call *%rbx` at `0x4075fa`, `memset` at `0x40761a`, the second `refproc` call at `0x40774a`,
`sortparallel` at `0x407817`) is not reached. `L407750: *qinvar = 0`, then the epilogue.

* `seg_tail`: from `refRet` to the `ret` into `doref`'s caller.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Fn.Doref

open Track4.Sparse Track4.Sp.NautyState
open Track4.Sp.IO (rip_addr ite_True' ite_False')

/-- An owned 4-byte cell at the front of `X`: its bytes. -/
theorem x_owned4_load {P : DP} {vs ws : Nat → Int} {Z : Mem 64 → Prop} {m : Mem 64} {a : BitVec 64}
    (h : m =⋆ Body P vs ws (Owned 4 a ⋆ Z)) :
    ∃ bs : List UInt8, bs.length = 4 ∧
      (m =⋆ Eq (bs.At a) ⋆ (Z ⋆ rest P vs ws (Owned 4 a ⋆ Z) 16)) := by
  have h1 : m =⋆ (Owned 4 a ⋆ Z) ⋆ rest P vs ws (Owned 4 a ⋆ Z) 16 := body_get h 16 (by decide)
  rw [sep_assoc] at h1
  exact Owned.elim h1

/-- A store into that cell. -/
theorem x_owned4_store {P : DP} {vs ws : Nat → Int} {Z : Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} (h : m =⋆ Body P vs ws (Owned 4 a ⋆ Z)) (v : Int) :
    m.storeInt a 4 v =⋆ Body P vs ws (cell 4 a v ⋆ Z) := by
  obtain ⟨bs, hbs, h1⟩ := x_owned4_load h
  rw [body_split _ _ _ _ 16 (by decide), rest_X P vs ws (Owned 4 a ⋆ Z)]
  show _ =⋆ (cell 4 a v ⋆ Z) ⋆ _
  rw [sep_assoc]
  exact Mem.storeInt_sep _ 4 _ _ m ⟨h1, hbs⟩ v

section Tail
attribute [local instance] chunk042_layout

/-- Returned into `doref`'s caller: `rsp` above the return address, the callee-saved registers
from the slots `ws 3 … ws 8`, `*qinvar = 0`. -/
def TailDone (P : DP) (s : MachineData) (vs ws : Nat → Int) (pq : BitVec 64) (Z : Mem 64 → Prop)
    (st : MachineState) : Prop :=
  st.pc = P.ra ∧ st.data.regs.rsp.toBitVec = P.r + 8 ∧ st.data.df = s.df ∧
  st.data.regs.rbx.toBitVec = BitVec.ofInt 64 (ws 3) ∧
  st.data.regs.rbp.toBitVec = BitVec.ofInt 64 (ws 4) ∧
  st.data.regs.r12.toBitVec = BitVec.ofInt 64 (ws 5) ∧
  st.data.regs.r13.toBitVec = BitVec.ofInt 64 (ws 6) ∧
  st.data.regs.r14.toBitVec = BitVec.ofInt 64 (ws 7) ∧
  st.data.regs.r15.toBitVec = BitVec.ofInt 64 (ws 8) ∧
  (st.data.dmem =⋆ Body P vs ws (cell 4 pq 0 ⋆ Z))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **From `refRet` to the `ret`.** -/
theorem seg_tail (P : DP) (s : MachineData) (vs ws : Nat → Int) (pq : BitVec 64)
    (Z : Mem 64 → Prop) (hrsp : s.regs.rsp.toBitVec = P.r - 168)
    (hrbx : s.regs.rbx.toBitVec = 0) (hw0 : ws 0 = pq.toInt)
    (hm : s.dmem =⋆ Body P vs ws (Owned 4 pq ⋆ Z)) :
    Eventually (step1 chunk042.toExecutable) (TailDone P s vs ws pq Z)
      ⟨s, chunk042.toExecutable.addrOf 76⟩ := by
  obtain ⟨F0, h0⟩ := ws_load hm (i := 0) (by omega)
  obtain ⟨bq, hbq, hq⟩ := x_owned4_load hm
  sym =>
  kstep 2
  tactic =>
  rename_i a1 _ tv _
  have ha1 : a1 = P.r - 136 := by
    simp (config := { zetaDelta := true }) only [hrsp, address_size, ofNat_toNat_u64]; bv_omega
  have htv : tv = 0#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.and_self, hrbx]
    try rfl
  clear_value a1 tv; subst ha1 htv
  have hc : (0#64 == BitVec.zero 64) = true := by decide
  simp only [hc, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_True']
  sym =>
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic => exact sep_at h0 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at hq ?_
    simp only [ofInt_bytes8, hw0, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, address_size]
    simp
  case h_len => exact hbq
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ Body P vs ws (cell 4 pq 0 ⋆ Z) := by
    rw [← hA]
    refine store_at ?_ (x_owned4_store hm 0)
    simp only [ofInt_bytes8, hw0, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, address_size]
    simp
  clear hA hq hbq bq h0 F0 hm
  obtain ⟨F3, h3⟩ := ws_load hm1 (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := ws_load hm1 (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := ws_load hm1 (i := 5) (by omega)
  obtain ⟨F6, h6⟩ := ws_load hm1 (i := 6) (by omega)
  obtain ⟨F7, h7⟩ := ws_load hm1 (i := 7) (by omega)
  obtain ⟨F8, h8⟩ := ws_load hm1 (i := 8) (by omega)
  have hr := cell_slot hm1 5 P.r P.ra.toBitVec.toInt (by decide) rfl
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at h3 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at h4 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at h5 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at h6 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at h7 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at h8 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at hr (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = P.r := by
    simp (config := { zetaDelta := true }) only [cellAddr, address_size, ofNat_toNat_u64]; bv_omega
  clear_value a8; subst ha8
  refine .done _ ⟨?_, rfl, rfl, ofInt_bytes8 _, ofInt_bytes8 _, ofInt_bytes8 _, ofInt_bytes8 _,
    ofInt_bytes8 _, ofInt_bytes8 _, hm1⟩
  show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 P.ra.toBitVec.toInt))) = P.ra
  rw [ofInt_bytes8, BitVec.ofInt_toInt, Int64.ofBitVec_toBitVec]

end Tail

end Track4.Sp.Fn.Doref
