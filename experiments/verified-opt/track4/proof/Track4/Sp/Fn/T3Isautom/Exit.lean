import Track4.Sp.Fn.T3Isautom.Defs

/-!
# `t3s_isautom`: the exits

`tru_spec` (111..112: `mov $1, %eax; jmp .Lia_ret`), `fls_spec` (113..114: `xor %eax, %eax`) to
`Ret`; `ret_spec` (115..122): `vmark1_val = %dx`, the five pops, `ret`: gcc's `Fin0` (returned
with HexGraphIso's answer, every mark at most the stored stamp, `MarksAt`'s bounds).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

theorem saved_regs {t : MachineData} {vs : Nat → Int} (h : SavedS t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 14)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 13)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 12)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 11)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 10)))) = t.regs.r15 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _⟩

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 8000000 in
theorem ret_spec (v0 : Nat) (res : Bool) (sd : MachineData)
    (h : Ret t ra G sg L pp perm Z b v0 res ⟨sd, iaProg.toExecutable.addrOf 115⟩) :
    Eventually (step1 iaProg.toExecutable) (Fin0 t ra G sg L pp perm Z b)
      ⟨sd, iaProg.toExecutable.addrOf 115⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hrax, hrdx, hM, hres, hmem⟩ := h
  obtain ⟨F1, h1⟩ := st_load hmem
  have hrsp := hX.rsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq h1 ?_
    simp only [address_size]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm := st_store_gen ra G sg L pp perm Z b hmem hV
    (by simp only [address_size]; decide) (w' := stp)
    (by rw [← UInt64.toNat_toBitVec, hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hM.st2; omega), toInt16 (by have := hM.st2; omega)])
  clear hV h1 F1 hmem
  have hm2 := body_mono (Y := XF G sg L pp perm Z b) ra (fun _ h => ⟨stp, mk, hM, h⟩) hm
  obtain ⟨F10, h10⟩ := slot_load hm2 (i := 10) (by omega)
  obtain ⟨F11, h11⟩ := slot_load hm2 (i := 11) (by omega)
  obtain ⟨F12, h12⟩ := slot_load hm2 (i := 12) (by omega)
  obtain ⟨F13, h13⟩ := slot_load hm2 (i := 13) (by omega)
  obtain ⟨F14, h14⟩ := slot_load hm2 (i := 14) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hm2
  obtain ⟨e14, e13, e12, e11, e10⟩ := saved_regs hK.sv
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h10 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h11 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h12 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h13 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq h14 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hX.df, ⟨e14, e13, e12, hX.r13, e11, e10⟩, ret_mem hm2⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · rw [← hres]; exact hrax

set_option maxHeartbeats 4000000 in
theorem tru_spec (v0 : Nat) (sd : MachineData)
    (h : ExitAt t ra G sg L pp perm Z b v0 111 true ⟨sd, iaProg.toExecutable.addrOf 111⟩) :
    Eventually (step1 iaProg.toExecutable) (Ret t ra G sg L pp perm Z b v0 true)
      ⟨sd, iaProg.toExecutable.addrOf 111⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hrdx, hM, hres, hmem⟩ := h
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, vs, stp, mk, hK, fxOf hX, rfl, hrdx, hM, hres, hmem⟩

set_option maxHeartbeats 4000000 in
theorem fls_spec (v0 : Nat) (sd : MachineData)
    (h : ExitAt t ra G sg L pp perm Z b v0 113 false ⟨sd, iaProg.toExecutable.addrOf 113⟩) :
    Eventually (step1 iaProg.toExecutable) (Ret t ra G sg L pp perm Z b v0 false)
      ⟨sd, iaProg.toExecutable.addrOf 113⟩ := by
  obtain ⟨-, vs, stp, mk, hK, hX, hrdx, hM, hres, hmem⟩ := h
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, vs, stp, mk, hK, fxOf hX, by simp (config := { zetaDelta := true }), hrdx, hM,
    hres, hmem⟩

end

end Track3.SpIsautom
