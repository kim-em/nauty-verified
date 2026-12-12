import Track4.Fn.Search.Othernode.Entry

/-!
# `othernode0`: the existing `tcnode`, and the kill test

* `oseg_found` (index 14, `mov 0x8(%r14),%r13`): node `i`'s target cell when it exists.
* `oseg_kill` (`L40222a`, index 15, to index 19): `nauty_kill_request` is `0` in `bssOf`
  (`NautyStatics`), so the `jne` to `L402f95` (the `return -12` of a kill request) is not taken.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer tcell_load ofInt_ptr)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section Found
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
theorem c19a19 : chunk019.toExecutable.addrOf 19 = 0x40223a := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov 0x8(%r14),%r13` (index 14): node `i`'s target cell. -/
theorem oseg_found (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (i : Nat) (hi : i < chain.length) (Y : Mem 64 → Prop)
    (hr14 : s.regs.r14.toBitVec = chain[i].1)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun st' =>
      st'.pc = chunk019.toExecutable.addrOf 15 ∧ st'.data.dmem = s.dmem ∧
      st'.data.regs.rsp = s.regs.rsp ∧ st'.data.df = s.df ∧
      st'.data.regs.r13.toBitVec = chain[i].2.1 ∧
      st'.data.regs.rbx = s.regs.rbx ∧ st'.data.regs.r12 = s.regs.r12 ∧
      st'.data.regs.rbp = s.regs.rbp ∧ st'.data.regs.r14 = s.regs.r14)
      ⟨s, chunk019.toExecutable.addrOf 14⟩ := by
  obtain ⟨F, hF⟩ := tcell_load hi hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF (by rw [← hr14]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr chain[i].2.1))) = chain[i].2.1 := by
    rw [ofInt_bytes8, ofInt_ptr]
  simp only [hv]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40222a: mov nauty_kill_request,%r15d; test %r15d,%r15d; jne L402f95` (index 15 to 19):
the request is `0`, so the kill return is not reached. -/
theorem oseg_kill (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun st' =>
      st'.pc = chunk019.toExecutable.addrOf 19 ∧ st'.data.dmem = s.dmem ∧
      st'.data.regs = { s.regs with r15 := 0 } ∧ st'.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 15⟩ := by
  obtain ⟨fr, F, hF⟩ := NautyStatics.load hm .killRequest
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a19]
    exact sep_at hF (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .killRequest)
      (bssOf S n st nsp (chainHead chain) fr .killRequest))) = 0#32 := by
    rw [show nautyR.width .killRequest = 4 from rfl, show bssOf S n st nsp (chainHead chain) fr
      .killRequest = ((0 : Nat) : Int) from rfl, Track4.IO.ofInt_cell4]
  simp only [hv]
  sym =>
  kstep 2
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl⟩

end Found

end Track4.Search.Othernode
