import Track4.Fn.Search.Othernode.Ret

/-!
# `othernode0`: the `usercanonproc` test after a better leaf's install (index 186)

`oseg_uc`: `usercanonproc` is `0` (`bssOf`), so the `je` at `0x4024ee` goes to `L4025e4` (248, the
prune tail) and the call at `0x402560` is not reached. The `v08` slot gets `rax` (a dead store).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a187 : chunk019.toExecutable.addrOf 187 = 0x4024e9 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `0x4024e1` (186): `usercanonproc = 0`, so the `je` to `L4025e4` (248) is taken and the call
at `0x402560` is not reached (the dead `v08 := rax` store happens first). -/
theorem oseg_uc (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hB : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 248 ∧
      OBody E (setF b .v08 s.regs.rax.toBitVec.toInt) (NautyStatics S ctx st pre nsp chain ⋆ Y)
        t.data ∧
      t.data.regs = s.regs ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 186⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) :=
    hB
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .usercanonproc
  obtain ⟨F0, h0⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .v08⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a187]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d fl
  have hz : fl.zf = true := by
    simp (config := { zetaDelta := true }) only [show nautyR.width .usercanonproc = 8 from rfl,
      show bssOf S n st nsp (chainHead chain) fr1 .usercanonproc = 0 from rfl]
    rfl
  clear_value d fl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h0 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm
  have hB' : dm =⋆ (oframeR E.a).At (setF b .v08 s.regs.rax.toBitVec.toInt) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    exact store_at (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
      (obody_store hB .v08 _)
  sym =>
  kstep 1
  tactic =>
  simp only [hz, ite_true]
  exact .done _ ⟨rfl, hB', rfl, rfl⟩

end C
end Track4.Search.Othernode
