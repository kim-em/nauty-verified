import Track4.Fn.Search.Othernode.Newlevel

/-!
# `othernode0`: the return block (`L402580`/`L402584`, indices 217 and 219 to the `ret`)

* `oseg_ret` (219): `eax := ret slot`, `add $0x58,%rsp`, six `pop`s, `ret`: back at `E.ra`
  with `SysV.Ret E.D X` (the frame and the stack outside it are the caller's reservation again,
  `oret_mem`), the callee-saved registers restored from `OSaved`.
* `oseg_ret217` (217): `ret slot := eax` first (`eax` survives).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val reserve_split)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- The frame, the stack outside it and `X` are the caller's reservation again. -/
theorem oret_mem (E : Env) (b : OP → Int) (X : Mem 64 → Prop) {m : Mem 64}
    (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64) (h : m =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X)) :
    m =⋆ Owned 8 E.r ⋆ (Reserve E.D E.r ⋆ X) := by
  rw [reserve_split _ hD hD']
  unfold Outer at h
  have h' : m =⋆ Owned 136 E.a ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆
      Owned 8 E.r) ⋆ X) :=
    sep_mono (fun _ h => oowned_of_frame h) (fun _ h => sep_mono (fun _ h => sep_mono
      (fun _ h => h) (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) h) (fun _ h => h) h) h
  have e : (Owned 136 E.a ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ Owned 8 E.r) ⋆ X)) =
      (Owned 8 E.r ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ Owned 136 (E.r - 136#64)) ⋆
        X)) := by ac_rfl
  rw [← e]; exact h'

theorem osaved_reg {x : UInt64} {v : Int} (h : v = x.toBitVec.toInt) :
    ({ toBitVec := BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v)) } : UInt64) = x := by
  rw [ofInt_bytes8, h, BitVec.ofInt_toInt]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The return block** `L402584` (219): `eax := ret slot`, `add $0x58,%rsp`, the six `pop`s
and `ret`, back to the caller under SysV with its reservation. -/
theorem oseg_ret (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false) (hB : OBody E b X s)
    (hsv : OSaved E b) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = E.ra ∧ SysV.Ret E.D X E.ra E.t t.data ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (b .ret))
      ⟨s, chunk019.toExecutable.addrOf 219⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hB
  obtain ⟨F0, h0⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .ret⟩
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sRbx⟩
  obtain ⟨F2, h2⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sRbp⟩
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sR12⟩
  obtain ⟨F4, h4⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sR13⟩
  obtain ⟨F5, h5⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sR14⟩
  obtain ⟨F6, h6⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .sR15⟩
  have hr : s.dmem =⋆ RetCell E.ra E.r ⋆
      ((oframeR E.a).At b ⋆ (Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ X)) := by
    unfold Outer at hm0; exact fp_conv (by ac_rfl) hm0
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h0 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic =>
    exact sep_at h1 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h4 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h5 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h6 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hr (by (try simp (config := { zetaDelta := true }) only [hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨osaved_reg hsv.rbx, osaved_reg hsv.rbp, osaved_reg hsv.r12,
    osaved_reg hsv.r13, osaved_reg hsv.r14, osaved_reg hsv.r15⟩, oret_mem E b X hD hD' hm0⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 E.ra.toBitVec.toInt))) = E.ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (b .ret))))) = _
    rw [sw32_64, Track4.ofInt_ofBytes_toBytes 32 4 rfl]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402580` (217): `ret slot := eax`, then the return block. -/
theorem oseg_ret217 (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData)
    (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64) (w : BitVec 32)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false) (hB : OBody E b X s)
    (hsv : OSaved E b) (hrax : s.regs.rax.toBitVec.setWidth 32 = w) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = E.ra ∧ SysV.Ret E.D X E.ra E.t t.data ∧ t.data.regs.rax.toBitVec.setWidth 32 = w)
      ⟨s, chunk019.toExecutable.addrOf 217⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := hB
  obtain ⟨F0, h0⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm0 .ret⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h0 (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm
  have hB' : dm =⋆ (oframeR E.a).At (setF b .ret (BitVec.ofNat 32 s.regs.rax.toNat).toInt) ⋆
      (Outer E ⋆ X) := by
    rw [← hA]
    exact store_at (by (try simp (config := { zetaDelta := true }) only [OP.off, hrsp]); first | daddr | bv_omega)
      (obody_store hB .ret _)
  refine eventually_weaken _ _ _ _ (fun t ht => ⟨ht.1, ht.2.1, ?_⟩)
    (oseg_ret E _ X _ hD hD' hrsp hdf hB' (hsv.set _ (by decide)))
  rw [ht.2.2, setF_self, BitVec.ofInt_toInt, ← hrax, ← BitVec.ofNat_toNat]; rfl
end C


end Track4.Search.Othernode
