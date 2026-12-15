import Track4.Sp.Fn.T3Distvals.Entry
import Track4.Sp.Fn.T3Distvals.Loop

/-!
# `t3s_distvals`: the exit and the whole body (any layout)

`exit_spec` (89 to 95: the five `pop`s and `ret`); `body_spec`: from the entry with
`DistvalsC`'s precondition to the return with its post (`DvDone`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

/-! gcc's proof's memory conversions (copied from `Track4.Sp.Fn.Distvals`, not imported). -/

theorem body_dx' {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {R : Mem 64 → Prop} {m : Mem 64} {r : BitVec 64}
    {vs : Nat → Int} {ra : Int64}
    (h : m =⋆ BodyMem r vs ra (DistvalsMem G sg L pd D dcap qSz q R)) :
    SgBounds sg L n G.neighbors.size ∧ 0 ≤ qSz ∧ (qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47)) ∧
      ∃ Qm, m =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R) := by
  unfold BodyMem Fr at h ⊢
  obtain ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', h5, h6⟩ := h
  obtain ⟨hb, hq0, hqb, Qm, hX⟩ := dx_of_mem h6
  exact ⟨hb, hq0, hqb, Qm, m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', h5, hX⟩

theorem body_back' {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pd : BitVec 64}
    {D : Nat → Int} {dcap : Nat} {qSz q : Int} {Qm : Nat → Int} {R : Mem 64 → Prop} {m : Mem 64}
    {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    (hb : SgBounds sg L n G.neighbors.size) (hq0 : 0 ≤ qSz)
    (hqb : qSz.toNat = 0 ∨ (0 ≤ q ∧ q + 4 * qSz.toNat ≤ 2 ^ 47))
    (h : m =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R)) :
    m =⋆ BodyMem r vs ra (DistvalsMem G sg L pd D dcap qSz q R) := by
  unfold BodyMem Fr at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => mem_of_dx hb hq0 hqb h) h) h) h

variable [WellFormedLayout dvProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 89 to 95: the five `pop`s and `ret`. -/
theorem exit_spec (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (vs : Nat → Int)
    (hsl : SavedT t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40) (hdf : s.df = false)
    (hr15 : s.regs.r15 = t.regs.r15)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 dvProg.toExecutable) (DvDone t X ra)
      ⟨s, dvProg.toExecutable.addrOf 89⟩ := by
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e5, e4, e3, e2, e1⟩ := hsl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, hr15⟩, ret_mem hmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · rw [e5]; exact ofInt_toInt_bytes _
  · rw [e4]; exact ofInt_toInt_bytes _
  · rw [e3]; exact ofInt_toInt_bytes _
  · rw [e2]; exact ofInt_toInt_bytes _
  · rw [e1]; exact ofInt_toInt_bytes _

/-- **The body of `t3s_distvals`**, for any placement of the code: from the entry to the return
with `DistvalsC`'s post. -/
theorem body_spec (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (R : Mem 64 → Prop)
    (hcall : SysV.Call distvalsD (DistvalsMem G sg L pd D dcap qSz q R) ra t)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0)
    (hrdx : t.regs.rdx.toBitVec = pd) (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hv0 : v0 < n) (hnd : n ≤ dcap) (hnq : (n : Int) ≤ qSz) (hpd : pd.toNat + 4 * dcap ≤ 2 ^ 47) :
    Eventually (step1 dvProg.toExecutable)
      (DvDone t (DistvalsMem G sg L pd (distvalsOut G v0 D) dcap qSz q R) ra)
      ⟨t, dvProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, hm0⟩ := entry_mem hmem
  obtain ⟨hb, hq0, hqb, Qm, hm1⟩ := body_dx' hm0
  have hn := hb.nlt
  have hn0 := hb.n0
  have hnde := hb.ndeLt
  have hnq' : n ≤ qSz.toNat := (Int.le_toNat hq0).mpr hnq
  have hq : qSz < 2 ^ 47 := by
    rcases hqb with h | h
    · omega
    · omega
  refine entry_spec t ra G sg L pd D dcap qSz q Qm R _ vs0 hm1 hrdi hdf hrdx hrcx hn hn0 hnq hq0 hq
    fun vs s hsav hB hrc hrs hm => ?_
  refine fill_spec (v0 := v0) hv0 hnd hnq' hn ?_ s hB (by rw [hrc]; exact hrcx)
    (by rw [hrs]; exact hrsi) hm
  intro s' Qm' hH hm' hQ
  refine oloop hn hnd hnq' hnde (NautyVerified.Proofs.Sparse.Distvals.run
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) n (NautyVerified.Proofs.Sparse.Distvals.start n v0))
    (fun s2 Qm2 hB2 hm2 => ?_) (n - 0) _ Qm' s' rfl hH hm' hQ
    (NautyVerified.Proofs.Sparse.Distvals.good_start hv0)
    (by simp [NautyVerified.Proofs.Sparse.Distvals.start]) rfl
  rw [← out_eq] at hm2
  exact exit_spec t _ ra vs hsav s2 hB2.rsp hB2.df hB2.r15 (body_back' hb hq0 hqb hm2)

end Track4.Sp.Fn.Distvals.T3
