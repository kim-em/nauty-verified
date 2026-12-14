import Track4.Sp.Fn.Search.Othernode.ChildG
import Track4.Sp.Fn.Search.Othernode.ChildH

/-!
# `othernode0`: the `longprune` call after the first child (index 424 to 364)

* `oseg_lp` (`L402884`, 424 to `longprune`'s entry): `rdx = workspace`, `rcx = fmptr`,
  `rdi = r13` (the target cell), `rsi = fixedpts`, `call longprune` (`r8d = m` from 361/421).
* `oseg_ds` (430 to 364): `doschreier` is `0` (`bssOf`), so the `je L4027a9` at `0x4028f9` is
  taken and the `pruneset` call at `0x402923` is **not reached**.
* `olp_proc`: in the process, `OAtW` at 424 to `OAtW` at 364 with the cell
  `longprune cl st.fixedpts st.autos`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv ofInt_ptr owned_pull chainOk_set')
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep)

section LP
attribute [local instance] chunk019_layout

theorem c19a426 : chunk019.toExecutable.addrOf 426 = 0x4028db := by decide +kernel
theorem c19a427 : chunk019.toExecutable.addrOf 427 = 0x4028e2 := by decide +kernel
theorem c19a429 : chunk019.toExecutable.addrOf 429 = 0x4028ec := by decide +kernel
theorem c19a431 : chunk019.toExecutable.addrOf 431 = 0x4028f7 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `longprune` call** (index 424 to `longprune`'s entry). -/
theorem oseg_lp (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 430 + 14767 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r13 ∧ t.data.regs.rsi.toBitVec = S.pF ∧
      t.data.regs.rdx.toBitVec = S.ws ∧
      t.data.regs.rcx.toBitVec = S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size)) ∧
      t.data.regs.r8 = s.regs.r8 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 430) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 80 (E.a - BitVec.ofNat 64 8) ⋆
        (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 80 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))))
      ⟨s, chunk019.toExecutable.addrOf 424⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [obody_call E 0 80 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 80 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 80 ⋆ Y))))) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .workspace
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .fmptr
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm1 .fixedpts
  have hm3 : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Reserve 80 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 80 ⋆
      (NautyStatics S ctx st pre nsp chain ⋆ Y))))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hm3
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a426]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a427]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a429]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 (0 + 8) := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 (0 + 8) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp] <;> bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  all_goals dsimp only
  all_goals simp (config := { zetaDelta := true }) only [
    show nautyR.width NautyF.workspace = 8 from rfl, show nautyR.width NautyF.fmptr = 8 from rfl,
    show nautyR.width NautyF.fixedpts = 8 from rfl,
    show bssOf S n st nsp (chainHead chain) fr1 NautyF.workspace = ptr S.ws from rfl,
    show bssOf S n st nsp (chainHead chain) fr2 NautyF.fmptr =
      ptr (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size))) from rfl,
    show bssOf S n st nsp (chainHead chain) fr3 NautyF.fixedpts = ptr S.pF from rfl,
    ofInt_bytes8, ofInt_ptr]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 430 to 364**: `doschreier` is `0`, so the `je L4027a9` is taken: the `pruneset` call
at `0x402923` is not reached. -/
theorem oseg_ds (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 364 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk019.toExecutable.addrOf 430⟩ := by
  obtain ⟨fr, F, h1⟩ := NautyStatics.load hm .doschreier
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a431]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z1 _
  have hz : z1 = 0#32 := by
    simp (config := { zetaDelta := true }) only [show bssOf S n st nsp (chainHead chain) fr
      NautyF.doschreier = 0 from rfl]
    decide
  clear_value z1; subst hz
  simp only [show ((0#32 : BitVec 32) == BitVec.zero 32) = true by decide, ↓reduceIte]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LP

section targets
set_option maxRecDepth 100000

/-- The return address of `call longprune` (index 429). -/
noncomputable abbrev olret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 430)

set_option maxHeartbeats 0 in
theorem olret_target : olret + 14767 = Fn.sparseLongprune := by
  rw [Fn.sparseLongprune, ← chunk036_addrOf' 0 (by decide)]
  decide +kernel

end targets

theorem mul16 (M k : Nat) : 16 * M * k = 8 * (2 * M * k) := by
  simp only [Nat.mul_assoc]; omega

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The `longprune` call** (index 424 to 364). -/
theorem olp_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hA : OAtW E S ctx false chain0 level nc Z tc tv1 cl st false tv s)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M) (hT : Tabs s)
    (hk : ∀ s1, OAtW E S ctx false chain0 level nc Z tc tv1
        (Hex.GraphIso.Nauty.longprune cl st.fixedpts st.autos) st false tv s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G ⟨⟨s1, chunk019.toExecutable.addrOf 364⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 424⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_lp E b s S ctx st false false chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hrbx1, hrbp1, h121, h131, h141,
    h151, hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, olret + 14767⟩, os, none⟩ : Proc)
  rw [olret_target]
  have hm2 : t1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (RetCell olret (E.a - BitVec.ofNat 64 8) ⋆ (Reserve 80 (E.a - BitVec.ofNat 64 8) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 80 ⋆ (Heap ⋆ Z)))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨hsi, hS, wf, ww, Q, hwf, hP, h500, hm3, hback⟩ := statics_lp hm2 hnd
  have hMl := hS.Mlt
  have hM1 := hS.M1
  have hwsl := hS.wsLt
  have hcw := hS.capWs
  rw [hnd2] at hm3
  have hF : t1.dmem =⋆ RetCell olret t1.regs.rsp.toBitVec ⋆ (Reserve 80 t1.regs.rsp.toBitVec ⋆
      (CellsAt 8 nd.2.1 (words tw) S.M ⋆ (CellsAt 8 S.pF (words wf) S.M ⋆
        (CellsAt 8 S.ws (words ww) (2 * S.M * st.autos.toList.length) ⋆
        (Q ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆
          (Low E 0 80 ⋆ (Heap ⋆ Z))))))))) := by
    rw [hrsp1, Array.length_toList]; exact fp_conv (by ac_rfl) hm3
  have hsz : 16 * S.M * st.autos.toList.length ≤ 8 * S.capD := by
    rw [Array.length_toList, mul16]
    have : 2 * S.M * st.autos.size ≤ 2 * wsPairs * S.M := by
      rw [Nat.mul_right_comm 2 wsPairs S.M]; exact Nat.mul_le_mul_left _ h500
    omega
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_longprune_spec cl st.fixedpts st.autos.toList
      tw wf ww S.M nd.2.1 S.pF S.ws _ olret))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, ?_, hrsi1, hrdx1, ?_, by rw [hr81]; exact hr8, hrep, hwf, hP,
      hM1, by omega, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdi1, hr13]
  · rw [hrcx1, mul16, Array.length_toList]
  rintro os' s2 ⟨⟨rfl, wt', hwt', hrsp2, hdf2, hsv2, hm4⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  rw [hrsp1, Array.length_toList] at hm4
  have hm5 := hback (words wt') (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
    (Reserve 80 (E.a - BitVec.ofNat 64 8) ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
    ((oframeR E.a).At b ⋆ (Low E 0 80 ⋆ (Heap ⋆ Z)))))) s2.dmem (fp_conv (by ac_rfl) hm4)
  have hlt : level - 1 < chain.length := (List.getElem?_eq_some_iff.1 hnd).1
  have hm6 : s2.dmem =⋆ NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words wt')) ⋆ (Heap ⋆ Z ⋆ ((oframeR E.a).At b ⋆
        Outer E)) := by
    have e := obody_call E 0 80 (by omega) hED' b (NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words wt')) ⋆ (Heap ⋆ Z))
    have h' : s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words wt')) ⋆ (Heap ⋆ Z))) := by
      rw [e]; exact fp_conv (by ac_rfl) hm5
    exact fp_conv (by ac_rfl) h'
  refine run019 (oseg_ds s2 S ctx st false false _ _ hm6) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, c1, c2, -, c4, c5, c6, c7, c8, c9, c10⟩ hT3
  simp only at hpc3 c1 c2 c4 c5 c6 c7 c8 c9 c10 hT3
  subst hpc3
  have hB3 : OBody E b (NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words wt')) ⋆ (Heap ⋆ Z)) t3 := by
    show t3.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [c10]; exact fp_conv (by ac_rfl) hm6
  rw [Array.toArray_toList] at hwt'
  refine hk t3 ⟨b, chain.set (level - 1) (nd.1, nd.2.1, words wt'), (nd.1, nd.2.1, words wt'), wt',
    List.getElem?_set_self hlt, chainOk_set' hok hnd _,
    (List.take_set_of_le (Nat.le_refl _)).trans htake, hB3, hsv,
    hbnc, hbret, hbtc, hbtt, hv08, hwt', rfl, htc0, htcn,
    by rw [c1, hrsp2, hrsp1]; bv_omega, by rw [c2, hdf2], by rw [c7, s13, h131]; exact hr13,
    by rw [c8, s14, h141]; exact hr14, by rw [c5, sbp, hrbp1]; exact hrbp,
    by rw [c4, sbx, hrbx1]; exact hrbx,
    by rw [c6, s12, h121]; exact hr12, by rw [c9, s15, h151]; exact hr15⟩ hT3

end P

end Track4.Sp.Search.Othernode
