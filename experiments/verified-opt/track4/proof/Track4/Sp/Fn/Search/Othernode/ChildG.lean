import Track4.Sp.Fn.Search.Othernode.RetC
import Track4.Sp.Fn.Search.Firstpath.SpProc

/-!
# `othernode0`: the `shortprune` call (index 412 to 421)

* `oseg_sp` (`L402848`, 412 to `shortprune`'s entry): `rax = m`, `rdi = r13` (the target cell),
  `rsi = fmptr`, `needshortprune = 0`, `rdx = m`, `rsi -= 8 m`, `call shortprune`.
* `osp_proc`: in the process, `OAtW … true` at 412 to `OAtW … false` at 421 with the cell
  intersected with the last stored pair's `mcr` (and the chain node's words replaced).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv ofInt_ptr owned_pull storeInt_val shl3_ofNat
  statics_sp mcr_addr chainOk_set')
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep)

section SP
attribute [local instance] chunk019_layout

theorem c19a414 : chunk019.toExecutable.addrOf 414 = 0x40289f := by decide +kernel
theorem c19a416 : chunk019.toExecutable.addrOf 416 = 0x4028a9 := by decide +kernel
theorem c19a417 : chunk019.toExecutable.addrOf 417 = 0x4028b3 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `shortprune` call** (index 412 to `shortprune`'s entry). -/
theorem oseg_sp (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre true chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 421 + 14542 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r13 ∧
      t.data.regs.rsi.toBitVec = S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size)) -
        BitVec.ofNat 64 (8 * S.M) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 421) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆
        (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre false chain ⋆ Y)))))))
      ⟨s, chunk019.toExecutable.addrOf 412⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre true chain ⋆ Y)) := hm
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre true chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))))) :=
    fp_conv (by ac_rfl) hm0
  have hsi := (NautyStatics.open hm1).1
  have hS := (NautyStatics.open hm1).2.1
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .fmptr
  obtain ⟨fr3, F3, h3⟩ := NautyStatics.load hm1 .needshortprune
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a414]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a416]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a417]
    exact sep_at h3 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx st pre false chain ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))))) := by
    rw [← hA]
    refine storeInt_val (v' := ((if false = true then 1 else 0 : Int))) ?_ ?_
    · rfl
    simp only [address_size, rip_addr, c19a417]
    exact store_at (by decide) (NautyStatics.store hm1 .needshortprune _ hsi
      (fun fr => ⟨fr, bssOf_setF_needshortprune false⟩) rfl)
  have hm3 : dm1 =⋆ Owned 8 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (0 + 8)) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆
      (NautyStatics S ctx st pre false chain ⋆ Y))))) := fp_conv (by ac_rfl) hm2
  obtain ⟨bs, hl, h0⟩ := owned_pull hm3
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hc
  simp only [show ((3:Nat) == 0) = false from rfl, show ((3:Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, ite_true]
  sym =>
  kstep 1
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
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  all_goals dsimp only
  all_goals simp (config := { zetaDelta := true }) only [show nautyR.width NautyF.m = 4 from rfl,
    show nautyR.width NautyF.fmptr = 8 from rfl,
    show bssOf S n st true (chainHead chain) fr1 NautyF.m = (S.M : Int) from rfl,
    show bssOf S n st true (chainHead chain) fr2 NautyF.fmptr =
      ptr (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size))) from rfl,
    ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast,
    signExtend_ofNat32' (show S.M < 2 ^ 31 by have := hS.Mlt; omega), ofInt_ptr,
    Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq,
    shl3_ofNat (show S.M < 2 ^ 31 by have := hS.Mlt; omega)]
  have hMl := hS.Mlt
  all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

end SP

section targets
set_option maxRecDepth 100000

/-- The return address of `call shortprune` (index 420). -/
noncomputable abbrev osret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 421)

set_option maxHeartbeats 0 in
theorem osret_target : osret + 14542 = Fn.sparseShortprune := by
  rw [Fn.sparseShortprune, ← chunk034_addrOf' 0 (by decide)]
  decide +kernel

end targets

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **The `shortprune` call** (index 412 to 421). -/
theorem osp_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop) (tc : Int) (tv1 : Nat)
    (cl : VSet n) (st : Search n) (tv : Nat) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hK : 0 < st.autos.size)
    (hA : OAtW E S ctx false chain0 level nc Z tc tv1 cl st true tv s) (hT : Tabs s)
    (hk : ∀ s1, OAtW E S ctx false chain0 level nc Z tc tv1
        (cl.inter st.autos[st.autos.size - 1]!.2) st false tv s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G ⟨⟨s1, osret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 412⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbret, hbtc, hbtt, hv08, hrep, hnd2,
    htc0, htcn, hrsp, hdf, hr13, hr14, hrbp, hrbx, hr12, hr15⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_sp E b s S ctx st false chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrbx1, hrbp1, h121, h131, h141, h151,
    hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step sparseImage) G (⟨⟨t1, osret + 14542⟩, os, none⟩ : Proc)
  rw [osret_target]
  have hm2 : t1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (RetCell osret (E.a - BitVec.ofNat 64 8) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆
      (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨hsi, hS, w2, Q, hw2, hm3, hback⟩ := statics_sp hm2 hnd hK
  have hMl := hS.Mlt
  rw [hnd2] at hm3
  have hF : t1.dmem =⋆ RetCell osret t1.regs.rsp.toBitVec ⋆ (Reserve 0 t1.regs.rsp.toBitVec ⋆
      (CellsAt 8 nd.2.1 (words tw) S.M ⋆
        CellsAt 8 (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) (words w2) S.M ⋆
        (Q ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z))))))) := by
    rw [hrsp1]; exact fp_conv (by ac_rfl) hm3
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_shortprune_spec tw w2 S.M nd.2.1
      (cellAddr 8 S.ws (2 * S.M * (st.autos.size - 1) + S.M)) _ osret))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, ?_, ?_, hrdx1, by omega⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdi1, hr13]
  · rw [hrsi1, mcr_addr _ _ _ hK]
  rintro os' s2 ⟨⟨rfl, hrsp2, hdf2, hsv2, hm4⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  rw [hrsp1] at hm4
  have hm5 := hback (words fun i => tw i &&& w2 i) (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
    (Reserve 0 (E.a - BitVec.ofNat 64 8) ⋆ (Owned 0 (E.a - BitVec.ofNat 64 0) ⋆
    ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (Heap ⋆ Z)))))) s2.dmem (fp_conv (by ac_rfl) hm4)
  have hlt : level - 1 < chain.length := (List.getElem?_eq_some_iff.1 hnd).1
  have hB2 : OBody E b (NautyStatics S ctx st false false
      (chain.set (level - 1) (nd.1, nd.2.1, words fun i => tw i &&& w2 i)) ⋆ (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 0 (by omega) hED']
    exact fp_conv (by ac_rfl) hm5
  refine hk s2 ⟨b, chain.set (level - 1) (nd.1, nd.2.1, words fun i => tw i &&& w2 i),
    (nd.1, nd.2.1, words fun i => tw i &&& w2 i), fun i => tw i &&& w2 i,
    List.getElem?_set_self hlt, chainOk_set' hok hnd _,
    (List.take_set_of_le (Nat.le_refl _)).trans htake, hB2, hsv,
    hbnc, hbret, hbtc, hbtt, hv08, NautyVerified.Spec.setRep_inter hrep hw2, rfl, htc0, htcn,
    by rw [hrsp2, hrsp1]; bv_omega, hdf2, by rw [s13, h131]; exact hr13,
    by rw [s14, h141]; exact hr14, by rw [sbp, hrbp1]; exact hrbp, by rw [sbx, hrbx1]; exact hrbx,
    by rw [s12, h121]; exact hr12, by rw [s15, h151]; exact hr15⟩ hT2

end P

end Track4.Sp.Search.Othernode
