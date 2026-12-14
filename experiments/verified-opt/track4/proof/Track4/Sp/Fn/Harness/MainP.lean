import Track4.Sp.Fn.Harness.MainO

/-!
# The sparse `main` (chunk 0): the `sparsenauty` call, in the process (idx 145..159)

* `low_sn`: `main`'s `Low` cut for `sparsenauty`'s argument slot, return address and need.
* `sn_seg` (step1, 145..158): `snA_seg`, `snB_seg`, to `sparsenauty`'s entry.
* `sn_call`: from `addrOf 145` to the return at `addrOf 159` (`rsp = sp - 16`), through
  `SparsenautyC` (the hypothesis `hSN`), with `SnOut` and `main`'s frame.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Sp.Fn.Harness.Entry
open Track4.SparseDispatch (SgLoc SgAt CanonSgAt SgInitAt NausparseAt)

theorem low_sn (n : Nat) (R : BitVec 64) (hn : n ≤ 65536) :
    Low n R = Owned 8 (R - 24) ⋆ (Owned 8 (R - 16) ⋆ Reserve (sparsenautyStack n) (R - 24)) := by
  have hL := mainStackS_lt hn
  have h1 : 16 ≤ mainStackS n - 384 := by simp only [mainStackS]; omega
  rw [Low, reserve_cut (mainStackS n - 384) 16 (R - 8) h1 (by omega),
    show R - 8 - BitVec.ofNat 64 16 = R - 24 by bv_omega,
    show mainStackS n - 384 - 16 = sparsenautyStack n by simp only [mainStackS]; omega]
  have h16 : Reserve 16 (R - 8) = Owned 8 (R - 24) ⋆ Owned 8 (R - 16) := by
    rw [Reserve, show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 _ _ (by omega)]
    rw [show R - 8 - BitVec.ofNat 64 (8 + 8) = R - 24 by bv_omega,
      show R - 24 + BitVec.ofNat 64 8 = R - 16 by bv_omega]
  rw [h16]; ac_rfl

section SnP
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
/-- idx 145..158 (step1): the `sparsenauty` call's setup, to `sparsenauty`'s entry. -/
theorem sn_seg (R : BitVec 64) (p4 : Nat) (Z : Mem 64 → Prop) (s : MachineData)
    (hR47 : R.toNat + 224 ≤ 2 ^ 47) (hp4 : p4 < 2 ^ 63)
    (hsp : s.regs.rsp.toBitVec = R) (hdf : s.df = false)
    (hm : s.dmem =⋆ cell 8 (R + 32) (p4 : Int) ⋆ (optR.At optInit ⋆ (Owned 8 (R - 16) ⋆
      (Owned 8 (R - 24) ⋆ Z)))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 159 + 49913 ∧
        st.data.regs.rsp.toBitVec = R - 24 ∧ st.data.df = false ∧
        st.data.regs.rdi.toBitVec = R + 64 ∧ st.data.regs.rsi = s.regs.rbx ∧
        st.data.regs.rdx = s.regs.r12 ∧ st.data.regs.rcx.toBitVec = BitVec.ofNat 64 p4 ∧
        st.data.regs.r8.toBitVec = optA ∧ st.data.regs.r9.toBitVec = R + 224 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r12 = s.regs.r12 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 159) (R - 24) ⋆
          (cell 8 (R + 32) (p4 : Int) ⋆
          (optR.At (setF (setF (setF (setF optInit .getcanon 1) .defaultptn 0) .userautomproc
            emitGeneratorA) .outfile (ptr dummyfileA)) ⋆
          (cell 8 (R - 16) (ptr (R + 144)) ⋆ Z)))))
      ⟨s, chunk000.toExecutable.addrOf 145⟩ := by
  have hmA : s.dmem =⋆ optR.At optInit ⋆ (Owned 8 (s.regs.rsp.toBitVec - 16) ⋆
      (cell 8 (R + 32) (p4 : Int) ⋆ (Owned 8 (R - 24) ⋆ Z))) := by
    rw [hsp]; exact sep_eqv (by ac_rfl) hm
  refine eventually_trans _ _ _ _ (snA_seg s optInit _ (by rw [hsp]; exact hR47) hmA) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hsi1, hdx1, h81, hbx1, -, h121, -, -, -, hm1⟩
  simp only at hpc1 hsp1 hdf1 hsi1 hdx1 h81 hbx1 h121 hm1
  subst hpc1
  clear hmA
  rw [hsp] at hsp1 hm1
  have hmB : s1.dmem =⋆ cell 8 (s1.regs.rsp.toBitVec + 48) (p4 : Int) ⋆
      (optR.At (setF optInit .getcanon 1) ⋆ (Owned 8 (s1.regs.rsp.toBitVec - 8) ⋆
      (cell 8 (R - 16) (ptr (R + 144)) ⋆ Z))) := by
    rw [hsp1, show R - 16 + 48 = R + 32 by bv_omega, show R - 16 - 8 = R - 24 by bv_omega]
    exact sep_eqv (by ac_rfl) hm1
  refine eventually_weaken _ _ _ _ ?_ (snB_seg s1 p4 _ _ hp4 hmB)
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hdx2, h82, hsi2, hcx2, h92, hdi2, hbx2, -, h122, -, -, -, hm2⟩
  simp only at hpc2 hsp2 hdf2 hdx2 h82 hsi2 hcx2 h92 hdi2 hbx2 h122 hm2 ⊢
  rw [hsp1, show R - 16 - 8 = R - 24 by bv_omega, show R - 16 + 48 = R + 32 by bv_omega] at hm2
  rw [hsp1] at hsp2 h92 hdi2
  refine ⟨hpc2, by rw [hsp2]; bv_omega, by rw [hdf2, hdf1, hdf], by rw [hdi2]; bv_omega,
    by rw [hsi2, hsi1], by rw [hdx2, hdx1], hcx2, by rw [h82, h81], by rw [h92]; bv_omega,
    by rw [hbx2, hbx1], by rw [h122, h121], hm2⟩

theorem snTail_frame {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (pl pp po pc sb : BitVec 64)
    (out : List (Nat × List UInt8)) (O : List UInt8) (F Q : Mem 64 → Prop) :
    (SnTail G pl pp po pc sb out O (Heap ⋆ F) ⋆ Q) = SnTail G pl pp po pc sb out O (Heap ⋆ (Q ⋆ F)) := by
  simp only [SnTail]; ac_rfl

theorem snOut_frame {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
    (pl po sb pc : BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8)
    (F Q : Mem 64 → Prop) :
    SnOut G sg L pl po sb pc out O (Heap ⋆ (Junk ⋆ (Q ⋆ F))) =
      (SnOut G sg L pl po sb pc out O (Heap ⋆ (Junk ⋆ F)) ⋆ Q) := by
  simp only [SnOut]; ac_rfl

set_option maxHeartbeats 20000000 in
/-- idx 145..158 and the `sparsenauty` call, in the process: from `addrOf 145` to its return at
`addrOf 159` (`rsp = sp - 16`), with `SnOut` and `main`'s frame. `hSN` is `sparse_main_spec`'s
premise. -/
theorem sn_call {P : Proc → Prop} {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k)
    (hSN : ∀ {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (sg : BitVec 64) (L : SgLoc)
      (pl pp po sb pc : BitVec 64) (outf : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64),
      SparsenautyC G sg L pl pp po sb pc outf O R ra)
    (R : BitVec 64) (hal : R.toNat % 16 = 0) (hR47 : R.toNat + 224 ≤ 2 ^ 47)
    (L : SgLoc) (p2 p3 p4 : Nat) (O : List UInt8) (F : Mem 64 → Prop) (os : OS) (s : MachineData)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hp2z : 4 ≤ p2) (hp2 : p2 + 4 * n ≤ 2 ^ 47)
    (hp3 : p3 + 4 * n ≤ 2 ^ 47) (hp4 : p4 + 4 * n ≤ 2 ^ 47)
    (hsp : s.regs.rsp.toBitVec = R) (hdf : s.df = false) (htt : TT s)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2) (h12 : s.regs.r12.toBitVec = BitVec.ofNat 64 p3)
    (hm : s.dmem =⋆ cell 8 (R + 32) (p4 : Int) ⋆ (Low n R ⋆ (optR.At optInit ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆
      (SgAt (R + 64) L G.graph ⋆ SnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3)
        (BitVec.ofNat 64 p4) (R + 144) (R + 224) os.out O (Heap ⋆ F))))))))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = R - 16 → s'.df = false →
      s'.regs.rbx = s.regs.rbx → TT s' →
      (s'.dmem =⋆ Owned 8 (R - 16) ⋆ (Owned 8 (R - 24) ⋆ (Reserve (sparsenautyStack n) (R - 24) ⋆
        (cell 8 (R + 32) (p4 : Int) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
        SnOut G (R + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (R + 224) (R + 144) os'.out O
          (Heap ⋆ (Junk ⋆ F))))))))) →
      Eventually (Proc.step sparseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 159⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 145⟩, os, none⟩ := by
  rw [low_sn n R hn] at hm
  generalize hZ : (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
      (NausparseAt 0 0 ⋆ (SgAt (R + 64) L G.graph ⋆ SnTail G (BitVec.ofNat 64 p2)
      (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (R + 144) (R + 224) os.out O (Heap ⋆ F))))))) = Z at hm
  have hm0 : s.dmem =⋆ cell 8 (R + 32) (p4 : Int) ⋆ (optR.At optInit ⋆ (Owned 8 (R - 16) ⋆
      (Owned 8 (R - 24) ⋆ (Reserve (sparsenautyStack n) (R - 24) ⋆ Z)))) :=
    sep_eqv (by ac_rfl) hm
  clear hm
  have hseg := chunk000_eventually' (sn_seg R p4 _ s hR47 (by omega) hsp hdf hm0)
  rw [← sparseImage_exe] at hseg
  refine lift_tt hseg htt ?_
  rintro ⟨t, pct⟩ ⟨hpc, htsp, htdf, hdi, hsi, hdx, hcx, h8, h9, htbx, ht12, htm⟩ htt1
  simp only at hpc htsp htdf hdi hsi hdx hcx h8 h9 htbx ht12 htm htt1 ⊢
  subst hpc
  subst hZ
  rw [c0_sn159]
  have hmem : t.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 159) t.regs.rsp.toBitVec ⋆
      (Reserve (sparsenautyStack n) t.regs.rsp.toBitVec ⋆ SnMem G t.regs.rsp.toBitVec (R + 64) L
        (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (R + 144) (R + 224)
        (ptr dummyfileA) os.out O (cell 8 (R + 32) (p4 : Int) ⋆ F)) := by
    rw [htsp]
    have h1 : t.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 159) (R - 24) ⋆
        (cell 8 (R + 32) (p4 : Int) ⋆ (OptsAt (ptr dummyfileA) ⋆
        (cell 8 (R - 16) (ptr (R + 144)) ⋆ (Reserve (sparsenautyStack n) (R - 24) ⋆
        (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆
        (NausparseAt 0 0 ⋆ (SgAt (R + 64) L G.graph ⋆ SnTail G (BitVec.ofNat 64 p2)
        (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (R + 144) (R + 224) os.out O (Heap ⋆ F))))))))))) :=
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => sep_mono (fun _ h => opts_main h) (fun _ h => h) h) h) htm
    unfold SnMem SArgs ArgPtr
    rw [show R - 24 + 8 = R - 16 by bv_omega, ← snTail_frame]
    generalize OptsAt (ptr dummyfileA) = OP at h1 ⊢
    exact sep_eqv (by ac_rfl) h1
  have hpl : (BitVec.ofNat 64 p2).toNat = p2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpp : (BitVec.ofNat 64 p3).toNat = p3 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpo : (BitVec.ofNat 64 p4).toNat = p4 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ProcSpec.call (hSN G (R + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4)
    (R + 224) (R + 144) (ptr dummyfileA) O (cell 8 (R + 32) (p4 : Int) ⋆ F)
    (chunk000.toExecutable.addrOf 159))
    ⟨⟨?_, htdf, hmem⟩, hdi, by rw [hsi, hbx], by rw [hdx, h12], hcx, h8, h9, htt1, hn0, hn,
      by rw [hpl]; exact hp2z, by rw [hpl]; exact hp2, by rw [hpp]; exact hp3, by rw [hpo]; exact hp4,
      ?_, ?_⟩ ?_
  · show t.regs.rsp.toBitVec.toNat % 16 = 8
    rw [htsp]; bv_omega
  · intro h; have := congrArg BitVec.toNat h; simp at this; bv_omega
  · bv_omega
  rintro os' s' ⟨-, ⟨hsp', hdf', hsav, hm'⟩, htt'⟩
  rw [htsp, snOut_frame] at hm'
  unfold SArgs ArgPtr at hm'
  rw [show R - 24 + 8 = R - 16 by bv_omega] at hm'
  have h2 : s'.dmem =⋆ cell 8 (R - 16) (ptr (R + 144)) ⋆ (Owned 8 (R - 24) ⋆
      (Reserve (sparsenautyStack n) (R - 24) ⋆ (cell 8 (R + 32) (p4 : Int) ⋆
      (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆
      SnOut G (R + 64) L (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (R + 224) (R + 144) os'.out O
        (Heap ⋆ (Junk ⋆ F)))))))) := by
    generalize OptsAt (ptr dummyfileA) = OP at hm' ⊢
    exact sep_eqv (by ac_rfl) hm'
  exact hk os' s' (by rw [hsp', htsp]; bv_omega) hdf' (by rw [hsav.1, htbx]) htt' (cell_owned h2)

end SnP
end Track4.Sp.Fn.Harness.Main
