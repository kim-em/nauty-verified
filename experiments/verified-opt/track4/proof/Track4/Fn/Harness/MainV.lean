import Track4.Fn.Harness.MainU

/-!
# `main` (chunk 0): the `densenauty` call, in the process (idx 167..184)

* `low_dn`, `low_out`: `main`'s `Low` stack cut for `densenauty`'s arguments and need, and for
  the output's `nv_write` calls.
* `dn_seg` (step1, 167..183): the setup (`dnA..dnD`) to `densenauty`'s entry.
* `dn_pre_mem`, `dn_post_mem`: `DnPre`'s memory, and `DnPost`'s reshaped for `out_mid`.
* `dn_call`: from `addrOf 167` to the return at `addrOf 184`, through `dense_densenauty_spec`
  with `hnauty` from `NautyHyp`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start Track4.Fn.Harness.Entry
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

/-- The stack below `densenauty`'s need, from `main`'s `Low`. -/
abbrev LowW (n : Nat) (sp : BitVec 64) : Mem 64 → Prop :=
  Reserve (mainStack n - 272 - (144 + nautyStack n)) (sp - 40 - BitVec.ofNat 64 (144 + nautyStack n))

theorem low_dn (n : Nat) (sp : BitVec 64) (hn : n ≤ 65536) :
    Low n sp = Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 40) ⋆
      (Reserve (144 + nautyStack n) (sp - 40) ⋆ LowW n sp)))) := by
  have hL := mainStack_lt hn
  have hK := nautyStack_lt hn
  have hL1 : 32 ≤ mainStack n - 240 := by simp only [mainStack]; omega
  have hL2 : 144 + nautyStack n ≤ mainStack n - 272 := by simp only [mainStack]; omega
  rw [Low, reserve_cut (mainStack n - 240) 32 (sp - 8) hL1 (by omega),
    show sp - 8 - BitVec.ofNat 64 32 = sp - 40 by bv_omega,
    show mainStack n - 240 - 32 = mainStack n - 272 by omega,
    reserve_cut (mainStack n - 272) (144 + nautyStack n) (sp - 40) hL2 (by omega)]
  have h32 : Reserve 32 (sp - 8) = Owned 8 (sp - 40) ⋆ (Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 24) ⋆
      Owned 8 (sp - 16))) := by
    rw [Reserve, show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, Owned.split 8 _ _ (by omega),
      Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega)]
    have a1 : sp - 8 - BitVec.ofNat 64 (8 + (8 + (8 + 8))) = sp - 40 := by bv_omega
    have a2 : sp - 40 + BitVec.ofNat 64 8 = sp - 32 := by bv_omega
    have a3 : sp - 32 + BitVec.ofNat 64 8 = sp - 24 := by bv_omega
    have a4 : sp - 24 + BitVec.ofNat 64 8 = sp - 16 := by bv_omega
    rw [a1, a2, a3, a4]
  rw [h32, LowW]
  ac_rfl

theorem low_out (n : Nat) (sp : BitVec 64) (hn : n ≤ 65536) :
    Low n sp = Owned 40 (sp - 48) ⋆ Reserve (mainStack n - 280) (sp - 48) := by
  have hL := mainStack_lt hn
  have hL1 : 40 ≤ mainStack n - 240 := by simp only [mainStack]; omega
  rw [Low, reserve_cut (mainStack n - 240) 40 (sp - 8) hL1 (by omega),
    show sp - 8 - BitVec.ofNat 64 40 = sp - 48 by bv_omega,
    show mainStack n - 240 - 40 = mainStack n - 280 by omega]
  rw [show Reserve 40 (sp - 8) = Owned 40 (sp - 48) from by rw [Reserve]; congr 1; bv_omega]

theorem argInt_cell {a : BitVec 64} {x : Nat} (hx : x < 2 ^ 31) {m : Mem 64}
    (h : cell 8 a (x : Int) m) : ArgInt a x m := by
  refine ⟨BitVec.ofNat 64 x, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · rw [toInt64_ofNat (by omega)]; exact h

theorem argPtr_cell {a : BitVec 64} {x : Nat} (hx : x < 2 ^ 64) {m : Mem 64}
    (h : cell 8 a (x : Int) m) : ArgPtr a (BitVec.ofNat 64 x) m := by
  unfold ArgPtr ptr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; exact h

theorem dnTail_frame {n k : Nat} (G : Hex.GraphIso.Colored n k) (pl pp po pc sb : BitVec 64) (M : Nat)
    (out : List (Nat × List UInt8)) (O : List UInt8) (F Q : Mem 64 → Prop) :
    (DnTail G pl pp po pc sb M out O (Heap ⋆ F) ⋆ Q) = DnTail G pl pp po pc sb M out O (Heap ⋆ (Q ⋆ F)) := by
  simp only [DnTail]; ac_rfl

theorem dnOut_frame {n k : Nat} (G : Hex.GraphIso.Colored n k) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl po sb pc : BitVec 64) (M : Nat) (out : List (Nat × List UInt8)) (O : List UInt8)
    (F Q : Mem 64 → Prop) :
    DnOut G g gw pl po sb pc M out O (Heap ⋆ (Junk ⋆ (Q ⋆ F))) =
      (DnOut G g gw pl po sb pc M out O (Heap ⋆ (Junk ⋆ F)) ⋆ Q) := by
  simp only [DnOut]; ac_rfl


section DnV
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
/-- idx 167..183 (step1): the `densenauty` call's setup, to `densenauty`'s entry. -/
theorem dn_seg (sp : BitVec 64) (n M p2 p3 p4 p5 p6 : Nat) (Z : Mem 64 → Prop) (s : MachineData)
    (hn31 : n < 2 ^ 31) (hM31 : M < 2 ^ 31) (hp4 : p4 < 2 ^ 63) (hp6 : p6 < 2 ^ 63)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false)
    (hbp : s.regs.rbp.toBitVec = (BitVec.ofNat 64 p5)) (hbx : s.regs.rbx.toBitVec = (BitVec.ofNat 64 p2))
    (h13 : s.regs.r13.toBitVec = (BitVec.ofNat 64 p3))
    (hm : s.dmem =⋆ cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (optR.At optInit ⋆ (Z))))))))))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 184 + 33834 ∧
        st.data.regs.rsp.toBitVec = sp - 40 ∧ st.data.df = false ∧
        st.data.regs.rdi.toBitVec = (BitVec.ofNat 64 p5) ∧ st.data.regs.rsi.toBitVec = (BitVec.ofNat 64 p2) ∧
        st.data.regs.rdx.toBitVec = (BitVec.ofNat 64 p3) ∧ st.data.regs.rcx.toBitVec = (BitVec.ofNat 64 p4) ∧
        st.data.regs.r8.toBitVec = optA ∧ st.data.regs.r9.toBitVec = sp + 80 ∧
        st.data.regs.rbx = s.regs.rbx ∧ (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 184) (sp - 40) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (optR.At (setF (setF (setF (setF optInit .getcanon 1) .defaultptn 0) .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆ (cell 8 (sp - 32) (M : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp - 24) (n : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp - 16) (p6 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (Z))))))))))))))
      ⟨s, chunk000.toExecutable.addrOf 167⟩ := by
  have hmA : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 16) (p6 : Int) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (optR.At optInit ⋆ (Z)))))))))))) := by
    rw [hsp]; ecancel
  refine eventually_trans _ _ _ _ (dnA_seg s p6 _ hp6 hmA) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, hdi1, hdx1, h81, hbx1, -, -, -, -, -, hm1⟩
  simp only at hpc1 hsp1 hdf1 hdi1 hdx1 h81 hbx1 hm1
  subst hpc1
  clear hmA
  rw [hsp] at hsp1 hm1
  have hmB : s1.dmem =⋆ cell 4 (s1.regs.rsp.toBitVec + 16) (n : Int) ⋆ (optR.At optInit ⋆
      (Owned 8 (s1.regs.rsp.toBitVec - 8) ⋆ (cell 8 (sp - 16) (p6 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (Z)))))))))))) := by
    rw [hsp1, show sp - 16 + 16 = sp by bv_omega, show sp - 16 - 8 = sp - 24 by bv_omega]; ecancel
  refine eventually_trans _ _ _ _ (dnB_seg s1 n optInit _ hn31 hmB) ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hdi2, hdx2, h82, hsi2, hbx2, -, -, -, -, -, hm2⟩
  simp only at hpc2 hsp2 hdf2 hdi2 hdx2 h82 hsi2 hbx2 hm2
  subst hpc2
  clear hmB
  rw [hsp1] at hsp2 hm2
  simp only [show sp - 16 - 8 = sp - 24 by bv_omega, show sp - 16 + 16 = sp by bv_omega] at hsp2 hm2
  have hmC : s2.dmem =⋆ cell 4 (s2.regs.rsp.toBitVec + 64) (M : Int) ⋆ (optR.At (setF optInit .getcanon 1) ⋆
      (Owned 8 (s2.regs.rsp.toBitVec - 8) ⋆ (cell 8 (sp - 24) (n : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp - 16) (p6 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (Z)))))))))))) := by
    rw [hsp2, show sp - 24 + 64 = sp + 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]; ecancel
  refine eventually_trans _ _ _ _ (dnC_seg s2 M _ _ hM31 hmC) ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hdi3, hdx3, h83, hsi3, hbx3, -, -, -, -, -, hm3⟩
  simp only at hpc3 hsp3 hdf3 hdi3 hdx3 h83 hsi3 hbx3 hm3
  subst hpc3
  clear hmC
  rw [hsp2] at hsp3 hm3
  simp only [show sp - 24 - 8 = sp - 32 by bv_omega, show sp - 24 + 64 = sp + 40 by bv_omega] at hsp3 hm3
  have hmD : s3.dmem =⋆ cell 8 (s3.regs.rsp.toBitVec + 40) (p4 : Int) ⋆ (optR.At (setF (setF optInit .getcanon 1) .defaultptn 0) ⋆
      (Owned 8 (s3.regs.rsp.toBitVec - 8) ⋆ (cell 8 (sp - 32) (M : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp - 24) (n : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp - 16) (p6 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (Z)))))))))))) := by
    rw [hsp3, show sp - 32 + 40 = sp + 8 by bv_omega, show sp - 32 - 8 = sp - 40 by bv_omega]; ecancel
  refine eventually_weaken _ _ _ _ ?_ (dnD_seg s3 p4 _ _ hp4 hmD)
  rintro ⟨s4, pc4⟩ ⟨hpc4, hsp4, hdf4, hdi4, hdx4, h84, hsi4, hcx4, h94, hbx4, -, -, -, -, -, hm4⟩
  simp only at hpc4 hsp4 hdf4 hdi4 hdx4 h84 hsi4 hcx4 h94 hbx4 hm4 ⊢
  rw [hsp3] at hsp4 hm4
  simp only [show sp - 32 - 8 = sp - 40 by bv_omega, show sp - 32 + 40 = sp + 8 by bv_omega] at hsp4 hm4
  refine ⟨hpc4, hsp4, by rw [hdf4, hdf3, hdf2, hdf1, hdf], ?_, ?_, ?_, hcx4, ?_, ?_, ?_, hm4⟩
  · rw [hdi4, hdi3, hdi2, hdi1, hbp]
  · rw [hsi4, hsi3, hsi2, hbx1, hbx]
  · rw [hdx4, hdx3, hdx2, hdx1, h13]
  · rw [h84, h83, h82, h81]
  · rw [h94, hsp3]; bv_omega
  · rw [hbx4, hbx3, hbx2, hbx1]

set_option maxHeartbeats 20000000 in
/-- `densenauty`'s precondition memory, at its entry. -/
theorem dn_pre_mem {n k : Nat} (G : Hex.GraphIso.Colored n k) (sp : BitVec 64) (M p2 p3 p4 p5 p6 : Nat)
    (gw : Nat → BitVec 64) (out : List (Nat × List UInt8)) (O : List UInt8) (F : Mem 64 → Prop)
    (t : MachineData) (hn31 : n < 2 ^ 31) (hM31 : M < 2 ^ 31) (hp6 : p6 < 2 ^ 64)
    (htsp : t.regs.rsp.toBitVec = sp - 40) (htm : t.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 184) (sp - 40) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (optR.At (setF (setF (setF (setF optInit .getcanon 1) .defaultptn 0) .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆ (cell 8 (sp - 32) (M : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp - 24) (n : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 8 (sp - 16) (p6 : Int) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (LowW n sp ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M out O (Heap ⋆ F)))))))))))))))))))) :
    t.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 184) t.regs.rsp.toBitVec ⋆
      (Reserve (144 + nautyStack n) t.regs.rsp.toBitVec ⋆ DnMem G t.regs.rsp.toBitVec (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3)
        (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M (ptr dummyfileA) out O ((cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (LowW n sp)))))) ⋆ F)) := by
  rw [htsp]
  unfold DnMem
  rw [← dnTail_frame]
  simp only [DArgs, sep_assoc]
  have h1 : t.dmem =⋆ cell 8 (sp - 32) (M : Int) ⋆ (cell 8 (sp - 24) (n : Int) ⋆
      (cell 8 (sp - 16) (p6 : Int) ⋆ (optR.At (setF (setF (setF (setF optInit .getcanon 1) .defaultptn 0) .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆ (RetCell (chunk000.toExecutable.addrOf 184) (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M out O (Heap ⋆ F) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (LowW n sp)))))))))))))))))) := by
    ecancel
  have h2 : t.dmem =⋆ ArgInt (sp - 40 + 8) (M : Int) ⋆ (ArgInt (sp - 40 + 16) (n : Int) ⋆
      (ArgPtr (sp - 40 + 24) (BitVec.ofNat 64 p6) ⋆ (OptsAt (ptr dummyfileA) ⋆ (RetCell (chunk000.toExecutable.addrOf 184) (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M out O (Heap ⋆ F) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (LowW n sp)))))))))))))))))) := sep_mono (fun _ h => argInt_cell (a := sp - 40 + 8) hM31
      (by rw [show sp - 40 + 8 = sp - 32 by bv_omega]; exact h))
    (fun _ h => sep_mono (fun _ h => argInt_cell (a := sp - 40 + 16) hn31
      (by rw [show sp - 40 + 16 = sp - 24 by bv_omega]; exact h))
      (fun _ h => sep_mono (fun _ h => argPtr_cell (a := sp - 40 + 24) hp6
        (by rw [show sp - 40 + 24 = sp - 16 by bv_omega]; exact h))
        (fun _ h => sep_mono (fun _ h => opts_main h) (fun _ h => h) h) h) h) h1
  clear h1 htm
  generalize ArgInt (sp - 40 + 8) (M : Int) = A1 at h2 ⊢
  generalize ArgInt (sp - 40 + 16) (n : Int) = A2 at h2 ⊢
  generalize ArgPtr (sp - 40 + 24) (BitVec.ofNat 64 p6) = A3 at h2 ⊢
  exact sep_eqv (by ac_rfl) h2

set_option maxHeartbeats 20000000 in
/-- `densenauty`'s postcondition memory, reshaped for the output (`out_mid`). -/
theorem dn_post_mem {n k : Nat} (G : Hex.GraphIso.Colored n k) (sp : BitVec 64) (M p2 p4 p5 p6 : Nat)
    (gw : Nat → BitVec 64) (out' : List (Nat × List UInt8)) (O : List UInt8) (F : Mem 64 → Prop)
    (hn : n ≤ 65536) (m : Mem 64) (hm : m =⋆ Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (DArgs (sp - 40) M n (BitVec.ofNat 64 p6) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M out' O (Heap ⋆ (Junk ⋆ ((cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (LowW n sp)))))) ⋆ F)))))))))) : m =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M out' O (Heap ⋆ (Junk ⋆ F)))))))))))) := by
  rw [dnOut_frame] at hm
  simp only [DArgs, sep_assoc] at hm
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 40 + 16 = sp - 24 by bv_omega,
    show sp - 40 + 24 = sp - 16 by bv_omega] at hm
  have h3 : m =⋆ ArgInt (sp - 32) (M : Int) ⋆ (ArgInt (sp - 24) (n : Int) ⋆
      (ArgPtr (sp - 16) (BitVec.ofNat 64 p6) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M out' O (Heap ⋆ (Junk ⋆ F)) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ LowW n sp))))))))))))) := by
    ecancel
  have h4 : m =⋆ Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 24) ⋆
      (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 40) ⋆ (Reserve (144 + nautyStack n) (sp - 40) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆
      (Owned 8 stdoutA ⋆ (DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M out' O (Heap ⋆ (Junk ⋆ F)) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ LowW n sp))))))))))))) :=
    sep_intro3 (fun _ h => argInt_owned h) (fun _ h => argInt_owned h)
    (fun _ h => cell_owned h) h3
  clear h3 hm
  have h5 : m =⋆ Low n sp ⋆ (Owned 8 (sp - 8) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (OptsAt (ptr dummyfileA) ⋆
      (DispAt ⋆ (Owned 8 stdoutA ⋆ DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M out' O (Heap ⋆ (Junk ⋆ F)))))))))) := by
    rw [low_dn n sp hn]; simp only [sep_assoc]
    generalize OptsAt (ptr dummyfileA) = OP at h4 ⊢
    exact sep_eqv (by ac_rfl) h4
  clear h4
  rw [low_out n sp hn] at h5
  simp only [sep_assoc] at h5
  generalize OptsAt (ptr dummyfileA) = OP at h5 ⊢
  exact sep_eqv (by ac_rfl) h5

set_option maxHeartbeats 20000000 in
/-- idx 167..183 and the `densenauty` call, in the process: from `addrOf 167` to its return at
`addrOf 184` (`rsp = sp - 32`), with `densenauty`'s postcondition (`DnOut`) and `main`'s frame.
`hNauty` is `dense_main_spec`'s only premise; `hspb` places the stack (from `MainContract`). -/
theorem dn_call {P : Proc → Prop} {n k : Nat} (G : Hex.GraphIso.Colored n k) (hNauty : NautyHyp)
    (sp : BitVec 64) (hal : sp.toNat % 16 = 0) (hspb : sp.toNat + 232 ≤ 2 ^ 47)
    (M p2 p3 p4 p5 p6 : Nat) (gw : Nat → BitVec 64) (O : List UInt8) (F : Mem 64 → Prop)
    (os : OS) (s : MachineData)
    (hn0 : 0 < n) (hn : n ≤ 65536) (hnM : n ≤ 64 * M) (hM : M ≤ 1024)
    (hp2 : p2 + 4 * n ≤ 2 ^ 47) (hp3 : p3 + 4 * n ≤ 2 ^ 47) (hp4 : p4 + 4 * n ≤ 2 ^ 47)
    (hp5 : p5 + 8 * (M * n) ≤ 2 ^ 47) (hp6z : 0 < p6) (hp6 : p6 + 8 * (M * n) ≤ 2 ^ 47)
    (hsp : s.regs.rsp.toBitVec = sp) (hdf : s.df = false) (htt : TT s)
    (hbp : s.regs.rbp.toBitVec = (BitVec.ofNat 64 p5)) (hbx : s.regs.rbx.toBitVec = (BitVec.ofNat 64 p2))
    (h13 : s.regs.r13.toBitVec = (BitVec.ofNat 64 p3))
    (hm : s.dmem =⋆ cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (Low n sp ⋆ (optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M os.out O (Heap ⋆ F)))))))))))))))
    (hk : ∀ (os' : OS) (s' : MachineData), s'.regs.rsp.toBitVec = sp - 32 → s'.df = false →
      s'.regs.rbx = s.regs.rbx → TT s' →
      (s'.dmem =⋆ Owned 8 (sp - 8) ⋆ (Owned 40 (sp - 48) ⋆ (Reserve (mainStack n - 280) (sp - 48) ⋆ (cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (OptsAt (ptr dummyfileA) ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (DnOut G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M os'.out O (Heap ⋆ (Junk ⋆ F))))))))))))) →
      Eventually (Proc.step denseImage) P ⟨⟨s', chunk000.toExecutable.addrOf 184⟩, os', none⟩) :
    Eventually (Proc.step denseImage) P ⟨⟨s, chunk000.toExecutable.addrOf 167⟩, os, none⟩ := by
  have hM31 : M < 2 ^ 31 := by omega
  have hn31 : n < 2 ^ 31 := by omega
  rw [low_dn n sp hn] at hm
  simp only [sep_assoc] at hm
  generalize hZ : (DispAt ⋆ (Owned 8 stdoutA ⋆ (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NaugraphAt 0 0 ⋆ (GraphAt (BitVec.ofNat 64 p5) M gw (Hex.GraphIso.Nauty.rowsOf G) ⋆ (DnTail G (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (BitVec.ofNat 64 p6) (sp + 80) M os.out O (Heap ⋆ F)))))))) = Z at hm
  have hseg := chunk000_eventually' (dn_seg sp n M p2 p3 p4 p5 p6 Z s hn31 hM31 (by omega) (by omega)
    hsp hdf hbp hbx h13 hm)
  rw [← denseImage_exe] at hseg
  refine lift_tt hseg htt ?_
  rintro ⟨t, pct⟩ ⟨hpc, htsp, htdf, hdi, hsi, hdx, hcx, h8, h9, htbx, htm⟩ htt1
  simp only at hpc htsp htdf hdi hsi hdx hcx h8 h9 htbx htm htt1 ⊢
  subst hpc
  subst hZ
  rw [c0_dn184]
  refine ProcSpec.call (dense_densenauty_spec G (BitVec.ofNat 64 p5) gw (BitVec.ofNat 64 p2) (BitVec.ofNat 64 p3) (BitVec.ofNat 64 p4) (sp + 80) (BitVec.ofNat 64 p6) M
    (ptr dummyfileA) O ((cell 8 (sp + 16) (p6 : Int) ⋆ (cell 4 sp (n : Int) ⋆ (cell 4 (sp + 40) (M : Int) ⋆ (cell 8 (sp + 8) (p4 : Int) ⋆ (Owned 8 (sp - 8) ⋆ (LowW n sp)))))) ⋆ F) (chunk000.toExecutable.addrOf 184)
    (fun ws capD R' ra' => hNauty G _ gw _ _ _ _ _ ws capD M _ O R' ra'))
    ⟨⟨?_, htdf, dn_pre_mem G sp M p2 p3 p4 p5 p6 gw os.out O F t hn31 hM31 (by omega) htsp htm⟩,
      hdi, hsi, hdx, hcx, h8, h9, htt1, hn0, hnM, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · show t.regs.rsp.toBitVec.toNat % 16 = 8
    rw [htsp]; bv_omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp5
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp2
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp3
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp4
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hp6
  · bv_omega
  rintro os' s' ⟨-, ⟨hsp', hdf', hsav, hm'⟩, htt'⟩
  rw [htsp] at hm'
  exact hk os' s' (by rw [hsp', htsp]; bv_omega) hdf' (by rw [hsav.1, htbx]) htt'
    (dn_post_mem G sp M p2 p4 p5 p6 gw os'.out O F hn _ hm')

end DnV
end Track4.Fn.Harness.Main
