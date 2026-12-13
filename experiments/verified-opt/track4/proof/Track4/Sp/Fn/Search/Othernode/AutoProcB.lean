import Track4.Sp.Fn.Search.Othernode.AutoProcA
import Track4.Sp.Fn.Search.Othernode.AutoProcT
import Track4.Sp.Fn.Search.Othernode.LeafAutoG

/-!
# `othernode0`: the automorphism leaves in the process, part B (the `fmperm` call)

* `ofm_call` (765 / 472 to the return address 769 / 476): `fmperm(workperm, fmptr, fmptr + M,
  M, n)` through `Fn.dense_fmperm_spec` into the workspace's next pair (`autosAt_carve`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

theorem ofm_target (k off : Nat) (hk : (k = 765 ∧ off = 17463) ∨ (k = 472 ∧ off = 18701)) :
    (letI := chunk019_layout; chunk019.toExecutable.addrOf (k + 4)) + Int64.ofNat off =
      Track4.Sp.Fn.sparseFmperm := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ofmpC_target
  · exact ofmpF_target

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 8000000 in
/-- **The `call fmperm`** at 765 (`autoCanon`) / 472 (`autoFirst`): the workspace gains the pair
`fmperm perm n` (pair `a0.size`). -/
theorem ofm_call (k off : Nat) (hk : (k = 765 ∧ off = 17463) ∨ (k = 472 ∧ off = 18701))
    (E : Env) (S : SLoc) (perm : Array Nat) (b : OP → Int)
    (a0 : Array (VSet n × VSet n)) (F Z : Mem 64 → Prop) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hal : E.r.toNat % 16 = 8) (hED : 232 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hok : S.Ok n) (ha0 : a0.size < 500)
    (hps : perm.size = n) (hpl : ∀ x < n, perm[x]! < n)
    (hpi : ∀ x y, x < n → y < n → perm[x]! = perm[y]! → x = y)
    (hm : s.dmem =⋆ CellsAt 4 S.pWP (arrInt perm) n ⋆ (AutosAt S.ws S.M S.capD a0 ⋆
      (NautilAt ⋆ (F ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z)))))))
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdi : s.regs.rdi.toBitVec = S.pWP) (hrsi : s.regs.rsi.toBitVec = wsAt S.ws S.M a0.size)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hT : Tabs s)
    (hk' : ∀ s', (s'.dmem =⋆ CellsAt 4 S.pWP (arrInt perm) n ⋆
        (AutosAt S.ws S.M S.capD (a0.push (Hex.GraphIso.Nauty.fmperm perm n)) ⋆
        (NautilAt ⋆ (F ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ (Heap ⋆ Z))))))) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf (k + 4)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf k⟩, os, none⟩ := by
  have hMl := hok.Mlt
  have hnl := hok.nlt
  have hm0 := hm
  rw [obody_call E 0 88 (by omega) hED'] at hm0
  simp only [Nat.reduceAdd, Nat.zero_add] at hm0
  generalize hFr : (oframeR E.a).At b = Fr at hm0
  generalize hL : Low E 0 88 = L at hm0
  generalize hO0 : Owned 0 (E.a - BitVec.ofNat 64 0) = O0 at hm0
  have hm1 : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ (Reserve 88 (E.a - 8#64) ⋆
      (CellsAt 4 S.pWP (arrInt perm) n ⋆
      (AutosAt S.ws S.M S.capD a0 ⋆ (NautilAt ⋆ (Heap ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z))))))))) :=
    fp_conv (by ac_rfl) hm0
  clear hm0
  refine run019 (oseg_afm k off hk E s _ S.M (by omega) hrsp hrcx hm1) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrdx1, hrdi1, hrsi1, hrcx1, hr81, -, hrbx1, hrbp1, h121,
    h131, h141, h151, hm2⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrdx1 hrdi1 hrsi1 hrcx1 hr81 hrbx1 hrbp1 h121 h131 h141 h151 hm2 hT1
  subst hpc1
  rw [ofm_target k off hk]
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ : (AutosAt S.ws S.M S.capD a0 ⋆
      (RetCell (chunk019.toExecutable.addrOf (k + 4)) (E.a - 8#64) ⋆
      (Reserve 88 (E.a - 8#64) ⋆
      (CellsAt 4 S.pWP (arrInt perm) n ⋆ (NautilAt ⋆ (Heap ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z)))))))))) t1.dmem :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨wf, wm, F', hA1, hback⟩ := autosAt_carve (Q := emp) (m := mA)
    (by rw [sep_emp]; exact hA) ha0
  generalize hR : (F' ⋆ emp) ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z)))) = R'
  have hm3 : t1.dmem =⋆ RetCell (chunk019.toExecutable.addrOf (k + 4)) t1.regs.rsp.toBitVec ⋆
      (Reserve 88 t1.regs.rsp.toBitVec ⋆ (CellsAt 4 S.pWP (arrInt perm) n ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf) S.M ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm) S.M ⋆
      (NautilAt ⋆ (Heap ⋆ R')))))) := by
    rw [hrsp1, ← hR]
    have h0 : t1.dmem =⋆ (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf) S.M ⋆
        (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm) S.M ⋆ (F' ⋆ emp))) ⋆
        (RetCell (chunk019.toExecutable.addrOf (k + 4)) (E.a - 8#64) ⋆
        (Reserve 88 (E.a - 8#64) ⋆
        (CellsAt 4 S.pWP (arrInt perm) n ⋆ (NautilAt ⋆ (Heap ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z))))))))) :=
      ⟨mA, mB, huA, hdA, hA1, hB⟩
    exact fp_conv (by ac_rfl) h0
  obtain ⟨hpf, hpm⟩ := wsAt_bound (k := a0.size) (M := S.M) hok.wsLt hok.capWs ha0
  refine ProcSpec.call (ProcSpec.tabs (Track4.Sp.Fn.sparse_fmperm_spec perm n S.M S.pWP
    (cellAddr 8 S.ws (2 * S.M * a0.size)) (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) wf wm
    R' _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hm3⟩, by rw [hrdi1]; exact hrdi, by rw [hrsi1, hrsi]; rfl, ?_,
      by rw [hrcx1]; exact hrcx, by rw [hr81]; exact hr8, hps, hpl, hpi, by omega, hok.M1,
      by omega, hok.nM, hpf, hpm, hT1.2.1⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdx1, hrsi]; simp only [cellAddr, wsAt]
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  rintro os' s3 ⟨⟨rfl, wf', wm', hr1, hr2, ⟨hrsp3, hdf3, hsv3, hm4⟩, -⟩, hT3⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv3
  rw [hrsp1] at hrsp3 hm4
  have hm5 : s3.dmem =⋆ (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf') S.M ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm') S.M ⋆ (F' ⋆ emp))) ⋆
      (Owned 8 (E.a - 8#64) ⋆ (Reserve 88 (E.a - 8#64) ⋆
      (CellsAt 4 S.pWP (arrInt perm) n ⋆ (NautilAt ⋆ (Heap ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z))))))))) := by
    rw [← hR] at hm4
    exact fp_conv (by ac_rfl) hm4
  have hm6 : s3.dmem =⋆ AutosAt S.ws S.M S.capD (a0.push (Hex.GraphIso.Nauty.fmperm perm n)) ⋆
      (Owned 8 (E.a - 8#64) ⋆ (Reserve 88 (E.a - 8#64) ⋆
      (CellsAt 4 S.pWP (arrInt perm) n ⋆ (NautilAt ⋆ (Heap ⋆ (O0 ⋆ (F ⋆ (Fr ⋆ (L ⋆ Z))))))))) :=
    sep_mono (fun m' h => by have := hback _ wf' wm' m' hr1 hr2 h; rwa [sep_emp] at this)
      (fun _ h => h) hm5
  refine hk' s3 ?_ (by rw [hrsp3]; bv_omega) hdf3 (by rw [sbx, hrbx1]) (by rw [sbp, hrbp1])
    (by rw [s12, h121]) (by rw [s13, h131]) (by rw [s14, h141]) (by rw [s15, h151]) hT3
  rw [obody_call E 0 88 (by omega) hED']
  simp only [Nat.reduceAdd, Nat.zero_add]
  rw [hFr, hL, hO0]
  exact fp_conv (by ac_rfl) hm6

end C

end Track4.Sp.Search.Othernode
