import Track4.Sp.Fn.Search.Othernode.Refcall
import Track4.Sp.Fn.Search.Firstpath.Refproc

/-!
# `othernode0`: from index 19 through `doref`

`orefproc`: from `OAtRef` (index 19) to `OAtD` (index 47, just after `call doref`).
`oseg_d1a`, `oseg_d1b` and `oseg_d1c` push the arguments, and `doref_call` (K2's
frame-independent call lemma) makes the call. Afterwards the statics hold
`Firstpath.st2 ctx level nc st` (HexGraphIso's `(visit ctx level nc st).2.2`), the frame's `nc`,
`qinv` and `code` slots hold the refined cell count, `0` and the code, `rsp` is `E.a - 96` and
the pushed arguments are still to be popped.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.RefineC Track4.Sp.Search

open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv st2 nc_val)

/-! ## The three slots `doref` writes -/

/-- The frame slots other than `nc`, `qinv`, `code`. -/
abbrev OP.rest3 : List OP := ((OP.all.erase .nc).erase .qinv).erase .code

theorem oframe3 (a : BitVec 64) (b : OP → Int) :
    (oframeR a).At b = cell 4 (a + 44#64) (b .nc) ⋆ (cell 4 (a + 72#64) (b .qinv) ⋆
      (cell 4 (a + 60#64) (b .code) ⋆ (oframeR a).cells OP.rest3 b)) := by
  rw [Region.At, show (oframeR a).all = OP.all from rfl,
    (oframeR a).cells_focus b (f := .nc) (show OP.nc ∈ OP.all by decide)
      (show OP.all.Nodup by decide),
    (oframeR a).cells_focus b (f := .qinv) (show OP.qinv ∈ OP.all.erase .nc by decide)
      (show (OP.all.erase .nc).Nodup by decide),
    (oframeR a).cells_focus b (f := .code) (show OP.code ∈ (OP.all.erase .nc).erase .qinv by decide)
      (show ((OP.all.erase .nc).erase .qinv).Nodup by decide)]
  rfl

theorem orest3_congr (a : BitVec 64) (b : OP → Int) (x y z : Int) :
    (oframeR a).cells OP.rest3 (setF (setF (setF b .nc x) .qinv y) .code z) =
      (oframeR a).cells OP.rest3 b :=
  Region.cells_congr _ fun f hf => by
    have h1 : f ≠ .nc ∧ f ≠ .qinv ∧ f ≠ .code := by revert f; decide
    rw [setF_ne _ _ h1.2.2, setF_ne _ _ h1.2.1, setF_ne _ _ h1.1]

section targets
set_option maxRecDepth 100000

/-- The return address of the `call doref` (index 47). -/
noncomputable abbrev odret : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 47)

theorem odoref_target : odret + 20791 = Fn.sparseDoref := by
  rw [Fn.sparseDoref, ← chunk042_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- At index 47, just after `call doref`. -/
def OAtD (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx (st2 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧
    b .nc = (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc).numcells ∧
    b .qinv = 0 ∧
    b .code = (Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc).longcode ∧
    s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 96 ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r15 = 0 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32

theorem owned2 {a c : BitVec 64} {v w : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell 4 a v ⋆ (cell 4 c w ⋆ R)) : m =⋆ Owned 4 a ⋆ (Owned 4 c ⋆ R) :=
  sep_mono (fun _ => owned_of_cell) (fun _ h => sep_mono (fun _ => owned_of_cell) (fun _ h => h) h) h

theorem al240 (r : BitVec 64) (h : r.toNat % 16 = 8) :
    (r - 136#64 - BitVec.ofNat 64 104).toNat % 16 = 8 := by bv_omega

section R
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **`doref`** (index 19 to 47). -/
theorem orefproc {UA : Prop} (dR : Nat) (hdR : dR < 2 ^ 32)
    (hD : Dispatch.DispatchBundle UA dR dR)
    (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 240 + (176 + dR) ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hdf : E.t.df = false)
    (hrdi : E.t.regs.rdi.toBitVec = S.lab) (hrsi : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrcx : E.t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 nc)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hnc : nc ≤ n) (hsi : SInv (st2 ctx level nc st))
    (hspre : SRefinePre n level st.lab st.ptn st.active nc)
    (hA : OAtRef E S ctx st pre nsp chain0 level Z s) (hT : Tabs s)
    (hk : ∀ s', OAtD E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step sparseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 47⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 19⟩, os, none⟩ := by
  obtain ⟨⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hrsp, hdfs, hr14, hr13, hr12, hrbp,
    hrbx⟩, hr15⟩ := hA
  obtain ⟨vs, hm⟩ := obody_area E b (176 + dR) hED hED' hB
  refine run019 (oseg_d1a E b s S ctx st pre nsp chain (176 + dR) (Heap ⋆ Z) vs hrsp hm) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hrsp1, hR1, vs1, -, -, h9, h10, hm1⟩ hT1
  simp only at hpc1 hrsp1 hR1 hm1 hT1
  subst hpc1
  refine run019 (oseg_d1b E b s1 S ctx _ pre nsp chain (176 + dR) (Heap ⋆ Z) vs1 hrsp1 hm1) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hrdi2, hrsi2, hrdx2, hrcx2, hrbp2, hrbx2, hr122, hr132, hr142,
    hr152, hdf2, vs2, hv2, h4, h3, hm2⟩ hT2
  simp only at hpc2 hrsp2 hrdi2 hrsi2 hrdx2 hrcx2 hrbp2 hrbx2 hr122 hr132 hr142 hr152 hdf2 hm2 hT2
  subst hpc2
  refine run019 (oseg_d1c E b s2 S ctx _ pre nsp chain (176 + dR) (Heap ⋆ Z) vs2 hrsp2 hm2) hT2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hrsp3, hr83, hr93, hrdi3, hrsi3, hrdx3, hrcx3, hrbp3, hrbx3, hr123,
    hr133, hr143, hr153, hdf3, vs3, hv3, h2, h1, h0, hm3⟩ hT3
  simp only at hpc3 hrsp3 hr83 hr93 hrdi3 hrsi3 hrdx3 hrcx3 hrbp3 hrbx3 hr123 hr133 hr143 hr153 hdf3 hm3 hT3
  subst hpc3
  show Eventually (Proc.step sparseImage) G (⟨⟨s3, odret + 20791⟩, os, none⟩ : Proc)
  rw [odoref_target]
  have hnc' : nc < 2 ^ 31 := by
    have h' := hm3
    rw [sep_comm_l] at h'
    have := (NautyStatics.open h').2.1.nlt
    omega
  have hbnc' : b .nc = (nc : Int) := by rw [hbnc]; exact nc_val hrcx hnc'
  have ea : E.a - BitVec.ofNat 64 96 = s3.regs.rsp.toBitVec + 8 := by rw [hrsp3]; bv_omega
  rw [ea, oframe3, hbnc'] at hm3
  rw [← hrsp3] at hm3
  have hm4 : s3.dmem =⋆ RetCell odret s3.regs.rsp.toBitVec ⋆
      (NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
      (CellsAt 8 (s3.regs.rsp.toBitVec + 8) vs3 12 ⋆ (Reserve (176 + dR) s3.regs.rsp.toBitVec ⋆
        (cell 4 (E.a + 44#64) nc ⋆ (Owned 4 (E.a + 72#64) ⋆ (Owned 4 (E.a + 60#64) ⋆ (Heap ⋆
          ((oframeR E.a).cells OP.rest3 b ⋆ (Low E 96 (176 + dR) ⋆ Z))))))))) := by
    have h' : s3.dmem =⋆ cell 4 (E.a + 72#64) (b .qinv) ⋆ (cell 4 (E.a + 60#64) (b .code) ⋆
        (RetCell odret s3.regs.rsp.toBitVec ⋆
        (NautyStatics S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain ⋆
        (CellsAt 8 (s3.regs.rsp.toBitVec + 8) vs3 12 ⋆ (Reserve (176 + dR) s3.regs.rsp.toBitVec ⋆
          (cell 4 (E.a + 44#64) nc ⋆ (Heap ⋆
            ((oframeR E.a).cells OP.rest3 b ⋆ (Low E 96 (176 + dR) ⋆ Z))))))))) :=
      fp_conv (by ac_rfl) hm3
    exact fp_conv (by ac_rfl) (owned2 h')
  refine doref_call dR hdR hD S ctx { st with numnodes := st.numnodes + 1 } pre nsp chain level nc
    (E.a + 44#64) (E.a + 72#64) (E.a + 60#64) vs3 _ odret os s3 G ?_
    (by rw [hdf3, hdf2, hR1.df, hdfs, hdf]) hm4 h0 h1 h2 (by rw [hv3 3 (by omega)]; exact h3)
    (by rw [hv3 4 (by omega)]; exact h4) (by rw [hv3 9 (by omega), hv2 9 (by omega)]; exact h9)
    (by rw [hv3 10 (by omega), hv2 10 (by omega)]; exact h10)
    (by rw [hrdi3, hrdi2]; exact hR1.rdi)
    (by rw [hrsi3, hrsi2, hR1.rsi, hr12]; exact hrdi)
    (by rw [hrdx3, hrdx2, hR1.rdx, hrbp]; exact hrsi) ?_ hr83 hr93 hT3 hl1 hln hnc hsi hspre ?_
  · rw [hrsp3]; exact al240 _ hal
  · rw [hrcx3, hrcx2, hR1.rcx, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    show BitVec.ofNat 32 s.regs.rbx.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hrbx, hrdx]
  rintro os' s4 rfl hrsp4 hdf4 ⟨hb4, hp4, h124, h134, h144, h154⟩ hT4 hm5
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = Track4.Sp.Hx.refine ctx level st.lab st.ptn st.active nc :=
    ⟨_, rfl⟩
  have hrs' : rs = Track4.Sp.Hx.refine ctx level
      ({ st with numnodes := st.numnodes + 1 } : Search n).lab
      ({ st with numnodes := st.numnodes + 1 } : Search n).ptn
      ({ st with numnodes := st.numnodes + 1 } : Search n).active nc := hrs
  rw [← hrs'] at hm5
  refine hk s4 ⟨setF (setF (setF b .nc rs.numcells) .qinv 0) .code rs.longcode, chain, nd, hnd,
    hok, htake, ?_, ((hsv.set _ (by decide)).set _ (by decide)).set _ (by decide),
    by rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self, hrs],
    by rw [setF_ne _ _ (by decide), setF_self],
    by rw [setF_self, hrs],
    by rw [hrsp4, hrsp3]; bv_omega, hdf4,
    by rw [h144, hr143, hr142, hR1.r14]; exact hr14,
    by rw [h134, hr133, hr132, hR1.r13]; exact hr13,
    by rw [h154, hr153, hr152, hR1.r15]; exact hr15,
    by rw [h124, hr123, hr122, hR1.r12]; exact hr12,
    by rw [hp4, hrbp3, hrbp2, hR1.rbp]; exact hrbp,
    by rw [hb4, hrbx3, hrbx2, hR1.rbx]; exact hrbx⟩ hT4
  unfold OBody
  rw [obody_call E 96 (176 + dR) (by omega) hED', oframe3, orest3_congr]
  simp only [setF_self, setF_ne _ _ (show OP.qinv ≠ OP.code by decide),
    setF_ne _ _ (show OP.nc ≠ OP.code by decide), setF_ne _ _ (show OP.nc ≠ OP.qinv by decide)]
  rw [← ea] at hm5; rw [hrsp3] at hm5
  rw [show E.a - BitVec.ofNat 64 (96 + 8) = E.a - BitVec.ofNat 64 104 from rfl]
  exact fp_conv (by ac_rfl) hm5

end R

end Track4.Sp.Search.Othernode
