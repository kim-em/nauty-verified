import Track4.Fn.Doref.Proc2
import Track4.Fn.Doref.Entry

/-!
# nautil.c's `doref` (`0x4073f0`, dense index 6983), with `invarproc = NULL`

`doref(g, lab, ptn, level, numcells, qinvar, invar, active, code, refproc, invarproc,
mininvarlev, maxinvarlev, invararg, digraph, m, n)` with `invarproc == NULL` (Clight `dorefSpec`'s
case): `DYNALLOC1(int, workperm, workperm_sz, n, "doref")`, `(*refproc)(g, lab, ptn, level,
numcells, invar, active, code, m, n)`, `*qinvar = 0`.

`refproc` is any procedure satisfying `refine`'s contract (`RefineContract`, for every frame and
return address). The three calls are used only through their contracts:
`dense_nauty_zalloc_cells_romInv`, `dense_free_spec`, `refproc`'s.

Unreached calls, discharged inside the proof:
* `alloc_error` (`call` at `0x407864`, via `je L40785f` at `0x407485`): `seg_stored`, from
  `nauty_zalloc`'s `0 < p`;
* `invarproc` (`call *%rbx` at `0x4075aa`), `memset` (`0x4075ca`), the second `refproc` call
  (`0x4076fa`), `sortparallel` (`0x4077c7`): all after `test %rbx, %rbx; je L407750` at
  `0x40752c`, taken since `rbx = invarproc = 0` (`seg_tail`, from the precondition's
  `cell 8 (rsp + 40) 0` loaded into `rbx` in `seg_locals`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn

open Track4.Dense Track4.NautyState Track4.RefineC

/-- `doref`'s entry in the dense program. -/
noncomputable def denseDoref : Int64 := denseProg.toExecutable.addrOf 6983

namespace Doref

theorem body_nautil {m : Mem 64} {P : DP} {vs ws : Nat → Int} {Z : Mem 64 → Prop}
    (h : m =⋆ Body P vs ws (NautilAt ⋆ Z)) :
    ∃ b : NautilF → Int,
      m =⋆ Body P vs ws ((nautilR.At b ⋆ DynBlock 4 (b .workpermSz) (b .workperm)) ⋆ Z) := by
  rw [body_eq2, frO_pull] at h
  obtain ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', ⟨b, hb⟩, h6⟩ := h
  exact ⟨b, by
    rw [body_eq2, frO_pull]
    exact ⟨m1, m2, hu, hd, h1, m3, m4, hu', hd', h3, m5, m6, hu'', hd'', hb, h6⟩⟩

end Doref

set_option maxHeartbeats 1000000 in
/-- The run, over the parameters `C`. -/
theorem Doref.doref_run (C : Doref.Cfg) (hC : C.Ref) (os : OS) (t : MachineData)
    (hal' : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false) (hd : C.d < 2 ^ 32)
    (hm : t.dmem =⋆ RetCell C.ra t.regs.rsp.toBitVec ⋆ (Reserve (176 + C.d) t.regs.rsp.toBitVec ⋆
      (Doref.DArgs t.regs.rsp.toBitVec C.pcnt C.pact C.pcode C.rp C.mi C.ma C.M C.n ⋆
        (RefineMem C.ctx C.g C.gw C.M C.pl C.pp C.pnc C.pcnt C.pact
          (initSt C.lab C.ptn C.active C.numcells) C.dnSz C.dn ⋆
          (Owned 4 C.pcode ⋆ (Owned 4 C.pq ⋆ (NautilAt ⋆ (Heap ⋆ C.R))))))))
    (hA : C.Args t) (hrom : t.rom = denseImage.romMem) (habs : Absent 0x40dba0#64 512 t.dmem)
    (hpre : RefinePre C.n C.M C.level C.lab C.ptn C.numcells) :
    Eventually (Proc.step denseImage) (C.Goal os t) ⟨⟨t, denseDoref⟩, os, none⟩ := by
  have hn := hpre.nlt
  obtain ⟨vs, ws, hb⟩ := Doref.entry_mem (C.P t.regs.rsp.toBitVec) hd hm
  have hb1 := Doref.body_mono hb (X' := NautilAt ⋆ (Heap ⋆ C.W0))
    (fun _ h => Doref.dsep_conv (by simp only [Doref.Cfg.W0]; ac_rfl) h)
  obtain ⟨b, hb2⟩ := Doref.body_nautil hb1
  have hdyn : 0 ≤ b .workpermSz ∧ ((b .workpermSz).toNat = 0 ∨
      (0 ≤ b .workperm ∧ b .workperm + 4 * (b .workpermSz).toNat ≤ 2 ^ 47)) := by
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, h⟩, _⟩ := Doref.body_front hb2
    exact ⟨h.1, h.2.1⟩
  have hb3 := Doref.body_mono hb2 (X' := Doref.XB C (b .labelorg) (b .workpermSz) (b .workperm))
    (fun _ h => by rw [Doref.nautil_cells] at h; exact Doref.dsep_conv (by simp only [Doref.XB, Doref.XW]; ac_rfl) h)
  rw [denseDoref, ← chunk042_addrOf' 0 (by decide)]
  refine Doref.run042 (Doref.seg_push (C.P t.regs.rsp.toBitVec) t _ vs ws rfl hb3) ⟨hrom, habs⟩ ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hm1, hrdi1, hrsi1, hr81, hr91, -, -, hr141, hr131⟩ hinv1
  simp only at hpc1 hrsp1 hdf1 hm1 hrdi1 hrsi1 hr81 hr91 hr141 hr131 hinv1
  subst hpc1
  obtain ⟨Fc, hc⟩ := Doref.xw_cap_load hm1
  refine Doref.run042 (Doref.seg_locals (C.P t.regs.rsp.toBitVec) d1 _ (b .workpermSz) vs (Doref.wsE t ws) hrsp1
    hal' hm1 (by show C.n < 2 ^ 31; omega) (Doref.sep_at hc (by decide))) hinv1 ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hm2, hrbx2, hr152, hr132, hr142, hrbp2, hrax2⟩ hinv2
  simp only at hpc2 hrsp2 hdf2 hm2 hrbx2 hr152 hr132 hr142 hrbp2 hrax2 hinv2
  subst hpc2
  rw [hrdi1, hrsi1, hr81, hr91] at hm2
  have hc0 := hdyn.1
  have hc1 : b .workpermSz < 2 ^ 62 := by
    rcases hdyn.2 with h | h <;> omega
  refine Doref.run042 (Doref.seg_cmp (C.P t.regs.rsp.toBitVec) d2 (b .workpermSz) hc0 hc1
    (by show C.n < 2 ^ 31; omega) hrbp2 hrax2) hinv2 ?_
  rintro ⟨d3, pc3⟩ ⟨⟨fl, hd3⟩, hcase⟩ hinv3
  simp only at hd3 hcase hinv3
  subst hd3
  have hmid : Doref.Mid C t { d2 with status := fl } := ⟨hrsp2, by rw [← hdf, ← hdf1]; exact hdf2,
    hrbx2, by rw [← hr131]; show d2.regs.r13.toBitVec.setWidth 32 = _; rw [hr132],
    by rw [← hr141]; show d2.regs.r14.toBitVec = _; rw [hr142], hr152⟩
  have hv : Doref.VsOk t (upd (upd (upd vs 8 t.regs.rdi.toBitVec.toInt) 6 t.regs.rsi.toBitVec.toInt) 7
      t.regs.r8.toBitVec.toInt) := ⟨by simp [upd], by simp [upd], by simp [upd]⟩
  rcases hcase with ⟨hpc, -⟩ | ⟨hpc, -, -⟩ | ⟨hpc, -⟩ <;> subst hpc
  · exact Doref.scan_proc C hC os t ws hA hpre hal' hd _ hmid _ hv _ _ _ hm2 hinv3
  · exact Doref.free_proc C hC os t ws hA hpre hal' hd _ hmid hrbp2 _ hv _ _ _ hm2 hinv3
  · exact Doref.alloc_proc C hC os t ws hA hpre hal' hd _ hmid hrbp2 _ hv _ _ _ hm2 hinv3


set_option maxHeartbeats 1000000 in
/-- **`doref`'s contract** (`invarproc = NULL`). -/
theorem dense_doref_spec {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pq pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : Hex.GraphIso.Nauty.VSet n)
    (numcells : Nat) (dnSz dn rp mi ma : Int) (d : Nat) (hd : d < 2 ^ 32)
    (hrp : ∀ (R' : Mem 64 → Prop) (ra' : Int64),
      RefineContract (Int64.ofBitVec (BitVec.ofInt 64 rp)) d ctx g gw M pl pp level pnc pcnt pact
        pcode lab ptn active numcells dnSz dn R' ra')
    (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage denseDoref ra
      (fun _ t =>
        SysV.Call (176 + d) (Doref.DArgs t.regs.rsp.toBitVec pcnt pact pcode rp mi ma M n ⋆
          (RefineMem ctx g gw M pl pp pnc pcnt pact (initSt lab ptn active numcells) dnSz dn ⋆
            (Owned 4 pcode ⋆ (Owned 4 pq ⋆ (NautilAt ⋆ (Heap ⋆ R)))))) ra t ∧
        t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
        t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
        t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pq ∧
        t.rom = denseImage.romMem ∧ Absent 0x40dba0#64 512 t.dmem ∧
        RefinePre n M level lab ptn numcells)
      (fun os t os' s =>
        let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
        os' = os ∧
        SysV.Ret (176 + d) (Doref.DArgs t.regs.rsp.toBitVec pcnt pact pcode rp mi ma M n ⋆
          (RefineMem ctx g gw M pl pp pnc pcnt pact r dnSz dn ⋆
            (cell 4 pcode r.longcode ⋆ (cell 4 pq 0 ⋆ (NautilAt ⋆ (Heap ⋆ R)))))) ra t s) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, habs, hpre⟩
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩)
    (Doref.doref_run ⟨n, ctx, g, gw, M, pl, pp, level, pnc, pq, pcnt, pact, pcode, lab, ptn, active,
      numcells, dnSz, dn, rp, mi, ma, d, R, ra⟩ hrp os t hal' hdf hd hm
      ⟨hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ hrom habs hpre)

end Track4.Fn
