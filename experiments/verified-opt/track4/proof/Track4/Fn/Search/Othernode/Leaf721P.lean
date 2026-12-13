import Track4.Fn.Search.Othernode.Leaf721A
import Track4.Fn.Search.Othernode.Leaf721B
import Track4.Fn.Search.Othernode.Leaf721C

/-!
# `othernode0`: the `updatecan`/`testcanlab` path in the process (721 to 740/656)

* `OArrW`: `ArraysAt` without `lab`, `canonlab`'s cells, `canong` and the graph.
* `ocan_carve`: the statics opened as `nautyR.At`, the graph, `canong`, `canonlab`'s cells, `lab`,
  naugraph.c's statics and a frame `K`; and the way back for a state `st'` that agrees off
  `canong`, `samerows` and the scalars.
* `o721U`, `o721St`, `o721Sr`: `canonTestS`'s state and `sr` on the `updatecan` path.
* `o721_proc`: 721 to 740 (`comp_canon = 0`) or 656, through `dense_updatecan_spec` and
  `dense_testcanlab_spec` (`call *dispatch+0x10`/`+0x8`, `bssOf`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Track4.Search.Firstpath (Env Outer Low fp_conv)
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

section arr
variable {n : Nat}

/-- `ArraysAt` without `lab`, `canonlab`'s cells, `canong` and the graph. -/
def OArrW (S : SLoc) (st : Search n) : Mem 64 → Prop :=
  CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
  SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
  (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
  ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆
  ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
  ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
  AutosAt S.ws S.M S.capD st.autos ⋆
  Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n) ⋆
  ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC

theorem arrays_splitW (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) :
    ArraysAt S ctx st =
      GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M st.canong st.samerows ⋆
        (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
          OArrW S st))) := by
  unfold ArraysAt OArrW
  rw [show ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL =
    (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ Owned (4 * (S.capCL - n)) (cellAddr 4 S.pCL n))
    from rfl]
  ac_rfl

/-- The statics opened for the `updatecan`/`testcanlab` calls. -/
theorem ocan_carve {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
    {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    ∃ fr K, (m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M st.canong st.samerows ⋆
        (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
          (NaugraphAt S.capD (ptr S.ws) ⋆ (K ⋆ R))))))) ∧
    ∀ (st' : Search n) (fr' : NautyF → Int) (m' : Mem 64) (R' : Mem 64 → Prop), SInv st' →
      OArrW S st' = OArrW S st → StatsAt S.stats st' pre = StatsAt S.stats st pre →
      (m' =⋆ nautyR.At (bssOf S n st' nsp (chainHead chain) fr') ⋆
        (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M st'.canong st'.samerows ⋆
          (CellsAt 4 S.pCL (arrInt st'.canonlab) n ⋆ (CellsAt 4 S.lab (arrInt st'.lab) n ⋆
            (NaugraphAt S.capD (ptr S.ws) ⋆ (K ⋆ R'))))))) →
      m' =⋆ NautyStatics S ctx st' pre nsp chain ⋆ R' := by
  obtain ⟨_, hok, fr, h'⟩ := NautyStatics.open h
  refine ⟨fr, OArrW S st ⋆ (StatsAt S.stats st pre ⋆ (NautilAt ⋆ TcChainAt S.M chain)), ?_, ?_⟩
  · refine fp_conv ?_ h'
    unfold NautyRest WorkAt; rw [arrays_splitW]; ac_rfl
  · intro st' fr' m' R' hi hx hsa hm'
    refine NautyStatics.close (fr := fr') hi hok ?_
    refine fp_conv ?_ hm'
    unfold NautyRest WorkAt; rw [arrays_splitW, hx, hsa]; ac_rfl

end arr

/-- `canonTestS`'s state after `updatecan` (`samerows := n`). -/
def o721U {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) : Search n :=
  { st with canong := (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab st.samerows), samerows := n }

/-- `canonTestS`'s state on the `updatecan` path (`comp_canon := testcanlab`'s result). -/
def o721St {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) : Search n :=
  { o721U ctx st with
    compCanon := (Hex.GraphIso.Nauty.testcanlab ctx (o721U ctx st).canong (o721U ctx st).lab).1 }

/-- `canonTestS`'s `sr` on the `updatecan` path. -/
def o721Sr {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) : Nat :=
  (Hex.GraphIso.Nauty.testcanlab ctx (o721U ctx st).canong (o721U ctx st).lab).2

theorem canonTestS_721 {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level : Nat) (st : Search n)
    (h0 : st.compCanon = 0) (hq : st.canonlevel ≤ level) :
    NautyVerified.Spec.canonTestS ctx level st = (o721St ctx st, o721Sr ctx st) := by
  unfold NautyVerified.Spec.canonTestS
  rw [if_pos h0, if_neg (by omega)]
  rfl

theorem canong_graph {n : Nat} {c : BitVec 64} {M : Nat} {rows : Array (VSet n)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ CanongAt c M rows n ⋆ R) :
    ∃ cw, m =⋆ GraphAt c M cw rows ⋆ R := by
  obtain ⟨a, b, hu, hd, ⟨cw, h1, h2⟩, hb⟩ := h
  exact ⟨cw, a, b, hu, hd, ⟨h1, h2⟩, hb⟩

theorem graph_canong {n : Nat} {c : BitVec 64} {M : Nat} {cw : Nat → BitVec 64}
    {rows : Array (VSet n)} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ GraphAt c M cw rows ⋆ R) :
    m =⋆ CanongAt c M rows n ⋆ R := by
  obtain ⟨a, b, hu, hd, ⟨h1, h2⟩, hb⟩ := h
  exact ⟨a, b, hu, hd, ⟨cw, h1, h2⟩, hb⟩

theorem oframe_focus_sr (a : BitVec 64) (b : OP → Int) :
    (oframeR a).At b = cell 4 (a + BitVec.ofNat 64 0x4c) (b .sr) ⋆ (oframeR a).rest b .sr :=
  (oframeR a).focus b .sr

theorem oframe_unfocus_sr {a : BitVec 64} {b : OP → Int} {v : Int} {F : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ cell 4 (a + BitVec.ofNat 64 0x4c) v ⋆ ((oframeR a).rest b .sr ⋆ F)) :
    m =⋆ (oframeR a).At (setF b .sr v) ⋆ F := by
  rw [oframe_focus_sr, setF_self, Region.rest_update, sep_assoc]; exact h

theorem upd_target : Int64.ofBitVec (BitVec.ofInt 64 updatecanA) = Fn.denseUpdatecan := by
  rw [Dispatch.entry_updatecan]; rfl

theorem tcl_target : Int64.ofBitVec (BitVec.ofInt 64 testcanlabA) = Fn.denseTestcanlab := by
  rw [Dispatch.entry_testcanlab]; rfl

theorem o721U_sinv {n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} (hsi : SInv st) :
    SInv (o721U ctx st) :=
  sinv_ofRest hsi { hsi.rest with
    samerows := Nat.le_refl _
    canongSize := by
      show (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab st.samerows).size = n
      rw [NautyVerified.Spec.updatecan_size]; exact hsi.canongSize } rfl rfl

theorem o721St_sinv {n : Nat} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} (hsi : SInv st) :
    SInv (o721St ctx st) := by
  have h1 := o721U_sinv (ctx := ctx) hsi
  obtain ⟨r1, r2, -⟩ := NautyVerified.Spec.testcanlab_range ctx (o721U ctx st).canong
    (o721U ctx st).lab
  refine sinv_ofRest h1 { h1.rest with scalars := ?_ } rfl rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, a10, a11, a12⟩ := h1.rest.scalars
  exact ⟨a1, a2, a3, a4, a5, a6, a7, r1, r2, a10, a11, a12⟩

theorem o721Sr_le {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) :
    o721Sr ctx st ≤ n :=
  (NautyVerified.Spec.testcanlab_range ctx _ _).2.2

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 16000000 in
/-- **The `updatecan`/`testcanlab` path in the process** (721 to 740 if `testcanlab` says
equal, else 656): `o721St`, with the `sr` slot holding `o721Sr`. -/
theorem o721_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (chain : List TcNode) (b : OP → Int) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 288 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hcl : ∀ i < n, st.canonlab[i]! < n) (hcls : ∀ u < n, ∃ i < n, st.canonlab[i]! = u)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ (Heap ⋆ Z)) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hT : Tabs s)
    (hk : ∀ s', OBody E (setF b .sr (o721Sr ctx st))
        (NautyStatics S ctx (o721St ctx st) false false chain ⋆ (Heap ⋆ Z)) s' →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 (o721St ctx st).compCanon →
      s'.regs.rsp.toBitVec = E.a → s'.df = false → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', if (o721St ctx st).compCanon = 0 then
        chunk019.toExecutable.addrOf 740 else chunk019.toExecutable.addrOf 656⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 721⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      ((Heap ⋆ Z) ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
  obtain ⟨hsi, hok, -⟩ := NautyStatics.open hm0
  have hnl := hok.nlt
  have hM1 := hok.M1
  have hMl := hok.Mlt
  have hnM := hok.nM
  have hcL := hok.canongLt
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run019 (oseg_w0 E b s S ctx st false false chain (Heap ⋆ Z) (by omega) hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hr91, hrbx1, hrbp1, h121, h131,
    h141, h151, hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hr91 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  rw [upd_target]
  have hm1' : t1.dmem =⋆ NautyStatics S ctx st false false chain ⋆
      (RetCell (chunk019.toExecutable.addrOf 728) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 128 (E.a - BitVec.ofNat 64 8) ⋆ ((oframeR E.a).At b ⋆ (Low E 0 128 ⋆
          (Heap ⋆ Z))))) := fp_conv (by ac_rfl) hm1
  obtain ⟨fr, K, hc1, hback⟩ := ocan_carve hm1'
  have hF : t1.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 728) t1.regs.rsp.toBitVec ⋆
      (Reserve 128 t1.regs.rsp.toBitVec ⋆
        (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M st.canong st.samerows ⋆
          (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (NaugraphAt S.capD (ptr S.ws) ⋆ (Heap ⋆
            (nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
              (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (K ⋆ ((oframeR E.a).At b ⋆
                (Low E 0 128 ⋆ Z))))))))))) := by
    rw [hrsp1]; exact fp_conv (by ac_rfl) hc1
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_updatecan_spec ctx.g S.g S.gw st.canong S.canong
    st.canonlab S.pCL st.samerows S.M S.capD (ptr S.ws) _ _)) ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩,
      hrdi1, hrsi1, hrdx1, hrcx1, hr81, by rw [hr91]; exact hr9, hsi.canongSize,
      hsi.canonlabSize, hcl, hcls, hsi.samerows, hnl, hM1, hMl, hnM, by omega, hT1.2.1⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  rintro os' t2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, hm2⟩, -⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hrsp2' : t2.regs.rsp.toBitVec = E.a := by rw [hrsp2, hrsp1]; bv_omega
  have hB2 : t2.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆
      (nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
        (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M
          (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab st.samerows) n ⋆
          (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
            (NaugraphAt S.capD (ptr S.ws) ⋆ (Heap ⋆ (K ⋆ Z))))))))) := by
    rw [obody_call E 0 128 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Owned.zero, emp_sep]
    rw [hrsp1] at hm2
    exact fp_conv (by ac_rfl) hm2
  refine run019 (oseg_w1 E b t2 _ n S.M _ S.g S.canong (by omega) hED' (by omega) (by omega)
    rfl rfl rfl rfl rfl hrsp2' hB2) hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hrdi3, hrsi3, hrdx3, hrcx3, hr83, hr93, hrbx3, hrbp3, h123, h133,
    h143, h153, hdf3, hm3⟩ hT3
  simp only at hpc3 hrsp3 hrdi3 hrsi3 hrdx3 hrcx3 hr83 hr93 hrbx3 hrbp3 h123 h133 h143 h153 hdf3 hm3 hT3
  subst hpc3
  rw [tcl_target]
  rw [oframe_focus_sr] at hm3
  have hm3a : t3.dmem =⋆ CanongAt S.canong S.M
      (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab st.samerows) n ⋆
      (RetCell (chunk019.toExecutable.addrOf 736) (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 144 (E.a - BitVec.ofNat 64 8) ⋆ (GraphAt S.g S.M S.gw ctx.g ⋆
          (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (cell 4 (E.a + BitVec.ofNat 64 0x4c) (b .sr) ⋆
            (NaugraphAt S.capD (ptr S.ws) ⋆ (Heap ⋆
              (nautyR.At (setF (bssOf S n st false (chainHead chain) fr) .samerows n) ⋆
                (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (K ⋆ ((oframeR E.a).rest b .sr ⋆
                  (Low E 0 144 ⋆ Z)))))))))))) := fp_conv (by ac_rfl) hm3
  obtain ⟨cw, hm3b⟩ := canong_graph hm3a
  have hF3 : t3.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 736) t3.regs.rsp.toBitVec ⋆
      (Reserve 144 t3.regs.rsp.toBitVec ⋆ (GraphAt S.g S.M S.gw ctx.g ⋆
        (GraphAt S.canong S.M cw (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab
          st.samerows) ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (cell 4 (E.a + BitVec.ofNat 64 0x4c) (b .sr) ⋆
          (NaugraphAt S.capD (ptr S.ws) ⋆ (Heap ⋆
            (nautyR.At (setF (bssOf S n st false (chainHead chain) fr) .samerows n) ⋆
              (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆ (K ⋆ ((oframeR E.a).rest b .sr ⋆
                (Low E 0 144 ⋆ Z)))))))))))) := by
    rw [hrsp3]; exact fp_conv (by ac_rfl) hm3b
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_testcanlab_spec ctx.g S.g S.gw
    (Hex.GraphIso.Nauty.updatecan ctx st.canong st.canonlab st.samerows) S.canong cw st.lab S.lab
    (E.a + BitVec.ofNat 64 0x4c) (b .sr) S.M S.capD (ptr S.ws) _ _))
    ⟨⟨⟨?_, by rw [hdf3, hdf2], hF3⟩, hrdi3, hrsi3, by rw [hrdx3, s12, h121]; exact hr12, hrcx3,
      hr83, hr93, hsi.labSize, hsi.labSmall, hsi.labSurj, hnl, hM1, hMl, hnM, hT3.2.1⟩, hT3⟩ ?_
  · show t3.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp3]; simp only [Env.a]; bv_omega
  rintro os2 t4 ⟨⟨rfl, ⟨hrsp4, hdf4, hsv4, hm4⟩, hrax4, -⟩, hT4⟩
  obtain ⟨tbx, tbp, t12, t13, t14, t15⟩ := hsv4
  have hrsp4' : t4.regs.rsp.toBitVec = E.a := by rw [hrsp4, hrsp3]; bv_omega
  rw [hrsp3] at hm4
  have hm4a : t4.dmem =⋆ GraphAt S.canong S.M cw (Hex.GraphIso.Nauty.updatecan ctx st.canong
      st.canonlab st.samerows) ⋆
      (cell 4 (E.a + BitVec.ofNat 64 0x4c) (o721Sr ctx st : Int) ⋆ ((oframeR E.a).rest b .sr ⋆
        (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (Reserve 144 (E.a - BitVec.ofNat 64 8) ⋆
          (Low E 0 144 ⋆ (nautyR.At (setF (bssOf S n st false (chainHead chain) fr) .samerows n) ⋆
          (GraphAt S.g S.M S.gw ctx.g ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
            (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (NaugraphAt S.capD (ptr S.ws) ⋆
              (K ⋆ (Heap ⋆ Z)))))))))))) :=
    fp_conv (by ac_rfl) hm4
  have hm4b := graph_canong hm4a
  have h' : t4.dmem =⋆ cell 4 (E.a + BitVec.ofNat 64 0x4c) (o721Sr ctx st : Int) ⋆
      ((oframeR E.a).rest b .sr ⋆ ((Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
        (Reserve 144 (E.a - BitVec.ofNat 64 8) ⋆ Low E 0 144)) ⋆
        (nautyR.At (setF (bssOf S n st false (chainHead chain) fr) .samerows n) ⋆
        (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M (Hex.GraphIso.Nauty.updatecan
          ctx st.canong st.canonlab st.samerows) n ⋆ (CellsAt 4 S.pCL (arrInt st.canonlab) n ⋆
          (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (NaugraphAt S.capD (ptr S.ws) ⋆
            (K ⋆ (Heap ⋆ Z)))))))))) := fp_conv (by ac_rfl) hm4b
  have h'' := oframe_unfocus_sr h'
  have e : bssOf S n (o721U ctx st) false (chainHead chain) fr =
      setF (bssOf S n st false (chainHead chain) fr) .samerows n := by
    rw [bssOf_setF_samerows]; funext g; cases g <;> rfl
  have hm4c : t4.dmem =⋆ nautyR.At (bssOf S n (o721U ctx st) false (chainHead chain) fr) ⋆
      (GraphAt S.g S.M S.gw ctx.g ⋆ (CanongAt S.canong S.M (o721U ctx st).canong
        (o721U ctx st).samerows ⋆ (CellsAt 4 S.pCL (arrInt (o721U ctx st).canonlab) n ⋆
          (CellsAt 4 S.lab (arrInt (o721U ctx st).lab) n ⋆ (NaugraphAt S.capD (ptr S.ws) ⋆
            (K ⋆ ((Heap ⋆ Z) ⋆ ((oframeR E.a).At (setF b .sr (o721Sr ctx st)) ⋆
              (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (Reserve 144 (E.a - BitVec.ofNat 64 8) ⋆
                Low E 0 144)))))))))) := by
    rw [e]
    exact fp_conv (by ac_rfl) h''
  have hsi1 := o721U_sinv (ctx := ctx) hsi
  have hB4 : OBody E (setF b .sr (o721Sr ctx st))
      (NautyStatics S ctx (o721U ctx st) false false chain ⋆ (Heap ⋆ Z)) t4 := by
    have := hback (o721U ctx st) fr t4.dmem _ hsi1 rfl rfl hm4c
    show t4.dmem =⋆ _ ⋆ (Outer E ⋆ _)
    rw [obody_call E 0 144 (by omega) hED', show (0 : Nat) + 8 = 8 from rfl, Owned.zero, emp_sep]
    exact fp_conv (by ac_rfl) this
  have hm5 : t4.dmem =⋆ NautyStatics S ctx (o721U ctx st) false false chain ⋆
      ((Heap ⋆ Z) ⋆ ((oframeR E.a).At (setF b .sr (o721Sr ctx st)) ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hB4
  obtain ⟨r1, r2, -⟩ := NautyVerified.Spec.testcanlab_range ctx (o721U ctx st).canong
    (o721U ctx st).lab
  refine run019 (oseg_w2 t4 S ctx (o721U ctx st) false false chain _
    (Hex.GraphIso.Nauty.testcanlab ctx (o721U ctx st).canong (o721U ctx st).lab).1 ⟨r1, r2⟩
    hrax4 (o721St_sinv hsi) hm5) hT4 ?_
  rintro ⟨t5, pc5⟩ ⟨hpc5, hm6, hrcx6, f1, f2, f3, f4, f5, f6, f7, f8⟩ hT5
  simp only at hpc5 hm6 hrcx6 f1 f2 f3 f4 f5 f6 f7 f8 hT5
  subst hpc5
  exact hk t5 (fp_conv (by ac_rfl) hm6) hrcx6 (by rw [f1]; exact hrsp4') (by rw [f2, hdf4])
    (by rw [f3, tbx, hrbx3, sbx, hrbx1]) (by rw [f4, tbp, hrbp3, sbp, hrbp1])
    (by rw [f5, t12, h123, s12, h121]) (by rw [f6, t13, h133, s13, h131])
    (by rw [f7, t14, h143, s14, h141]) (by rw [f8, t15, h153, s15, h151]) hT5

end C

end Track4.Search.Othernode
