import Track4.Fn.Search.Othernode.Fmseg

/-!
# `othernode0`: the `fmptn` block of the prune tail in the process (index 252 to 274)

* Pure: `sinv_autos`, `autos0` (the workspace before the push: the last pair dropped if it is
  full), `pushAuto_with`, `pruneReturn_eq` (HexGraphIso's `pruneReturn` with `onewlevel`).
* `ORestA`, `nrest_split`: `NautyRest` as `lab`, `ptn`, the workspace and the rest.
* `ofm_tail` (256 to 274): the `fmptn` call through `dense_fmptn_spec` into the workspace's
  next pair (`autosAt_carve`), then `fmptr += 2 M`.
* `ofm_proc` (252 to 274): `fmptr == worktop` (`L402af3`, the full workspace) first, then
  `ofm_tail`; afterwards the statics hold `pushAuto st (fmptn lab ptn noncheaplevel n)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)
open Track4.Search.Firstpath (Env Outer Low fp_conv owned_pull owned_of_stackInt)

variable {n : Nat}

theorem sinv_autos {st : Search n} (h : SInv st) (a : Array (VSet n × VSet n)) :
    SInv { st with autos := a } :=
  ⟨h.labSize, h.labSmall, h.labSurj, h.ptnSize, h.ptnVals, h.ptnLast, h.orbitsSmall, h.codesSmall,
    h.firsttcRange, h.workpermSmall, h.samerows, h.orbitsSize, h.workpermSize, h.firstlabSize,
    h.canonlabSize, h.firstcodeSize, h.canoncodeSize, h.firsttcSize, h.canongSize, h.scalars,
    h.wsCap, h.maxlevelLe, h.numorbitsLe, h.orbitsDesc⟩

/-- The workspace before the push: `fmptr == worktop` drops the last pair first. -/
abbrev autos0 (st : Search n) : Array (VSet n × VSet n) :=
  if st.autos.size = 500 then st.autos.pop else st.autos

theorem autos0_size {st : Search n} (hs : st.autos.size ≤ 500) : (autos0 st).size < 500 := by
  unfold autos0; split
  · simp only [Array.size_pop]; omega
  · omega

theorem pushAuto_with (st : Search n) (p : VSet n × VSet n) (h : st.wsCap = 500)
    (hs : st.autos.size ≤ 500) :
    Hex.GraphIso.Nauty.pushAuto st p = { st with autos := (autos0 st).push p } := by
  unfold Hex.GraphIso.Nauty.pushAuto autos0
  by_cases hk : st.autos.size = 500
  · have hb : (st.autos.size == st.wsCap) = true := by rw [hk, h]; rfl
    rw [_root_.if_pos hb, _root_.if_pos hk, pop_push_eq_set _ _ (st.wsCap - 1) (by rw [h]; omega)]
  · have hb : (st.autos.size == st.wsCap) = false := by rw [h]; exact beq_false_of_ne hk
    rw [_root_.if_neg (by rw [hb]; decide), _root_.if_neg hk]

theorem pruneReturn_eq (level : Nat) (st : Search n) :
    Hex.GraphIso.Nauty.pruneReturn level st =
      if level = st.noncheaplevel then (.unwind (onewlevel st).toNat false, st)
      else (.unwind (onewlevel st).toNat (onewlevel st != (st.gcaFirst : Int)),
        Hex.GraphIso.Nauty.pushAuto st
          (Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n)) := by
  have hf : ∀ p, (Hex.GraphIso.Nauty.pushAuto st p).allsamelevel = st.allsamelevel ∧
      (Hex.GraphIso.Nauty.pushAuto st p).eqlevCanon = st.eqlevCanon ∧
      (Hex.GraphIso.Nauty.pushAuto st p).noncheaplevel = st.noncheaplevel ∧
      (Hex.GraphIso.Nauty.pushAuto st p).gcaFirst = st.gcaFirst := by
    intro p; unfold Hex.GraphIso.Nauty.pushAuto; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  unfold Hex.GraphIso.Nauty.pruneReturn onewlevel osave
  by_cases h : level = st.noncheaplevel
  · simp [h]
  · simp [h, hf]

/-- `NautyRest` without `lab`, `ptn` and the workspace. -/
def ORestA (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  StatsAt S.stats st pre ⋆ ((CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
    SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
    (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
    ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
    ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
    ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
    ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
    CanongAt S.canong S.M st.canong st.samerows ⋆ GraphAt S.g S.M S.gw ctx.g) ⋆
    (WorkAt S ⋆ TcChainAt S.M chain))

theorem nrest_split (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre : Bool)
    (chain : List TcNode) :
    NautyRest S ctx st pre chain = CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (AutosAt S.ws S.M S.capD st.autos ⋆
        ORestA S ctx st pre chain)) := by
  unfold NautyRest ArraysAt ORestA; ac_rfl

theorem orestA_autos (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre : Bool)
    (chain : List TcNode) (a : Array (VSet n × VSet n)) :
    ORestA S ctx { st with autos := a } pre chain = ORestA S ctx st pre chain := rfl

theorem autosAt_size {ws : BitVec 64} {M capD : Nat} {autos : Array (VSet n × VSet n)}
    {Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ AutosAt ws M capD autos ⋆ Q) : autos.size ≤ 500 := by
  obtain ⟨_, _, _, _, ⟨_, h, _⟩, _⟩ := h; exact h


theorem wsAt_bound {ws : BitVec 64} {M capD k : Nat} (hw : ws.toNat + 8 * capD ≤ 2 ^ 47)
    (hc : 2 * wsPairs * M ≤ capD) (hk : k < 500) :
    (cellAddr 8 ws (2 * M * k)).toNat + 8 * M < 2 ^ 64 ∧
      (cellAddr 8 ws (2 * M * k + M)).toNat + 8 * M < 2 ^ 64 := by
  have h1 : 2 * M * k + 2 * M ≤ 2 * wsPairs * M := by
    have := Nat.mul_le_mul_left (2 * M) (show k + 1 ≤ 500 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only [wsPairs]; rw [Nat.mul_right_comm 2 500 M]; exact this
  simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize 2 * M * k = j at h1
  constructor <;> omega

theorem autosAt_size2 {ws : BitVec 64} {M capD : Nat} {autos : Array (VSet n × VSet n)}
    {P Q : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (AutosAt ws M capD autos ⋆ Q)) :
    autos.size ≤ 500 := by
  obtain ⟨_, _, _, _, _, h2⟩ := h; exact autosAt_size h2

theorem sep_mid {P Q Q' R : Mem 64 → Prop} {m : Mem 64} (hq : ∀ m, Q m → Q' m)
    (h : m =⋆ P ⋆ (Q ⋆ R)) : m =⋆ P ⋆ (Q' ⋆ R) :=
  sep_mono (fun _ h => h) (fun _ h => sep_mono hq (fun _ h => h) h) h

theorem sep_mid2 {A P Q Q' R : Mem 64 → Prop} {m : Mem 64} (hq : ∀ m, Q m → Q' m)
    (h : m =⋆ A ⋆ (P ⋆ (Q ⋆ R))) : m =⋆ A ⋆ (P ⋆ (Q' ⋆ R)) :=
  sep_mono (fun _ h => h) (fun _ h => sep_mid hq h) h

theorem owned16 (a : BitVec 64) :
    Owned 16 (a - BitVec.ofNat 64 16) = Owned 8 (a - 16#64) ⋆ Owned 8 (a - 8#64) := by
  rw [show a - 8#64 = (a - 16#64) + BitVec.ofNat 64 8 by bv_omega]
  exact Owned.split 8 8 _ (by decide)

section P
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **The `fmptn` call** (256 to 274): `fmptn(lab, ptn, noncheaplevel, fmptr, fmptr + M, M, n)`
into the workspace's next pair (pair `a0.size`), then `fmptr += 2 M`. -/
theorem ofm_tail (E : Env) (S : SLoc) (st : Search n) (hd : BitVec 64) (fr : NautyF → Int)
    (a0 : Array (VSet n × VSet n)) (W : Mem 64 → Prop) (s : MachineData) (os : OS)
    (G : Proc → Prop)
    (hal : E.r.toNat % 16 = 8) (hsi : SInv st) (hok : S.Ok n) (hnc1 : 1 ≤ st.noncheaplevel)
    (ha0 : a0.size < 500)
    (hm : s.dmem =⋆ Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆
      (nautyR.At (bssOf S n { st with autos := a0 } false hd fr) ⋆ (Owned 8 (E.a - 8#64) ⋆
      (Reserve 80 (E.a - 24#64) ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (AutosAt S.ws S.M S.capD a0 ⋆ W))))))))
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrcx : s.regs.rcx.toBitVec = wsAt S.ws S.M a0.size)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn) (hT : Tabs s)
    (hk : ∀ s', (s'.dmem =⋆ Owned 8 (E.a - 24#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆
        (Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆
        (nautyR.At (bssOf S n { st with autos :=
          (a0.push (Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n)) } false hd fr) ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
        (AutosAt S.ws S.M S.capD
          (a0.push (Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n)) ⋆ W)))))))) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel →
      s'.regs.r15.toBitVec.setWidth 32 = 1#32 →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 274⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 256⟩, os, none⟩ := by
  have hMl := hok.Mlt
  have hnl := hok.nlt
  have hncl : st.noncheaplevel < 2 ^ 31 := hsi.scalars.2.2.1
  refine run019 (oseg_f2 E s _ _ S.M n (by omega) rfl hrsp hr9 hm) hT ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrdi2, hrsi2, hrcx2, hr82, hr92, hrdx2, hr152, hrbx2, hrbp2,
    hr122, hr132, hr142, hm2⟩ hT2
  simp only at hpc2 hrsp2 hdf2 hrdi2 hrsi2 hrcx2 hr82 hr92 hrdx2 hr152 hrbx2 hrbp2 hr122 hr132
  simp only at hr142 hm2 hT2
  subst hpc2
  show Eventually (Proc.step denseImage) G (⟨⟨s2, ofmret + 14564⟩, os, none⟩ : Proc)
  rw [ofmptn_target]
  generalize hp : Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n = p at hk
  generalize hB0 : bssOf S n { st with autos := a0 } false hd fr = b0 at hm2
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ : (AutosAt S.ws S.M S.capD a0 ⋆
      (RetCell ofmret (E.a - 24#64) ⋆ (StackInt (E.a - 16#64) n ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      (nautyR.At b0 ⋆ (Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆ W)))))))) s2.dmem :=
    fp_conv (by ac_rfl) hm2
  obtain ⟨wf, wm, F, hA1, hback⟩ := autosAt_carve (Q := emp) (m := mA)
    (by rw [sep_emp]; exact hA) ha0
  have hm3 : s2.dmem =⋆ RetCell ofmret s2.regs.rsp.toBitVec ⋆
      (Reserve 80 s2.regs.rsp.toBitVec ⋆ (StackInt (s2.regs.rsp.toBitVec + 8) n ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf) S.M ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm) S.M ⋆
      ((F ⋆ emp) ⋆ (nautyR.At b0 ⋆ (Owned 8 (E.a - 8#64) ⋆ W))))))))) := by
    rw [hrsp2, show E.a - 24#64 + 8 = E.a - 16#64 by bv_omega]
    have h0 : s2.dmem =⋆ (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf) S.M ⋆
        (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm) S.M ⋆ (F ⋆ emp))) ⋆
        (RetCell ofmret (E.a - 24#64) ⋆ (StackInt (E.a - 16#64) n ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
        (nautyR.At b0 ⋆ (Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆ W))))))) :=
      ⟨mA, mB, huA, hdA, hA1, hB⟩
    exact fp_conv (by ac_rfl) h0
  obtain ⟨hpf, hpm⟩ := wsAt_bound (k := a0.size) (M := S.M) hok.wsLt hok.capWs ha0
  refine ProcSpec.call (ProcSpec.tabs (Track4.Fn.dense_fmptn_spec n S.lab S.ptn st.lab st.ptn
    st.noncheaplevel (cellAddr 8 S.ws (2 * S.M * a0.size))
    (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) S.M wf wm
    ((F ⋆ emp) ⋆ (nautyR.At b0 ⋆ (Owned 8 (E.a - 8#64) ⋆ W))) ofmret))
    ⟨⟨⟨?_, by rw [hdf2, hdf], hm3⟩, by rw [hrdi2]; exact hr12, by rw [hrsi2]; exact hrbp,
      by rw [hrdx2]; exact hrdx, by rw [hrcx2, hrcx]; rfl, ?_, by rw [hr92]; exact hr9,
      hsi.ptnSize, hsi.labSmall, ?_, by have := hsi.ptnLast; omega, by omega, hncl, hok.M1,
      by omega, hok.nM, hpf, hpm, hT2.2.1.1, hT2.2.1.2⟩, hT2⟩ ?_
  · show s2.regs.rsp.toBitVec.toNat % 16 = 8
    have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
    rw [hrsp2]; simp only [Env.a]; bv_omega
  · rw [hr82, hrcx]; simp only [cellAddr, wsAt]
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  · intro x hx
    rcases hsi.ptnVals x hx with h | h
    · omega
    · rw [h]; decide
  rintro os' s3 ⟨⟨rfl, wf', wm', hr1, hr2, hrsp3, hdf3, hsv3, hm4⟩, hT3⟩
  rw [hp] at hr1 hr2
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv3
  rw [hrsp2] at hrsp3 hm4
  rw [show E.a - 24#64 + 8 = E.a - 16#64 by bv_omega] at hrsp3 hm4
  have hm5 : s3.dmem =⋆ (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size)) (words wf') S.M ⋆
      (CellsAt 8 (cellAddr 8 S.ws (2 * S.M * a0.size + S.M)) (words wm') S.M ⋆ (F ⋆ emp))) ⋆
      (Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆ (nautyR.At b0 ⋆
      (Owned 8 (E.a - 24#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ W))))))) := by
    exact fp_conv (by ac_rfl) (sep_mid2 (Q' := Owned 8 (E.a - 16#64)) (fun _ h => owned_of_stackInt h) hm4)
  have hm6 : s3.dmem =⋆ AutosAt S.ws S.M S.capD (a0.push p) ⋆
      (Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆ (nautyR.At b0 ⋆
      (Owned 8 (E.a - 24#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ W))))))) :=
    sep_mono (fun m' h => by have := hback p wf' wm' m' hr1 hr2 h; rwa [sep_emp] at this)
      (fun _ h => h) hm5
  have hm7 : s3.dmem =⋆ Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆ (nautyR.At b0 ⋆
      (Owned 8 (E.a - 24#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆
      (CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      (AutosAt S.ws S.M S.capD (a0.push p) ⋆ W))))))) := fp_conv (by ac_rfl) hm6
  subst hB0
  refine run019 (oseg_f3 E s3 _ _ S.M st.noncheaplevel (by omega) hncl (wsAt S.ws S.M a0.size) rfl rfl rfl
    hrsp3 hm7)
    hT3 ?_
  rintro ⟨s4, pc4⟩ ⟨hpc4, hm8, hrsp4, hdf4, hrdx4, hrbx4, hrbp4, hr124, hr134, hr144, hr154⟩ hT4
  simp only at hpc4 hm8 hrsp4 hdf4 hrdx4 hrbx4 hrbp4 hr124 hr134 hr144 hr154 hT4
  subst hpc4
  rw [wsAt_succ] at hm8
  simp only [wsAt] at hm8
  rw [bssOf_setF_fmptr (st := { st with autos := a0 }) (st' := { st with autos := a0.push p }) (a0.size + 1)
    (by simp) rfl] at hm8
  refine hk s4 (fp_conv (by ac_rfl) hm8) hrsp4 (by rw [hdf4, hdf3]) hrdx4
    (by rw [hr154, s15]; exact hr152) (by rw [hrbx4, sbx, hrbx2]) (by rw [hrbp4, sbp, hrbp2])
    (by rw [hr124, s12, hr122]) (by rw [hr134, s13, hr132]) (by rw [hr144, s14, hr142]) hT4

set_option maxHeartbeats 4000000 in
/-- **The `fmptn` block** (252 to 274): if `fmptr == worktop` (the workspace is full) the last
pair is dropped first; then `ofm_tail`. Afterwards the statics hold
`pushAuto st (fmptn lab ptn noncheaplevel n)`, `r15d = 1`. -/
theorem ofm_proc (E : Env) (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (chain : List TcNode) (b : OP → Int) (Y : Mem 64 → Prop) (s : MachineData) (os : OS)
    (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hnc1 : 1 ≤ st.noncheaplevel)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel)
    (hr12 : s.regs.r12.toBitVec = S.lab) (hrbp : s.regs.rbp.toBitVec = S.ptn) (hT : Tabs s)
    (hk : ∀ s', OBody E b (NautyStatics S ctx (Hex.GraphIso.Nauty.pushAuto st
        (Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n)) false false chain ⋆ Y) s' →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 st.noncheaplevel →
      s'.regs.r15.toBitVec.setWidth 32 = 1#32 →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 274⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 252⟩, os, none⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆
      (NautyStatics S ctx st false false chain ⋆ Y)) := hB
  rw [obody_call E 16 80 (by omega) hED', owned16] at hm0
  simp only [Nat.reduceAdd] at hm0
  generalize hW : (oframeR E.a).At b ⋆ (Low E 16 80 ⋆ Y) = W
  have hm1 : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆ (Owned 8 (E.a - 24#64) ⋆
      (Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆ W)))) := by
    rw [← hW]; exact fp_conv (by ac_rfl) hm0
  clear hm0
  obtain ⟨hsi, hok, fr, hm2⟩ := NautyStatics.open hm1
  rw [nrest_split] at hm2
  have hm3 : s.dmem =⋆ nautyR.At (bssOf S n st false (chainHead chain) fr) ⋆
      (AutosAt S.ws S.M S.capD st.autos ⋆ (Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆
      (Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (ORestA S ctx st false chain ⋆ W)))))))) :=
    fp_conv (by ac_rfl) hm2
  have hsz := autosAt_size2 hm3
  have hMl := hok.Mlt
  have tail : ∀ s', (s'.dmem =⋆ Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆
      (nautyR.At (bssOf S n { st with autos := autos0 st } false (chainHead chain) fr) ⋆
      (Owned 8 (E.a - 8#64) ⋆ (Reserve 80 (E.a - 24#64) ⋆ (CellsAt 4 S.lab (arrInt st.lab) n ⋆
      (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆ (AutosAt S.ws S.M S.capD (autos0 st) ⋆
      (ORestA S ctx st false chain ⋆ W))))))))) →
      s'.regs.rsp.toBitVec = E.a → s'.df = false →
      s'.regs.rcx.toBitVec = wsAt S.ws S.M (autos0 st).size →
      s'.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M →
      s'.regs.rdx = s.regs.rdx → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 256⟩, os, none⟩ := by
    intro s' hm' hrsp' hdf' hrcx' hr9' hrdx' hrbx' hrbp' hr12' hr13' hr14' hT'
    refine ofm_tail E S st (chainHead chain) fr (autos0 st) (ORestA S ctx st false chain ⋆ W) s'
      os G hal hsi hok hnc1 (autos0_size hsz) hm' hrsp' hdf' hrcx' hr9' (by rw [hrdx']; exact hrdx)
      (by rw [hr12']; exact hr12) (by rw [hrbp']; exact hrbp) hT' ?_
    intro s'' hm'' hrsp'' hdf'' hrdx'' hr15'' hrbx'' hrbp'' hr12'' hr13'' hr14'' hT''
    refine hk s'' ?_ hrsp'' hdf'' hrdx'' hr15'' (by rw [hrbx'', hrbx'])
      (by rw [hrbp'', hrbp']) (by rw [hr12'', hr12']) (by rw [hr13'', hr13'])
      (by rw [hr14'', hr14']) hT''
    rw [pushAuto_with st _ hsi.wsCap hsz]
    show s''.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx _ false false chain ⋆ Y))
    rw [obody_call E 16 80 (by omega) hED', owned16]
    simp only [Nat.reduceAdd]
    have hc : s''.dmem =⋆ NautyStatics S ctx { st with autos := ((autos0 st).push
        (Hex.GraphIso.Nauty.fmptn st.lab st.ptn st.noncheaplevel n)) } false false chain ⋆
        (Owned 8 (E.a - 24#64) ⋆ (Owned 8 (E.a - 16#64) ⋆ (Owned 8 (E.a - 8#64) ⋆
        (Reserve 80 (E.a - 24#64) ⋆ W)))) := by
      refine NautyStatics.close (sinv_autos hsi _) hok (fr := fr) ?_
      rw [nrest_split, orestA_autos]
      dsimp only
      exact fp_conv (by ac_rfl) hm''
    rw [← hW] at hc
    exact fp_conv (by ac_rfl) hc
  refine run019 (oseg_f0 s _ _ S.ws S.M st.autos.size hsz (by omega) hok.M1 rfl rfl rfl hm3) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrcx1, hr91, hrdx1, hrbx1, hrbp1, hr121, hr131, hr141,
    -⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrcx1 hr91 hrdx1 hrbx1 hrbp1 hr121 hr131 hr141 hT1
  subst hpc1
  by_cases hq : st.autos.size = 500
  · rw [_root_.if_pos hq]
    have ha : autos0 st = st.autos.pop := by unfold autos0; rw [_root_.if_pos hq]
    refine run019 (oseg_f1 s1 _ _ S.ws S.M st.autos.size (by omega) hsz (by omega) hrcx1 hr91
      (by rw [hdm1]; exact hm3)) hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm4, hrsp2, hdf2, hrcx2, hr92, hrdx2, hrbx2, hrbp2, hr122, hr132, hr142,
      -⟩ hT2
    simp only at hpc2 hm4 hrsp2 hdf2 hrcx2 hr92 hrdx2 hrbx2 hrbp2 hr122 hr132 hr142 hT2
    subst hpc2
    simp only [wsAt] at hm4
    rw [bssOf_setF_fmptr (st := st) (st' := { st with autos := st.autos.pop }) (st.autos.size - 1)
      (by simp) rfl] at hm4
    refine tail s2 ?_ (by rw [hrsp2, hrsp1]; exact hrsp) (by rw [hdf2, hdf1, hdf])
      (by rw [hrcx2, ha]; simp) (by rw [hr92]; exact hr91) (by rw [hrdx2, hrdx1])
      (by rw [hrbx2, hrbx1]) (by rw [hrbp2, hrbp1]) (by rw [hr122, hr121]) (by rw [hr132, hr131])
      (by rw [hr142, hr141]) hT2
    rw [ha]
    exact fp_conv (by ac_rfl) (sep_mid (Q' := AutosAt S.ws S.M S.capD st.autos.pop) (fun _ h => autosAt_pop h) hm4)
  · rw [_root_.if_neg hq]
    have ha : autos0 st = st.autos := by unfold autos0; rw [_root_.if_neg hq]
    refine tail s1 ?_ (by rw [hrsp1]; exact hrsp) (by rw [hdf1, hdf]) (by rw [hrcx1, ha]) hr91
      hrdx1 hrbx1 hrbp1 hr121 hr131 hr141 hT1
    rw [ha, hdm1, show ({ st with autos := st.autos } : Search n) = st from rfl]
    exact fp_conv (by ac_rfl) hm3

end P

end Track4.Search.Othernode
