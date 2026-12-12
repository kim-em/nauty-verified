import Track4.Fn.Search.Firstpath.Bk
import Track4.Fn.Breakout

/-!
# `firstpathnode0`: the child's `breakout` call in the process

* `BkQ`, `statics_bk`: the statics with `lab`, `ptn` and `active`'s words cut out, and put back
  as `brokenSt level tc tv st`'s.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search VSet)
open NautyVerified.Spec (SetRep)

/-- Everything `NautyStatics` holds besides `lab`, `ptn` and `active`'s first `M` words. -/
def BkQ0 {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanongAt S.canong S.M st.canong st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      GraphAt S.g S.M S.gw ctx.g) ⋆ (WorkAt S ⋆ TcChainAt S.M chain))))

/-- `BkQ0` and the words of `active` past the first `M`. -/
def BkQ {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  Owned (8 * (S.capA - S.M)) (cellAddr 8 S.pA S.M) ⋆ BkQ0 S ctx st pre nsp chain

theorem statics_bk_eq {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (R : Mem 64 → Prop) :
    (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
    SetCap S.pA S.M S.capA st.active ⋆ ((CellsAt 4 S.lab (arrInt st.lab) n ⋆
      CellsAt 4 S.ptn (arrInt st.ptn) n) ⋆ (BkQ0 S ctx st pre nsp chain ⋆ R)) := by
  unfold ArraysAt BkQ0
  ac_rfl

/-- **The statics, cut for `breakout`**, and put back as `brokenSt level tc tv st`'s. -/
theorem statics_bk {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ ∃ ws : Nat → BitVec 64, SetRep ws S.M st.active ∧
      (m =⋆ CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
        (CellsAt 8 S.pA (words ws) S.M ⋆ (BkQ S ctx st pre nsp chain ⋆ R)))) ∧
      ∀ (level tc tv : Nat) (ws' : Nat → BitVec 64) (R' : Mem 64 → Prop) (m' : Mem 64),
        SInv (brokenSt level tc tv st) → SetRep ws' S.M (brokenSt level tc tv st).active →
        (m' =⋆ CellsAt 4 S.lab (arrInt (brokenSt level tc tv st).lab) n ⋆
          (CellsAt 4 S.ptn (arrInt (brokenSt level tc tv st).ptn) n ⋆
          (CellsAt 8 S.pA (words ws') S.M ⋆ (BkQ S ctx st pre nsp chain ⋆ R')))) →
        m' =⋆ NautyStatics S ctx (brokenSt level tc tv st) pre nsp chain ⋆ R' := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure, statics_bk_eq] at h
  obtain ⟨hi, hok, h⟩ := h
  unfold SetCap at h
  rw [sep_ex] at h
  obtain ⟨ws, h⟩ := h
  rw [sep_pure] at h
  obtain ⟨hrep, h⟩ := h
  unfold ArrCap at h
  refine ⟨hi, hok, ws, hrep, fp_conv (by unfold BkQ; ac_rfl) h, ?_⟩
  intro level tc tv ws' R' m' hi' hrep' h'
  unfold NautyStatics
  rw [sep_pure, sep_pure, statics_bk_eq]
  refine ⟨hi', hok, ?_⟩
  unfold SetCap
  rw [sep_ex]
  refine ⟨ws', ?_⟩
  rw [sep_pure]
  refine ⟨hrep', ?_⟩
  unfold ArrCap
  have eQ : BkQ0 S ctx (brokenSt level tc tv st) pre nsp chain = BkQ0 S ctx st pre nsp chain := rfl
  rw [eQ]
  exact fp_conv (by unfold BkQ; ac_rfl) h'

section targets
set_option maxRecDepth 100000

/-- The return address of the child's `call breakout` (index 162). -/
noncomputable abbrev bret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 163)

set_option maxHeartbeats 0 in
theorem bret_target : bret + 12163 = Fn.denseBreakout := by
  rw [Fn.denseBreakout, ← chunk035_addrOf' 0 (by decide)]
  decide +kernel

end targets

/-- At index 163, after `breakout`: the loop head's state with the statics holding
`brokenSt level tc tv s'`, `rsp = E.a - 16` (the pad and the pushed `m` still on the stack) and
`r13 = tv`. -/
def AtBk (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx (brokenSt level tc.toNat tv s') pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncv ∧ b .tcThis = nd.1.toInt ∧ b .v08 = tv1 ∧ b .labS = E.t.regs.rdi.toBitVec.toInt ∧
    b .lvl1 = ((level + 1 : Nat) : Int) ∧ b .tc = tc ∧ b .tcsz = tcsz ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧
    s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16 ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 idx ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 tv ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 tv

set_option maxHeartbeats 4000000 in
/-- **The child's `breakout`** (index 154 to 163). -/
theorem bk_proc (E : Env) {n k : Nat} (G : Hex.GraphIso.Colored n k) (S : SLoc) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) (os : OS)
    (Gp : Proc → Prop)
    (hED : 224 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (htc0 : 0 ≤ tc) (hl : level + 1 < 2 ^ 31)
    (hsw : Track4Sweep.SweepOkFirst G level ncv tc.toNat tv1 cl (some tv) s')
    (hA : AtHead E S (ctxOf G) pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 tv) (hT : Tabs s)
    (hk : ∀ s1, AtBk E S (ctxOf G) pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s' idx s1 →
      Tabs s1 →
      Eventually (Proc.step denseImage) Gp ⟨⟨s1, bret⟩, os, none⟩) :
    Eventually (Proc.step denseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 154)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc', htcsz,
    hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12⟩ := hA
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  refine run020 (seg_bk E b s S (ctxOf G) s' pre nsp chain (Heap ⋆ Z) hED hED' hrsp hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hrdi1, hrsi1, hrdx1, hrcx1, hr81, hr91, hrbx1, hrbp1, h121, h131,
    h141, h151, hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hrdi1 hrsi1 hrdx1 hrcx1 hr81 hr91 hrbx1 hrbp1 h121 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  show Eventually (Proc.step denseImage) Gp (⟨⟨t1, bret + 12163⟩, os, none⟩ : Proc)
  rw [bret_target]
  have hm2 : t1.dmem =⋆ NautyStatics S (ctxOf G) s' pre nsp chain ⋆
      (RetCell bret (E.a - BitVec.ofNat 64 24) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
      (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rdx.toBitVec.toInt ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ (Heap ⋆ Z))))))) :=
    fp_conv (by ac_rfl) hm1
  obtain ⟨hsi, hS, ws, hws, hm3, hback⟩ := statics_bk hm2
  have hnl := hS.nlt
  have hMl := hS.Mlt
  have hM1 := hS.M1
  have hnM := hS.nM
  obtain ⟨htvn, htcn, hj⟩ := Track4Sweep.SweepOkFirst.pos hsw
  have htcN : tc = (tc.toNat : Int) := (Int.toNat_of_nonneg htc0).symm
  have hF : t1.dmem =⋆ RetCell bret t1.regs.rsp.toBitVec ⋆ (Reserve 64 t1.regs.rsp.toBitVec ⋆
      Fn.Breakout.BRest t1.regs.rsp.toBitVec (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆
        (Low E 16 64 ⋆ (BkQ S (ctxOf G) s' pre nsp chain ⋆ (Heap ⋆ Z))))) n S.M S.lab S.ptn S.pA
        s'.lab s'.ptn ws) := by
    unfold Fn.Breakout.BRest
    rw [hrsp1, show E.a - BitVec.ofNat 64 24 + 8 = E.a - BitVec.ofNat 64 16 by bv_omega]
    have h : t1.dmem =⋆ RetCell bret (E.a - BitVec.ofNat 64 24) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆
        (cell 8 (E.a - BitVec.ofNat 64 16) s.regs.rdx.toBitVec.toInt ⋆
        (CellsAt 4 S.lab (arrInt s'.lab) n ⋆ (CellsAt 4 S.ptn (arrInt s'.ptn) n ⋆
        (CellsAt 8 S.pA (words ws) S.M ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆
        (Low E 16 64 ⋆ (BkQ S (ctxOf G) s' pre nsp chain ⋆ (Heap ⋆ Z)))))))))) :=
      fp_conv (by ac_rfl) hm3
    exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun _ h => stackInt_of_cell' (by rw [hrdx, BitVec.ofInt_natCast]) h) (fun _ h => h) h) h) h
  have hbrom := hT1.2.1
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_breakout_spec n S.M S.lab S.ptn S.pA s'.lab s'.ptn ws
      (level + 1) tc.toNat tv _ _))
    ⟨⟨⟨?_, by rw [hdf1, hdf], hF⟩, ?_, ?_, ?_, ?_, ?_, hr91, hsi.labSize, hsi.ptnSize, hsi.labSmall,
      hj, by omega, hl, hM1, by omega, hnM, by have := hS.pAlt; omega, hbrom.1, hbrom.2⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrdi1, hblab, BitVec.ofInt_toInt, hlab]
  · rw [hrsi1, hr14, hptn]
  · rw [hrdx1, hblv, BitVec.ofInt_natCast]
  · have e : BitVec.ofInt 32 tc = BitVec.ofNat 32 tc.toNat := by
      have h1 : BitVec.ofInt 32 tc = BitVec.ofInt 32 ((tc.toNat : Nat) : Int) := by
        rw [Int.toNat_of_nonneg htc0]
      rw [h1]; exact BitVec.ofInt_natCast _ _
    rw [hrcx1, hbtc', e]
  · rw [hr81, hr12]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
  rintro os' s2 ⟨⟨rfl, ⟨hrsp2, hdf2, hsv2, hm4⟩, hrep2⟩, hT2⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv2
  have hsiB : SInv (brokenSt level tc.toNat tv s') :=
    Track4Sweep.SInv.brokenFirst hS.n0
      (by unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega) (ctxOf G) 100 hsi hsw
  rw [hrsp1] at hm4
  unfold Fn.Breakout.BRest at hm4
  rw [show E.a - BitVec.ofNat 64 24 + 8 = E.a - BitVec.ofNat 64 16 by bv_omega] at hm4
  have hm5 := hback level tc.toNat tv _ (Owned 8 (E.a - BitVec.ofNat 64 24) ⋆
    (Reserve 64 (E.a - BitVec.ofNat 64 24) ⋆ (StackInt (E.a - BitVec.ofNat 64 16) S.M ⋆
    (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆ (Low E 16 64 ⋆ (Heap ⋆ Z)))))))
    s2.dmem hsiB hrep2 (fp_conv (by ac_rfl) hm4)
  have hB2 : Body E b (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv s') pre nsp chain ⋆
      (Heap ⋆ Z)) s2 := by
    show s2.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _)
    rw [body_call E 16 64 (by omega) hED',
      owned_cut' 8 8 (E.a - BitVec.ofNat 64 16) (E.a - BitVec.ofNat 64 8) rfl
        (by rw [show E.a - BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = E.a - BitVec.ofNat 64 8 by bv_omega])
        (by decide)]
    have h6 := fp_conv (Y := StackInt (E.a - BitVec.ofNat 64 16) S.M ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆ (Reserve 64 (E.a - BitVec.ofNat 64 (16 + 8)) ⋆
      (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ ((frameR E.a).At b ⋆ (Low E 16 64 ⋆
      (NautyStatics S (ctxOf G) (brokenSt level tc.toNat tv s') pre nsp chain ⋆ (Heap ⋆ Z))))))))
      (by ac_rfl) hm5
    have h7 := sep_mono (fun _ h => (let ⟨_, _, hc⟩ := h; owned_of_cell hc)) (fun _ h => h) h6
    exact fp_conv (by ac_rfl) h7
  refine hk s2 ⟨b, chain, nd, tw, hnd, hok, htake, hB2, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    htcsz, hrep, hnd2, by rw [hrsp2, hrsp1]; bv_omega, hdf2, by rw [s15, h151]; exact hr15,
    by rw [s14, h141]; exact hr14, by rw [sbx, hrbx1]; exact hrbx, by rw [sbp, hrbp1]; exact hrbp,
    by rw [s12, h121]; exact hr12, by rw [s13, h131]; exact hr13⟩ hT2

end Track4.Search.Firstpath
