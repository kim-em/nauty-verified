import Track4.Sp.Fn.Search.Firstpath.Choose1
import Track4.Sp.Fn.Search.Firstpath.ChooseView
import Track4.Sp.Fn.Maketargetcell
import Track4.Sp.Fn.Search.SpFacts

/-!
# `firstpathnode0`'s `maketargetcell` call, through its contract

* `area_margs`: the eight pushed cells as `maketargetcell`'s seven stack arguments and the pad;
  `margs_owned`: back to 64 owned bytes after the return.
* `mtc_call`: the process-level call from `maketargetcell`'s entry (`sparse_maketargetcell_spec`,
  with the dispatch bundle's `targetcell_sg`, reserving `112 + targetcellSgD` of the caller's 312
  bytes: `reserve312`):
  the statics cut by `statics_tcv`, the frame slots `tcsz` / `tc` as `*tcellsize` / `*cellpos`,
  and back, the list's node `i` now holding the target cell's words.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open Track4.SparseDispatch (NausparseAt)

theorem owned_of_argInt {a : BitVec 64} {x : Int} {m : Mem 64} (h : ArgInt a x m) :
    Owned 8 a m := by
  obtain ⟨_, _, h⟩ := h; exact owned_of_cell h

theorem argInt_of_cell {a : BitVec 64} {c : BitVec 64} {x : Int} {m : Mem 64}
    (hc : c.setWidth 32 = BitVec.ofInt 32 x) (h : cell 8 a c.toInt m) : ArgInt a x m :=
  ⟨c, hc, h⟩

/-- The area's eight cells. -/
theorem area8_cells (r : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 (r + 8) vs 8 =
      cell 8 (r + 8) (vs 0) ⋆ (cell 8 (r + 16) (vs 1) ⋆ (cell 8 (r + 24) (vs 2) ⋆
      (cell 8 (r + 32) (vs 3) ⋆ (cell 8 (r + 40) (vs 4) ⋆ (cell 8 (r + 48) (vs 5) ⋆
      (cell 8 (r + 56) (vs 6) ⋆ cell 8 (r + 64) (vs 7))))))) := by
  simp only [CellsAt, emp_sep, cellAddr, sep_assoc]
  simp only [addr8 r 0 8 rfl, addr8 r 1 16 rfl, addr8 r 2 24 rfl, addr8 r 3 32 rfl, addr8 r 4 40 rfl,
    addr8 r 5 48 rfl, addr8 r 6 56 rfl, addr8 r 7 64 rfl]
  rfl

/-- `maketargetcell`'s seven stack arguments. -/
def MStack (r ppos : BitVec 64) (tcLevel : Nat) (dg hint : Int) (M n : Nat) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr ppos) ⋆ (ArgInt (r + 16) tcLevel ⋆ (ArgInt (r + 24) dg ⋆
    (ArgInt (r + 32) hint ⋆ (cell 8 (r + 40) targetcellA ⋆ (ArgInt (r + 48) M ⋆
    ArgInt (r + 56) n)))))

/-- **The area as (any `tc_level` and hint) `maketargetcell`'s stack arguments and the pad.** -/
theorem area_margs' {r : BitVec 64} {vs : Nat → Int} {F : Mem 64 → Prop} {m : Mem 64}
    {ppos : BitVec 64} {M n tcLevel : Nat} {hint : Int}
    (h : m =⋆ CellsAt 8 (r + 8) vs 8 ⋆ F)
    (h0 : BitVec.ofInt 64 (vs 0) = ppos)
    (h1 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 tcLevel ∧ vs 1 = c.toInt)
    (h2 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs 2 = c.toInt)
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 hint ∧ vs 3 = c.toInt)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 targetcellA)
    (h5 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 M ∧ vs 5 = c.toInt)
    (h6 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 6 = c.toInt) :
    m =⋆ MStack r ppos tcLevel 0 hint M n ⋆ (Owned 8 (r + 64) ⋆ F) := by
  rw [area8_cells, cell8_congr _ (show BitVec.ofInt 64 (vs 0) = BitVec.ofInt 64 (ptr ppos) by
      rw [h0, ofInt_ptr]), cell8_congr _ h4] at h
  obtain ⟨c1, hc1, e1⟩ := h1
  obtain ⟨c2, hc2, e2⟩ := h2
  obtain ⟨c3, hc3, e3⟩ := h3
  obtain ⟨c5, hc5, e5⟩ := h5
  obtain ⟨c6, hc6, e6⟩ := h6
  rw [e1, e2, e3, e5, e6] at h
  simp only [sep_assoc] at h
  unfold MStack
  simp only [sep_assoc]
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ => argInt_of_cell hc1) (fun _ h => ?_) h
  refine sep_mono (fun _ => argInt_of_cell hc2) (fun _ h => ?_) h
  refine sep_mono (fun _ => argInt_of_cell hc3) (fun _ h => ?_) h
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  refine sep_mono (fun _ => argInt_of_cell hc5) (fun _ h => ?_) h
  refine sep_mono (fun _ => argInt_of_cell hc6) (fun _ h => ?_) h
  exact sep_mono (fun _ => owned_of_cell) (fun _ h => h) h

/-- `area_margs'` at `tc_level = 100`, hint `-1`. -/
theorem area_margs {r : BitVec 64} {vs : Nat → Int} {F : Mem 64 → Prop} {m : Mem 64}
    {ppos : BitVec 64} {M n : Nat}
    (h : m =⋆ CellsAt 8 (r + 8) vs 8 ⋆ F)
    (h0 : BitVec.ofInt 64 (vs 0) = ppos)
    (h1 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ vs 1 = c.toInt)
    (h2 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs 2 = c.toInt)
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 (-1) ∧ vs 3 = c.toInt)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 targetcellA)
    (h5 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 M ∧ vs 5 = c.toInt)
    (h6 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 6 = c.toInt) :
    m =⋆ MStack r ppos 100 0 (-1) M n ⋆ (Owned 8 (r + 64) ⋆ F) :=
  area_margs' (tcLevel := 100) h h0 h1 h2 h3 h4 h5 h6

/-- **After the call**: the arguments and the pad are 64 owned bytes. -/
theorem margs_owned {r ppos : BitVec 64} {tcLevel : Nat} {dg hint : Int} {M n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ MStack r ppos tcLevel dg hint M n ⋆ (Owned 8 (r + 64) ⋆ F)) :
    m =⋆ Owned 64 (r + 8) ⋆ F := by
  unfold MStack at h
  simp only [sep_assoc] at h
  have h' : m =⋆ Owned 8 (r + 8) ⋆ (Owned 8 (r + 16) ⋆ (Owned 8 (r + 24) ⋆ (Owned 8 (r + 32) ⋆
      (Owned 8 (r + 40) ⋆ (Owned 8 (r + 48) ⋆ (Owned 8 (r + 56) ⋆ (Owned 8 (r + 64) ⋆ F))))))) := by
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_argInt) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_argInt) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_argInt) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_cell) (fun _ h => ?_) h
    refine sep_mono (fun _ => owned_of_argInt) (fun _ h => ?_) h
    exact sep_mono (fun _ => owned_of_argInt) (fun _ h => h) h
  have s1 := own_cons (by bv_omega) (by decide) h'
  have s2 := own_cons (by bv_omega) (by decide) s1
  have s3 := own_cons (by bv_omega) (by decide) s2
  have s4 := own_cons (by bv_omega) (by decide) s3
  have s5 := own_cons (by bv_omega) (by decide) s4
  have s6 := own_cons (by bv_omega) (by decide) s5
  exact own_cons (by bv_omega) (by decide) s6

theorem partAt_intro {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {X : Mem 64 → Prop} {m : Mem 64} (hp : PartOk n level lab ptn)
    (h : m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ X)) :
    m =⋆ PartAt pl pp n level lab ptn ⋆ X := by
  rw [← sep_assoc] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  exact ⟨m1, m2, hu, hd, ⟨hp, h1⟩, h2⟩

theorem partAt_elim {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {X : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ PartAt pl pp n level lab ptn ⋆ X) :
    m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ (CellsAt 4 pp (arrInt ptn) n ⋆ X) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, h1⟩, h2⟩ := h
  rw [← sep_assoc]
  exact ⟨m1, m2, hu, hd, h1, h2⟩

section targets
set_option maxRecDepth 100000

/-- The return address of the `call maketargetcell` (index 83). -/
noncomputable abbrev mret : Int64 := (letI := chunk020_layout; chunk020.toExecutable.addrOf 83)

theorem mtc_target : mret + 12066 = sparseMaketargetcell := by
  rw [sparseMaketargetcell, ← chunk033_addrOf' 0 (by decide)]
  decide +kernel

end targets

theorem reserve312 (r : BitVec 64) :
    Reserve 312 r = Owned 48 (r - 312) ⋆ Reserve (112 + targetcellSgD) r := by
  show Owned 312 (r - .ofNat 64 312) = Owned 48 (r - 312) ⋆ Owned 264 (r - .ofNat 64 264)
  rw [show (312 : Nat) = 48 + 264 from rfl, Owned.split 48 264 _ (by omega)]
  congr 2
  · bv_omega

set_option maxHeartbeats 4000000 in
/-- `mtc_call'` with `maketargetcell`'s own reservation `112 + targetcellSgD`. -/
theorem mtc_call0 {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (i : Nat) (nd : TcNode) (hnd : chain[i]? = some nd)
    (level tcLevel : Nat) (hint : Int) (psz ppos : BitVec 64) (sz pos : Int) (vs : Nat → Int) (W : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (G : Proc → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec + 8) vs 8 ⋆ (Reserve (112 + targetcellSgD) t.regs.rsp.toBitVec ⋆
        (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W)))))))
    (h0 : BitVec.ofInt 64 (vs 0) = ppos)
    (h1 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 tcLevel ∧ vs 1 = c.toInt)
    (h2 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs 2 = c.toInt)
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 hint ∧ vs 3 = c.toInt)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 targetcellA)
    (h5 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs 5 = c.toInt)
    (h6 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 6 = c.toInt)
    (hrdi : t.regs.rdi.toBitVec = S.g) (hrsi : t.regs.rsi.toBitVec = S.lab)
    (hrdx : t.regs.rdx.toBitVec = S.ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = nd.2.1) (hr9 : t.regs.r9.toBitVec = psz) (hT : Tabs t)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hx : ∃ x < n, level < st.ptn[x]!)
    (hbnd : nd.2.1.toNat + 8 * S.M ≤ 2 ^ 47)
    (htl : tcLevel < 2 ^ 31) (hh0 : -2 ^ 31 ≤ hint) (hhn : hint < n)
    (hk : ∀ os' s, os' = os → s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → s.df = false →
      SavedRegs t s → Tabs s → ∀ tw' : Nat → BitVec 64,
      SetRep tw' S.M (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).2.1 →
      (s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve (112 + targetcellSgD) t.regs.rsp.toBitVec ⋆
        (Owned 64 (t.regs.rsp.toBitVec + 8) ⋆
          (NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, words tw')) ⋆
          (cell 4 psz (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).2.2 ⋆
          (cell 4 ppos ((Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).1 : Int) ⋆
            (Heap ⋆ W))))))) →
      Eventually (Proc.step sparseImage) G ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨t, sparseMaketargetcell⟩, os, none⟩ := by
  generalize hr : t.regs.rsp.toBitVec = r at hm hal hk
  obtain ⟨hsi, hok, Q, hQ, hback⟩ := statics_tcv (R := RetCell ra r ⋆ (CellsAt 8 (r + 8) vs 8 ⋆
    (Reserve (112 + targetcellSgD) r ⋆ (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W)))))) (fp_conv (by ac_rfl) hm) hnd
  have hm2 : t.dmem =⋆ CellsAt 8 (r + 8) vs 8 ⋆ (RetCell ra r ⋆ (Reserve (112 + targetcellSgD) r ⋆
      (TcV S ctx st nd.2.1 nd.2.2 ⋆ (Q ⋆ (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W))))))) :=
    fp_conv (by ac_rfl) hQ
  have hm3 := area_margs' (M := S.M) (n := n) hm2 h0 h1 h2 h3 h4 h5 h6
  have hp := hsi.partOk hok.nlt hl1
  have hm4 : t.dmem =⋆ CellsAt 4 S.lab (arrInt st.lab) n ⋆ (CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      (RetCell ra r ⋆ (Reserve (112 + targetcellSgD) r ⋆ (MStack r ppos tcLevel 0 hint S.M n ⋆
      (CellsAt 8 nd.2.1 nd.2.2 S.M ⋆ (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆
        (SgAt S.g S.gl ctx ⋆ (NausparseAt S.capD (ptr S.ws) ⋆
            (Heap ⋆ (Owned 8 (r + 64) ⋆ (Q ⋆ W)))))))))))) :=
    fp_conv (by unfold TcV; ac_rfl) hm3
  have hm4' := partAt_intro (level := level) hp hm4
  rw [cells8_words nd.2.1 nd.2.2 S.M] at hm4'
  have hT0 := hT
  obtain ⟨-, ⟨hrom, habs1⟩, -, -⟩ := hT0
  have hb : TBounds n S.M level tcLevel hint :=
    ⟨hok.n0, hok.nlt, hok.nM, hok.M1, hok.Mlt, by have := hok.nlt; omega,
      hhn, by omega, by omega⟩
  refine ProcSpec.call (ProcSpec.tabs (Fn.sparse_maketargetcell_spec hD.toSparseDispatchBundle ctx
    S.g S.gl S.lab S.ptn st.lab st.ptn level tcLevel 0 hint nd.2.1
    (fun j => BitVec.ofInt 64 (nd.2.2 j)) psz ppos sz pos S.M
    S.capD (ptr S.ws) (Owned 8 (r + 64) ⋆ (Q ⋆ W)) ra))
    ⟨⟨⟨by show t.regs.rsp.toBitVec.toNat % 16 = 8; rw [hr]; exact hal, hdf, ?_⟩, hrdi, hrsi, hrdx,
      hrcx, hr8, hr9, hrom, habs1, hb, by omega, sp_lab_perm hp.labSize hp.labSurj,
      sp_bcount_lt hx⟩, hT⟩ ?_
  · rw [hr]
    exact fp_conv (by unfold MArgs MStack; ac_rfl) hm4'
  rintro os' s ⟨⟨rfl, tw', hrep, hrsp, hdf', hsv, hm5⟩, hT'⟩
  rw [hr] at hrsp hm5
  refine hk os' s rfl hrsp hdf' hsv hT' tw' hrep ?_
  generalize Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint = mt at hm5 ⊢
  have hm6 : s.dmem =⋆ MStack r ppos tcLevel 0 hint S.M n ⋆ (Owned 8 (r + 64) ⋆
      (PartAt S.lab S.ptn n level st.lab st.ptn ⋆ (Owned 8 r ⋆ (Reserve (112 + targetcellSgD) r ⋆
        (CellsAt 8 nd.2.1 (words tw') S.M ⋆ (cell 4 psz mt.2.2 ⋆ (cell 4 ppos (mt.1 : Int) ⋆
          (SgAt S.g S.gl ctx ⋆ (NausparseAt S.capD (ptr S.ws) ⋆
            (Heap ⋆ (Q ⋆ W))))))))))) :=
    fp_conv (by unfold MArgs MStack; ac_rfl) hm5
  have hm6' := margs_owned hm6
  have hm7 := partAt_elim (X := Owned 64 (r + 8) ⋆ (Owned 8 r ⋆ (Reserve (112 + targetcellSgD) r ⋆
        (CellsAt 8 nd.2.1 (words tw') S.M ⋆ (cell 4 psz mt.2.2 ⋆ (cell 4 ppos (mt.1 : Int) ⋆
          (SgAt S.g S.gl ctx ⋆ (NausparseAt S.capD (ptr S.ws) ⋆
            (Heap ⋆ (Q ⋆ W)))))))))) (fp_conv (by ac_rfl) hm6')
  have hm8 : s.dmem =⋆ TcV S ctx st nd.2.1 (words tw') ⋆ (Q ⋆ (Owned 8 r ⋆ (Reserve (112 + targetcellSgD) r ⋆
      (Owned 64 (r + 8) ⋆ (cell 4 psz mt.2.2 ⋆ (cell 4 ppos (mt.1 : Int) ⋆ (Heap ⋆ W))))))) :=
    fp_conv (by unfold TcV; ac_rfl) hm7
  exact fp_conv (by ac_rfl) (hback _ _ _ hm8)

set_option maxHeartbeats 4000000 in
/-- **A node's `maketargetcell` call** with any hint and `tc_level`, for the target cell
of the list's node `i`. -/
theorem mtc_call' {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (i : Nat) (nd : TcNode) (hnd : chain[i]? = some nd)
    (level tcLevel : Nat) (hint : Int) (psz ppos : BitVec 64) (sz pos : Int) (vs : Nat → Int) (W : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (G : Proc → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec + 8) vs 8 ⋆ (Reserve 312 t.regs.rsp.toBitVec ⋆
        (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W)))))))
    (h0 : BitVec.ofInt 64 (vs 0) = ppos)
    (h1 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 tcLevel ∧ vs 1 = c.toInt)
    (h2 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs 2 = c.toInt)
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 hint ∧ vs 3 = c.toInt)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 targetcellA)
    (h5 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs 5 = c.toInt)
    (h6 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 6 = c.toInt)
    (hrdi : t.regs.rdi.toBitVec = S.g) (hrsi : t.regs.rsi.toBitVec = S.lab)
    (hrdx : t.regs.rdx.toBitVec = S.ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = nd.2.1) (hr9 : t.regs.r9.toBitVec = psz) (hT : Tabs t)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hx : ∃ x < n, level < st.ptn[x]!)
    (hbnd : nd.2.1.toNat + 8 * S.M ≤ 2 ^ 47)
    (htl : tcLevel < 2 ^ 31) (hh0 : -2 ^ 31 ≤ hint) (hhn : hint < n)
    (hk : ∀ os' s, os' = os → s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → s.df = false →
      SavedRegs t s → Tabs s → ∀ tw' : Nat → BitVec 64,
      SetRep tw' S.M (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).2.1 →
      (s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 312 t.regs.rsp.toBitVec ⋆
        (Owned 64 (t.regs.rsp.toBitVec + 8) ⋆
          (NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, words tw')) ⋆
          (cell 4 psz (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).2.2 ⋆
          (cell 4 ppos ((Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level tcLevel hint).1 : Int) ⋆
            (Heap ⋆ W))))))) →
      Eventually (Proc.step sparseImage) G ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨t, sparseMaketargetcell⟩, os, none⟩ := by
  rw [reserve312] at hm
  refine mtc_call0 hD S ctx st pre nsp chain i nd hnd level tcLevel hint psz ppos sz pos vs
    (Owned 48 (t.regs.rsp.toBitVec - 312) ⋆ W) ra os t G hal hdf (fp_conv (by ac_rfl) hm) h0 h1 h2 h3
    h4 h5 h6 hrdi hrsi hrdx hrcx hr8 hr9 hT hl1 hln hx hbnd htl hh0 hhn ?_
  intro os' s e1 e2 e3 e4 e5 tw' hrep hm'
  refine hk os' s e1 e2 e3 e4 e5 tw' hrep ?_
  rw [reserve312]
  exact fp_conv (by ac_rfl) hm'

/-- `mtc_call'` at `tc_level = 100`, hint `-1`. -/
theorem mtc_call {UA : Prop} {dR : Nat} (hD : Dispatch.DispatchBundle UA dR dR) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (i : Nat) (nd : TcNode) (hnd : chain[i]? = some nd)
    (level : Nat) (psz ppos : BitVec 64) (sz pos : Int) (vs : Nat → Int) (W : Mem 64 → Prop)
    (ra : Int64) (os : OS) (t : MachineData) (G : Proc → Prop)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : t.df = false)
    (hm : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec + 8) vs 8 ⋆ (Reserve 312 t.regs.rsp.toBitVec ⋆
        (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W)))))))
    (h0 : BitVec.ofInt 64 (vs 0) = ppos)
    (h1 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 100 ∧ vs 1 = c.toInt)
    (h2 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 0 ∧ vs 2 = c.toInt)
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 (-1) ∧ vs 3 = c.toInt)
    (h4 : BitVec.ofInt 64 (vs 4) = BitVec.ofInt 64 targetcellA)
    (h5 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 S.M ∧ vs 5 = c.toInt)
    (h6 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 n ∧ vs 6 = c.toInt)
    (hrdi : t.regs.rdi.toBitVec = S.g) (hrsi : t.regs.rsi.toBitVec = S.lab)
    (hrdx : t.regs.rdx.toBitVec = S.ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = nd.2.1) (hr9 : t.regs.r9.toBitVec = psz) (hT : Tabs t)
    (hl1 : 1 ≤ level) (hln : level ≤ n) (hx : ∃ x < n, level < st.ptn[x]!)
    (hbnd : nd.2.1.toNat + 8 * S.M ≤ 2 ^ 47)
    (hk : ∀ os' s, os' = os → s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 → s.df = false →
      SavedRegs t s → Tabs s → ∀ tw' : Nat → BitVec 64,
      SetRep tw' S.M (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level 100 (-1)).2.1 →
      (s.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 312 t.regs.rsp.toBitVec ⋆
        (Owned 64 (t.regs.rsp.toBitVec + 8) ⋆
          (NautyStatics S ctx st pre nsp (chain.set i (nd.1, nd.2.1, words tw')) ⋆
          (cell 4 psz (Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level 100 (-1)).2.2 ⋆
          (cell 4 ppos ((Track4.Sp.Hx.maketargetcell ctx st.lab st.ptn level 100 (-1)).1 : Int) ⋆
            (Heap ⋆ W))))))) →
      Eventually (Proc.step sparseImage) G ⟨⟨s, ra⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨t, sparseMaketargetcell⟩, os, none⟩ :=
  have hok := (NautyStatics.open (fp_conv (by ac_rfl) hm :
    t.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (CellsAt 8 (t.regs.rsp.toBitVec + 8) vs 8 ⋆ (Reserve 312 t.regs.rsp.toBitVec ⋆
        (cell 4 psz sz ⋆ (cell 4 ppos pos ⋆ (Heap ⋆ W)))))))).2.1
  mtc_call' hD S ctx st pre nsp chain i nd hnd level 100 (-1) psz ppos sz pos vs W ra os t G hal hdf hm
    h0 h1 h2 h3 h4 h5 h6 hrdi hrsi hrdx hrcx hr8 hr9 hT hl1 hln hx hbnd (by decide) (by decide)
    (by have := hok.n0; omega) hk

end Track4.Sp.Search.Firstpath
