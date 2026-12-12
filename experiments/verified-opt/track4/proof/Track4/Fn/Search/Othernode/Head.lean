import Track4.Fn.Search.Othernode.Alloc
import Track4.Fn.Search.Othernode.Found

/-!
# `othernode0`: from the entry to `doref`'s argument set-up (index 19)

`OAtRef E S ctx st pre nsp chain0 level Z s`: at index 19 (after the kill test) the target-cell
list `chain` keeps the first `level - 1` nodes of the entry's `chain0` and has node
`level - 1` (`nd`, `tcnode_this`, in `r14`), whose target cell `nd.2.1` is in `r13`; `r15 = 0`
(the kill request); memory is the frame (slots `b`), the stack outside it, the statics and the
heap, and `Z`.

* `oalloc_proc` (index 576 to 15): the two `nauty_zalloc` calls of `Alloc.lean`, through
  `dense_nauty_zalloc_cells` (with `Tabs`); `alloc_error` (`0x402fa7`) is not reached
  (`oseg_a2`, `oseg_a3`).
* `ohead_proc`: the entry (`oseg_entry`), either path, and the kill test (`oseg_kill`), from the
  node contract's precondition.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer Low fp_conv ofInt_ptr parent_load
  chainHead_drop chainHead_drop_eq_zero)
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- At index 15 (`L40222a`): the node and its target cell are in `r14`/`r13`. -/
def OAtV (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s ∧ OSaved E b ∧
    b .nc = (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = E.t.df ∧ s.regs.r14.toBitVec = nd.1 ∧
    s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32

/-- At index 19 (after the kill test): `OAtV` and `r15 = 0`. -/
def OAtRef (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  OAtV E S ctx st pre nsp chain0 level Z s ∧ s.regs.r15 = 0

section targets
set_option maxRecDepth 100000

/-- The return address of the first `call nauty_zalloc` (index 580). -/
noncomputable abbrev ozret1 : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 580)

/-- The return address of the second `call nauty_zalloc` (index 586). -/
noncomputable abbrev ozret2 : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 586)

theorem ozalloc1_target : ozret1 + -2809 = Fn.denseNautyZalloc := by
  rw [Fn.denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]
  decide +kernel

theorem ozalloc2_target : ozret2 + -2837 = Fn.denseNautyZalloc := by
  rw [Fn.denseNautyZalloc, ← chunk017_addrOf' 0 (by decide)]
  decide +kernel

end targets

theorem oret_body (E : Env) (b : OP → Int) (X : Mem 64 → Prop) {m : Mem 64} {A : Mem 64 → Prop}
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h : m =⋆ Owned 8 (E.a - 8) ⋆ (Reserve 24 (E.a - 8) ⋆ A))
    (e : A = ((oframeR E.a).At b ⋆ (Low E 0 24 ⋆ X))) :
    m =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X) := by
  rw [obody_call E 0 24 (by omega) hD' b X, Owned.zero, emp_sep]
  rw [e] at h; exact h

/-- The kill test, in the process. -/
theorem okill_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (pre nsp : Bool) (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hA : OAtV E S ctx st pre nsp chain0 level Z s) (hT : Tabs s)
    (hk : ∀ s', OAtRef E S ctx st pre nsp chain0 level Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk019_layout; chunk019.toExecutable.addrOf 19)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk019_layout; chunk019.toExecutable.addrOf 15)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, h1, h2, h3, hm, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hA
  have hm' : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆
      ((oframeR E.a).At b ⋆ Outer E)) := by
    unfold OBody at hm; exact fp_conv (by ac_rfl) hm
  refine run019 (oseg_kill s S ctx st pre nsp chain _ hm') hT ?_
  rintro ⟨s', pc'⟩ ⟨hpc, hdm, hregs, hdf⟩ hT'
  simp only at hpc hdm hregs hdf hT'
  subst hpc
  refine hk s' ⟨⟨b, chain, nd, h1, h2, h3, by unfold OBody; rw [hdm]; exact hm, h5, h6,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hregs]⟩ hT'
  all_goals (first | rw [hdf]; exact h8 | rw [hregs]; assumption)

set_option maxHeartbeats 4000000 in
/-- **A new `tcnode`** (index 576 to `L40222a`): the two `nauty_zalloc` calls, through
`dense_nauty_zalloc_cells` (with `Tabs`); `alloc_error` (`0x402fa7`) is not reached
(`oseg_a2`, `oseg_a3`). -/
theorem oalloc_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (b : OP → Int) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8) (hdf : E.t.df = false)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1) (hok : ChainOk S.M chain)
    (hr8 : E.t.regs.r8.toBitVec = tcParent chain level)
    (hA : OAtTest E b 0 (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s) (hT : Tabs s)
    (hk : ∀ s', OAtV E S ctx st pre nsp chain level Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk019_layout; chunk019.toExecutable.addrOf 15)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk019_layout; chunk019.toExecutable.addrOf 576)⟩, os, none⟩ := by
  have hS : S.Ok n := by
    have hm : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
        (Heap ⋆ Z))) := hA.mem
    have e : ((oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
        (Heap ⋆ Z)))) = (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆
          ((oframeR E.a).At b ⋆ Outer E))) := by ac_rfl
    rw [e] at hm
    exact (NautyStatics.open hm).2.1
  have hM := hS.Mlt
  have hM1 := hS.M1
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  -- the first call
  have g1 := oseg_a1 E b _ s hD hD' hA.rsp hA.mem
  refine run019 g1 hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrdi1, hr151, hrbx1, hrbp1, hr121, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrdi1 hr151 hrbx1 hrbp1 hr121 hm1 hT1
  subst hpc1
  show Eventually (Proc.step denseImage) G (⟨⟨t1, ozret1 + -2809⟩, os, none⟩ : Proc)
  rw [ozalloc1_target]
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_nauty_zalloc_cells 8 2
    ((oframeR E.a).At b ⋆ (Low E 0 24 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Z))) ozret1))
    ⟨⟨⟨?_, by rw [hdf1, hA.df, hdf], ?_⟩, hrdi1, by decide⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrsp1]
    refine fp_conv ?_ hm1
    ac_rfl
  rintro os2 s2 ⟨⟨rfl, p, hrax2, -, hp0, hpb, hrsp2, hdf2, ⟨hbx2, hbp2, h122, h132, h142, h152⟩,
    hm2⟩, hT2⟩
  rw [hrsp1] at hrsp2 hm2
  have hB2 : OBody E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ (Heap ⋆ Z))) s2 :=
    oret_body E b _ hD hD' hm2 (by ac_rfl)
  have hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ (Heap ⋆ Z))) ⋆ F) →
      ∃ F', m =⋆ cell 4 (nautyR.addr .allocM) S.M ⋆ F' := by
    intro m F hmF
    rw [sep_assoc] at hmF
    obtain ⟨fr, F', h'⟩ := NautyStatics.load hmF .allocM
    exact ⟨F', h'⟩
  -- the second call
  have g2 := oseg_a2 E b _ s2 p S.M hD hD' (by rw [hrsp2]; simp only [Env.a]; bv_omega) hrax2
    hp0 (by omega) (by omega) hB2 hx
  refine run019 g2 hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hrdi3, hr143, hrbx3, hrbp3, hr123, hr153, hm3⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hrdi3 hr143 hrbx3 hrbp3 hr123 hr153 hm3 hT3
  subst hpc3
  show Eventually (Proc.step denseImage) G (⟨⟨t3, ozret2 + -2837⟩, os2, none⟩ : Proc)
  rw [ozalloc2_target]
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_nauty_zalloc_cells 8 S.M
    ((oframeR E.a).At b ⋆ (Low E 0 24 ⋆ (NautyStatics S ctx st pre nsp
      chain ⋆ (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ Z)))) ozret2))
    ⟨⟨⟨?_, by rw [hdf3, hdf2], ?_⟩, hrdi3, by omega⟩, hT3⟩ ?_
  · show t3.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp3]; simp only [Env.a]; bv_omega
  · rw [hrsp3]
    refine fp_conv ?_ hm3
    ac_rfl
  rintro os4 s4 ⟨⟨rfl, c, hrax4, -, hc0, hcb, hrsp4, hdf4, ⟨hbx4, hbp4, h124, h134, h144, h154⟩,
    hm4⟩, hT4⟩
  rw [hrsp3] at hrsp4 hm4
  have hB4 : OBody E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ (Heap ⋆ Z)))) s4 :=
    oret_body E _ _ hD hD' hm4 (by ac_rfl)
  -- the list gains the node
  have g3 := oseg_a3 E b s4 p c S ctx st pre nsp chain level (Heap ⋆ Z) h1 hlen
    hrax4 (by rw [h144]; exact hr143) hc0 (by omega) (by omega)
    (by rw [h154, hr153, h152, hr151, hA.r8, hr8]) hB4
  refine run019 g3 hT4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hrsp5, hdf5, hr135, hr145, hrbp5, hrbx5, hr125, hB5⟩ hT5
  simp only at hpc5 hrsp5 hdf5 hr135 hr145 hrbp5 hrbx5 hr125 hB5 hT5
  subst hpc5
  refine hk s5 ⟨_, _, (BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0), ?_, ?_, ?_, hB5,
    hA.saved, hA.nc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hT5
  · rw [List.getElem?_append_right (by omega)]; simp [hlen]
  · intro x hx'
    rcases List.mem_append.1 hx' with hx' | hx'
    · exact hok x hx'
    · rw [List.mem_singleton.1 hx']
      refine ⟨fun h0 => ?_, ?_⟩
      · have := congrArg BitVec.toNat h0
        simp at this; omega
      · show (BitVec.ofNat 64 c).toNat + 8 * S.M ≤ 2 ^ 47
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · rw [congrArg UInt64.toBitVec hrsp5, hrsp4]; simp only [Env.a]; bv_omega
  · rw [hdf5, hdf4, hdf]
  · rw [hr145, h144]; exact hr143
  · exact hr135
  · rw [hr125, h124, hr123, h122, hr121, hA.r12]
  · rw [hrbp5, hbp4, hrbp3, hbp2, hrbp1, hA.rbp]
  · rw [hrbx5, hbx4, hrbx3, hbx2, hrbx1]; exact hA.ebx

set_option maxHeartbeats 4000000 in
/-- **From the node's entry to index 19**: the entry block, then the existing node
(`oseg_found`) or a new one (`oalloc_proc`), then the kill test (`okill_proc`). -/
theorem ohead_proc (dR : Nat) (hdR : dR < 2 ^ 32) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (level : Nat)
    (chain : List TcNode) (Z : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData)
    (G : Proc → Prop)
    (hcall : SysV.Call (nodeStack n level dR)
      (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) ra t)
    (hr8 : t.regs.r8.toBitVec = tcParent chain level) (hT : Tabs t)
    (hl : level - 1 ≤ chain.length) (hok : ChainOk S.M chain) (h1 : 1 ≤ level)
    (hk : ∀ s, OAtRef ⟨t, ra, nodeStack n level dR⟩ S ctx st pre nsp chain level Z s →
      Tabs s → Eventually (Proc.step denseImage) G
        ⟨⟨s, (letI := chunk019_layout; chunk019.toExecutable.addrOf 19)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨t, nodeEntry false⟩, os, none⟩ := by
  obtain ⟨hal, hdf, hm⟩ := hcall
  let E : Env := ⟨t, ra, nodeStack n level dR⟩
  have hD : 168 ≤ E.D := by show 168 ≤ nodeStack n level dR; simp only [nodeStack, nodeK]; omega
  have hS : S.Ok n := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve (nodeStack n level dR) t.regs.rsp.toBitVec ⋆
        (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)))) =
        (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ Reserve (nodeStack n level dR) t.regs.rsp.toBitVec))) := by
      ac_rfl
    rw [e] at hm
    have h := (NautyStatics.open hm).2.1
    rw [← e] at hm
    exact h
  have hD' : E.D < 2 ^ 64 := by
    show nodeStack n level dR < 2 ^ 64
    have := hS.nlt
    have : n + 1 - level ≤ n + 1 := by omega
    simp only [nodeStack, nodeK]; omega
  obtain ⟨b, hB⟩ := obody_of_call (E := E) (X := NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z))
    (by omega) hD' hm
  have e0 : nodeEntry false = (letI := chunk019_layout; chunk019.toExecutable.addrOf 0) := by
    rw [nodeEntry, if_neg (by decide), denseOthernode0, chunk019_addrOf' 0 (by decide)]
  rw [e0]
  have hx : ∀ (m : Mem 64) (F : Mem 64 → Prop),
      (m =⋆ (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) ⋆ F) →
      ∃ F', m =⋆ cell 8 (tcParent chain level) (ptr (chainHead (chain.drop (level - 1)))) ⋆ F' := by
    intro m F hmF
    rw [sep_assoc] at hmF
    exact parent_load h1 hl hmF
  have g0 := oseg_entry E b _ _ _ hr8 hB hx
  refine run019 g0 hT ?_
  rintro ⟨s1, pc1⟩ ⟨b1, hA, hpc1⟩ hT1
  simp only at hA hpc1 hT1
  subst hpc1
  rw [ofInt_ptr]
  by_cases hz : chainHead (chain.drop (level - 1)) = 0
  · simp only [hz, ↓reduceIte]
    have hlen : chain.length = level - 1 := by
      have := (chainHead_drop_eq_zero hok (level - 1)).1 hz; omega
    rw [hz] at hA
    exact oalloc_proc E S ctx st pre nsp chain level Z b1 s1 os G hD hD' hal hdf h1 hlen hok
      hr8 (by simpa [ptr] using hA) hT1
      (fun s' hs' hT' => okill_proc E S ctx st pre nsp chain level Z s' os G hs' hT' hk)
  · simp only [hz, ↓reduceIte]
    have hi : level - 1 < chain.length := by
      have := mt (chainHead_drop_eq_zero hok (level - 1)).2 hz; omega
    have hr14 : s1.regs.r14.toBitVec = chain[level - 1].1 := by
      rw [hA.r14, ofInt_ptr, chainHead_drop hi]
    have hm1 : s1.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆
        ((oframeR E.a).At b1 ⋆ Outer E)) := by
      have := hA.mem; unfold OBody at this; exact fp_conv (by ac_rfl) this
    have g4 := oseg_found s1 S ctx st pre nsp chain (level - 1) hi _ hr14 hm1
    refine run019 g4 hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hdm2, hrsp2, hdf2, hr132, hrbx2, hr122, hrbp2, hr142⟩ hT2
    simp only at hpc2 hdm2 hrsp2 hdf2 hr132 hrbx2 hr122 hrbp2 hr142 hT2
    subst hpc2
    refine okill_proc E S ctx st pre nsp chain level Z s2 os G
      ⟨b1, chain, chain[level - 1], List.getElem?_eq_getElem hi, hok, rfl,
      by unfold OBody; rw [hdm2]; exact hA.mem, hA.saved, hA.nc,
      by rw [congrArg UInt64.toBitVec hrsp2]; exact hA.rsp, by rw [hdf2]; exact hA.df,
      by rw [hr142]; exact hr14, hr132,
      by rw [hr122]; exact hA.r12, by rw [hrbp2]; exact hA.rbp,
      by rw [hrbx2]; exact hA.ebx⟩ hT2 hk

end Track4.Search.Othernode
