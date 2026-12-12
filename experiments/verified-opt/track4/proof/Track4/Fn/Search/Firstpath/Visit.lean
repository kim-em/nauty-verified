import Track4.Fn.Search.Firstpath.Run

/-!
# `firstpathnode0`: from the entry to `L402fdf`

`AtVisit E S ctx st pre nsp chain0 level Z s`: at `L402fdf` (index 16, before `doref`) the
target-cell list `chain` keeps the first `level - 1` nodes of the entry's `chain0` and has node
`level - 1` (`nd`, `tcnode_this`, in slot `0x20`), whose target cell `nd.2.1` is in `r15`; memory
is the frame (slots `b`), the stack outside it, the statics and the heap, and `Z`.

* `seg_found` (index 15): `tcell = tcnode_this->tcellptr` when the node exists;
* `alloc_proc` (index 356 to 16): the two `nauty_zalloc` calls of `Alloc.lean`;
* `head_proc`: the entry (`seg_entry`) and either path, from the node contract's precondition.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search)
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- At `L402fdf` (index 16). -/
def AtVisit (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s ∧ Saved E b ∧
    b .nc = (BitVec.ofNat 32 E.t.regs.rcx.toNat).toInt ∧ b .tcThis = nd.1.toInt ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = E.t.df ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r13 = E.t.regs.rdi ∧ s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.r12 = E.t.regs.r12

section Found
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `mov 0x8(%rax),%r15` (index 15): node `i`'s target cell. -/
theorem seg_found (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (i : Nat) (hi : i < chain.length) (Y : Mem 64 → Prop)
    (hrax : s.regs.rax.toBitVec = chain[i].1)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun st' =>
      st'.pc = chunk020.toExecutable.addrOf 16 ∧ st'.data.dmem = s.dmem ∧
      st'.data.regs.rsp = s.regs.rsp ∧ st'.data.df = s.df ∧
      st'.data.regs.r15.toBitVec = chain[i].2.1 ∧
      st'.data.regs.rbx = s.regs.rbx ∧ st'.data.regs.r12 = s.regs.r12 ∧
      st'.data.regs.r13 = s.regs.r13 ∧ st'.data.regs.r14 = s.regs.r14)
      ⟨s, chunk020.toExecutable.addrOf 15⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) :=
    hm
  have e : ((frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y))) =
      (NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E))) := by ac_rfl
  rw [e] at hm0
  obtain ⟨F, hF⟩ := tcell_load hi hm0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF (by rw [← hrax]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr chain[i].2.1))) = chain[i].2.1 := by
    rw [ofInt_bytes8, ofInt_ptr]
  simp only [hv]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem toInt_ofNat64 {p : Nat} (hp : p < 2 ^ 63) : (BitVec.ofNat 64 p).toInt = (p : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  split <;> omega

theorem ret_body (E : Env) (b : FP → Int) (X : Mem 64 → Prop) {m : Mem 64} {A : Mem 64 → Prop}
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h : m =⋆ Owned 8 (E.a - 8) ⋆ (Reserve 24 (E.a - 8) ⋆ A))
    (e : A = ((frameR E.a).At b ⋆ (Low E 0 24 ⋆ X))) :
    m =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := by
  rw [body_call E 0 24 (by omega) hD' b X, Owned.zero, emp_sep]
  rw [e] at h; exact h

set_option maxHeartbeats 4000000 in
/-- **A new `tcnode`** (index 356 to `L402fdf`): the two `nauty_zalloc` calls, through
`dense_nauty_zalloc_cells` (with `Tabs`); `alloc_error` is not reached (`seg_a2`, `seg_a3`). -/
theorem alloc_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (level : Nat) (Z : Mem 64 → Prop)
    (b : FP → Int) (s : MachineData) (os : OS) (G : Proc → Prop)
    (hD : 168 ≤ E.D) (hD' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8) (hdf : E.t.df = false)
    (h1 : 1 ≤ level) (hlen : chain.length = level - 1) (hok : ChainOk S.M chain)
    (hr8 : E.t.regs.r8.toBitVec = tcParent chain level)
    (hA : AtTest E b 0 (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z)) s) (hT : Tabs s)
    (hk : ∀ s', AtVisit E S ctx st pre nsp chain level Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf 16)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 356)⟩, os, none⟩ := by
  have hS : S.Ok n := by
    have hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
        (Heap ⋆ Z))) := hA.mem
    have e : ((frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆
        (Heap ⋆ Z)))) = (NautyStatics S ctx st pre nsp chain ⋆ (Heap ⋆ Z ⋆
          ((frameR E.a).At b ⋆ Outer E))) := by ac_rfl
    rw [e] at hm
    exact (NautyStatics.open hm).2.1
  have hM := hS.Mlt
  have hM1 := hS.M1
  have hal' : E.t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  -- the first call
  have g1 := seg_a1 E b _ s hD hD' hA.rsp hA.mem
  refine run020 g1 hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hdf1, hrdi1, hrbp1, hrbx1, hr121, hr131, hr141, hr151, hm1⟩ hT1
  simp only at hpc1 hrsp1 hdf1 hrdi1 hrbp1 hrbx1 hr121 hr131 hr141 hr151 hm1 hT1
  subst hpc1
  show Eventually (Proc.step denseImage) G (⟨⟨t1, zret1 + -5389⟩, os, none⟩ : Proc)
  rw [zalloc1_target]
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_nauty_zalloc_cells 8 2
    ((frameR E.a).At b ⋆ (Low E 0 24 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Z))) zret1))
    ⟨⟨⟨?_, by rw [hdf1, hA.df, hdf], ?_⟩, hrdi1, by decide⟩, hT1⟩ ?_
  · show t1.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp1]; simp only [Env.a]; bv_omega
  · rw [hrsp1]
    refine fp_conv ?_ hm1
    ac_rfl
  rintro os2 s2 ⟨⟨rfl, p, hrax2, -, hp0, hpb, hrsp2, hdf2, ⟨hbx2, hbp2, h122, h132, h142, h152⟩,
    hm2⟩, hT2⟩
  rw [hrsp1] at hrsp2 hm2
  have hB2 : Body E b (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ (Heap ⋆ Z))) s2 :=
    ret_body E b _ hD hD' hm2 (by ac_rfl)
  have hx : ∀ (m : Mem 64) (F : Mem 64 → Prop), (m =⋆ (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ (Heap ⋆ Z))) ⋆ F) →
      ∃ F', m =⋆ cell 4 (nautyR.addr .allocM) S.M ⋆ F' := by
    intro m F hmF
    rw [sep_assoc] at hmF
    obtain ⟨fr, F', h'⟩ := NautyStatics.load hmF .allocM
    exact ⟨F', h'⟩
  -- the second call
  have g2 := seg_a2 E b _ s2 p S.M hD hD' (by rw [hrsp2]; simp only [Env.a]; bv_omega) hrax2
    hp0 (by omega) (by omega) hB2 hx
  refine run020 g2 hT2 ?_
  rintro ⟨t3, pc3⟩ ⟨hpc3, hrsp3, hdf3, hrdi3, hrbp3, hrbx3, hr123, hr133, hr143, hr153, hm3⟩ hT3
  simp only at hpc3 hrsp3 hdf3 hrdi3 hrbp3 hrbx3 hr123 hr133 hr143 hr153 hm3 hT3
  subst hpc3
  show Eventually (Proc.step denseImage) G (⟨⟨t3, zret2 + -5419⟩, os2, none⟩ : Proc)
  rw [zalloc2_target]
  refine ProcSpec.call (ProcSpec.tabs (Fn.dense_nauty_zalloc_cells 8 S.M
    ((frameR E.a).At (setF b .tcThis (p : Int)) ⋆ (Low E 0 24 ⋆ (NautyStatics S ctx st pre nsp
      chain ⋆ (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆ Z)))) zret2))
    ⟨⟨⟨?_, by rw [hdf3, hdf2], ?_⟩, hrdi3, by omega⟩, hT3⟩ ?_
  · show t3.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp3]; simp only [Env.a]; bv_omega
  · rw [hrsp3]
    refine fp_conv ?_ hm3
    ac_rfl
  rintro os4 s4 ⟨⟨rfl, c, hrax4, -, hc0, hcb, hrsp4, hdf4, ⟨hbx4, hbp4, h124, h134, h144, h154⟩,
    hm4⟩, hT4⟩
  rw [hrsp3] at hrsp4 hm4
  have hB4 : Body E (setF b .tcThis (p : Int)) (NautyStatics S ctx st pre nsp chain ⋆
      (CellsAt 8 (BitVec.ofNat 64 p) (fun _ => 0) 2 ⋆
        (CellsAt 8 (BitVec.ofNat 64 c) (fun _ => 0) S.M ⋆ (Heap ⋆ Z)))) s4 :=
    ret_body E _ _ hD hD' hm4 (by ac_rfl)
  -- the list gains the node
  have g3 := seg_a3 E _ s4 p c S ctx st pre nsp chain level (Heap ⋆ Z) h1 hlen
    (by rw [hrsp4]; simp only [Env.a]; bv_omega) hrax4 hc0 (by omega) (by omega)
    (by rw [hbp4, hrbp3, hbp2, hrbp1, hA.r8, hr8]) (setF_self _ _ _) hB4
  refine run020 g3 hT4 ?_
  rintro ⟨s5, pc5⟩ ⟨hpc5, hrsp5, hdf5, hr155, hrbx5, hr125, hr135, hr145, hB5⟩ hT5
  simp only at hpc5 hrsp5 hdf5 hr155 hrbx5 hr125 hr135 hr145 hB5 hT5
  subst hpc5
  refine hk s5 ⟨_, _, (BitVec.ofNat 64 p, BitVec.ofNat 64 c, fun _ => 0), ?_, ?_, ?_, hB5,
    hA.saved.set _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hT5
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
  · rw [setF_ne _ _ (by decide)]; exact hA.nc
  · rw [setF_self, toInt_ofNat64 (by omega)]
  · rw [congrArg UInt64.toBitVec hrsp5, hrsp4]; simp only [Env.a]; bv_omega
  · rw [hdf5, hdf4, hdf]
  · exact hr155
  · rw [hr135, h134, hr133, h132, hr131, hA.r13]
  · rw [hr145, h144, hr143, h142, hr141, hA.r14]
  · rw [hrbx5, hbx4, hrbx3, hbx2, hrbx1]; exact hA.ebx
  · rw [hr125, h124, hr123, h122, hr121, hA.r12]

set_option maxHeartbeats 4000000 in
/-- **From the node's entry to `L402fdf`**: the entry block, then the existing node
(`seg_found`) or a new one (`alloc_proc`). -/
theorem head_proc (dR : Nat) (hdR : dR < 2 ^ 32) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (level : Nat) (chain : List TcNode)
    (Z : Mem 64 → Prop) (ra : Int64) (os : OS) (t : MachineData) (G : Proc → Prop)
    (hcall : SysV.Call (nodeStack n level dR)
      (NautyStatics S ctx st true false chain ⋆ (Heap ⋆ Z)) ra t)
    (hr8 : t.regs.r8.toBitVec = tcParent chain level) (hT : Tabs t)
    (hl : level - 1 ≤ chain.length) (hok : ChainOk S.M chain) (h1 : 1 ≤ level)
    (hk : ∀ s, AtVisit ⟨t, ra, nodeStack n level dR⟩ S ctx st true false chain level Z s →
      Tabs s → Eventually (Proc.step denseImage) G
        ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 16)⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨t, nodeEntry true⟩, os, none⟩ := by
  obtain ⟨hal, hdf, hm⟩ := hcall
  let E : Env := ⟨t, ra, nodeStack n level dR⟩
  have hD : 168 ≤ E.D := by show 168 ≤ nodeStack n level dR; simp only [nodeStack, nodeK]; omega
  have hS : S.Ok n := by
    have e : (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve (nodeStack n level dR) t.regs.rsp.toBitVec ⋆
        (NautyStatics S ctx st true false chain ⋆ (Heap ⋆ Z)))) =
        (NautyStatics S ctx st true false chain ⋆ (Heap ⋆ Z ⋆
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
  obtain ⟨b, hB⟩ := body_of_call (E := E) (X := NautyStatics S ctx st true false chain ⋆ (Heap ⋆ Z))
    (by omega) hD' hm
  have e0 : nodeEntry true = (letI := chunk020_layout; chunk020.toExecutable.addrOf 0) := by
    rw [nodeEntry, if_pos rfl, denseFirstpathnode0, chunk020_addrOf' 0 (by decide)]
  rw [e0]
  have hx : ∀ (m : Mem 64) (F : Mem 64 → Prop),
      (m =⋆ (NautyStatics S ctx st true false chain ⋆ (Heap ⋆ Z)) ⋆ F) →
      ∃ F', m =⋆ cell 8 (tcParent chain level) (ptr (chainHead (chain.drop (level - 1)))) ⋆ F' := by
    intro m F hmF
    rw [sep_assoc] at hmF
    exact parent_load h1 hl hmF
  have g0 := seg_entry E b _ _ _ hr8 hB hx
  refine run020 g0 hT ?_
  rintro ⟨s1, pc1⟩ ⟨b1, hA, hpc1⟩ hT1
  simp only at hA hpc1 hT1
  subst hpc1
  rw [ofInt_ptr]
  by_cases hz : chainHead (chain.drop (level - 1)) = 0
  · simp only [hz, ↓reduceIte]
    have hlen : chain.length = level - 1 := by
      have := (chainHead_drop_eq_zero hok (level - 1)).1 hz; omega
    rw [hz] at hA
    exact alloc_proc E S ctx st true false chain level Z b1 s1 os G hD hD' hal hdf h1 hlen hok
      hr8 (by simpa [ptr] using hA) hT1 hk
  · simp only [hz, ↓reduceIte]
    have hi : level - 1 < chain.length := by
      have := mt (chainHead_drop_eq_zero hok (level - 1)).2 hz; omega
    have hrax : s1.regs.rax.toBitVec = chain[level - 1].1 := by
      rw [hA.rax, ofInt_ptr, chainHead_drop hi]
    have g4 := seg_found E b1 s1 S ctx st true false chain (level - 1) hi _ hrax hA.mem
    refine run020 g4 hT1 ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hdm2, hrsp2, hdf2, hr152, hrbx2, hr122, hr132, hr142⟩ hT2
    simp only at hpc2 hdm2 hrsp2 hdf2 hr152 hrbx2 hr122 hr132 hr142 hT2
    subst hpc2
    refine hk s2 ⟨b1, chain, chain[level - 1], List.getElem?_eq_getElem hi, hok, rfl,
      by unfold Body; rw [hdm2]; exact hA.mem, hA.saved, hA.nc, ?_,
      by rw [congrArg UInt64.toBitVec hrsp2]; exact hA.rsp, by rw [hdf2]; exact hA.df, hr152,
      by rw [hr132]; exact hA.r13, by rw [hr142]; exact hA.r14,
      by rw [hrbx2]; exact hA.ebx, by rw [hr122]; exact hA.r12⟩ hT2
    rw [hA.tc, ofInt_ptr, chainHead_drop hi]

end Found

end Track4.Search.Firstpath
