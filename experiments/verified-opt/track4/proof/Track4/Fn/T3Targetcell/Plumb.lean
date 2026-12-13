import Track4.Fn.T3Refine.Plumb
import Track4.Lib.Target

/-!
# Plumbing: `t3_targetcell`'s contract from its entry guard, the old `targetcell` and the fast path

`t3_targetcell` starts with the guard of `t3_refine` (`Track3.Refine.GuardMem`): if naugraph.c's
`DYNALLSTAT` sizes are too small, it tail-jumps to gcc's `targetcell` at `0x4091b0`
(`oldTargetcellA`), having changed only `rax`, `r10`, `r11` and the flags (`Track3.Refine.Agree`);
otherwise it continues at its fast path (`fast`). This file proves `targetcellContractAt` at the
new entry from

* `hguard`: the guard, as an `Eventually` of the dense image's Kraken semantics from the new
  entry, ending at the old entry or at `fast` (with `GuardMem n M`, `FastRegs n M`), `Agree`ing
  with the entry;
* `hold`: the old `targetcell`'s contract at `0x4091b0` (track 4's `dense_targetcell_spec`);
* `hfast`: `FastContract` at `fast`: the contract's pre with `GuardMem` and `FastRegs` (the
  guard's `rax` = n, `r10` = m, which the fast path reads), and its post.

Both branches are covered. `tguard_cells` gives the cells the guard reads (`n` at `r + 24`, `m`
at `r + 16`, naugraph.c's statics) from the precondition's memory; with
`Track3.Refine.guardOk_of_mem` the guard's reading becomes `GuardOk n M b` on `NaugraphAt`'s
fields.
-/

namespace Track3.Targetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState
open Track3.Refine (GuardMem GuardOk Agree pr_foc' dyn_cap)
open Hex.GraphIso.Nauty (VSet)
open Std.ExtHashMap

/-- gcc's `targetcell`'s entry (chunk 52, `denseTargetcell`); `t3_targetcell` falls back to it. -/
abbrev oldTargetcellA : Int := 0x4091b0

/-- The registers the guard leaves for the fast path: `rax` = n, `r10` = m (the `movslq`s of
the stack `int`s, which are `< 2^31`). -/
def FastRegs (n M : Nat) (d : MachineData) : Prop :=
  d.regs.rax.toBitVec = BitVec.ofNat 64 n ∧ d.regs.r10.toBitVec = BitVec.ofNat 64 M

section
variable {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
  (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

/-- `targetcellContractAt`'s precondition. -/
def TPre (t : MachineData) : Prop :=
  SysV.Call 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
      ra t ∧
    t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
    t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel ∧
    t.rom = denseImage.romMem ∧ Absent naugraphBit 512 t.dmem ∧
    TBounds n M level tcLevel hint

/-- `targetcellContractAt`'s postcondition. -/
def TPost (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os' = os ∧
    SysV.Ret 200 (TArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level hint M dnSz dn R)
      ra t s ∧
    s.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint)

theorem targetcellContractAt_eq (entry : Int64) :
    targetcellContractAt entry rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra =
    ProcSpec denseImage entry ra
      (fun _ t => TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t)
      (TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra) := rfl

/-- **The fast path's contract** at `fast`: `targetcellContractAt` with the dispatch condition
(`GuardMem n M`, read from memory) added to the precondition. -/
def FastContract (fast : Int64) : Prop :=
  ProcSpec denseImage fast ra
    (fun _ t => TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t ∧
      GuardMem n M t.dmem ∧ FastRegs n M t)
    (TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra)

variable {rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra}

theorem TPre.agree {t s : MachineData} (h : Agree t s)
    (hp : TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t) :
    TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra s := by
  obtain ⟨⟨hal, hdf, hm⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h8⟩ <;>
    simp only [EntryAligned, h.rsp, h.df, h.dmem, h.rdi, h.rsi, h.rdx, h.rcx, h.r8,
      h.rom] <;> assumption

theorem TPost.agree {t t' : MachineData} (h : Agree t t') {os os' : OS} {s : MachineData}
    (hp : TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os t' os' s) :
    TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os t os' s := by
  obtain ⟨hos, ⟨hrsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, hm⟩, hrax⟩ := hp
  refine ⟨hos, ⟨?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hrax⟩
  · rw [hrsp, h.rsp]
  · rw [hbx, h.rbx]
  · rw [hbp, h.rbp]
  · rw [h12, h.r12]
  · rw [h13, h.r13]
  · rw [h14, h.r14]
  · rw [h15, h.r15]
  · rw [h.rsp] at hm; exact hm

/-- **`targetcellContractAt` at the new entry from the guard, the old `targetcell` and the fast
path.** Guard fails: the state at `oldTargetcellA` `Agree`s with the entry, so `hold`'s pre holds
there and its post is the entry's. Guard passes: the same, with `GuardMem` for `hfast`. -/
theorem contract_of_guard (entry fast : Int64)
    (hguard : ∀ t, TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t →
      Eventually (step1 denseImage.exe)
        (fun st => Agree t st.data ∧
          (st.pc = Int64.ofInt oldTargetcellA ∨
            (st.pc = fast ∧ GuardMem n M st.data.dmem ∧ FastRegs n M st.data)))
        ⟨t, entry⟩)
    (hold : targetcellContractAt (Int64.ofInt oldTargetcellA) rows g gw lab ptn labv ptnv level
      tcLevel hint M dnSz dn R ra)
    (hfast : FastContract rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra fast) :
    targetcellContractAt entry rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra := by
  rw [targetcellContractAt_eq] at hold ⊢
  intro os t hpre
  refine lift (hguard t hpre) fun ⟨s, pc⟩ ⟨hag, hbr⟩ => ?_
  have hpre' := TPre.agree hag hpre
  have k : ∀ σ : Proc, (σ.exit = none ∧ σ.m.pc = ra ∧
      TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os s σ.os σ.m.data) →
      (σ.exit = none ∧ σ.m.pc = ra ∧
      TPost rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra os t σ.os σ.m.data) :=
    fun σ ⟨h1, h2, h3⟩ => ⟨h1, h2, TPost.agree hag h3⟩
  rcases hbr with hpc | ⟨hpc, hg, hfr⟩
  · simp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ k (hold os s hpre')
  · simp only at hpc hg hfr; subst hpc
    exact eventually_weaken _ _ _ _ k (hfast os s ⟨hpre', hg, hfr⟩)

end

/-! ## What the guard reads, from the precondition's memory -/

/-- The cells the guard reads (`n` at `r + 24`, `m` at `r + 16`, as 8-byte slots whose low 32 bits
are the `int`s), and naugraph.c's statics with the size bounds `guardOk_of_mem` asks for. -/
theorem tguard_cells {n : Nat} (rows : Array (VSet n)) (g : BitVec 64) (gw : Nat → BitVec 64)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64) (m : Mem 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve 200 r ⋆
      TArgs r rows g gw lab ptn labv ptnv level hint M dnSz dn R)) :
    ∃ (vn vM : BitVec 64) (nb : NaugraphF → Int),
      vn.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧ vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧
      nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧
      (0 ≤ nb .workpermSz ∧ nb .workpermSz < 2 ^ 64) ∧ (0 ≤ nb .bucketSz ∧ nb .bucketSz < 2 ^ 64) ∧
      (0 ≤ nb .worksetSz ∧ nb .worksetSz < 2 ^ 64) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 24#64)) ⋆ F) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vM.toInt).At (r + 16#64)) ⋆ F) ∧
      (∃ F, m =⋆ naugraphR.At nb ⋆ F) := by
  unfold TArgs at h
  refine pr_foc' (C := ArgInt (r + 24) n) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨vn, hvn, h3⟩, h4⟩ := h1
  have hn : m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 24#64)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := ArgInt (r + 16) M) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨vM, hvM, h3⟩, h4⟩ := h1
  have hM : m =⋆ Eq ((Int.toBytes 8 vM.toInt).At (r + 16#64)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨nb, hsz, hdn, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨ma, md3, -, -, ⟨mb, md2, -, -, ⟨mc, md1, -, -, hAt, hd1⟩, hd2⟩, hd3⟩ := h3'
  have hW : m =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  refine ⟨vn, vM, nb, hvn, hvM, hsz, hdn, dyn_cap hd2 (by decide), dyn_cap hd1 (by decide),
    dyn_cap hd3 (by decide), ⟨_, hn⟩, ⟨_, hM⟩, ⟨_, by ecancel⟩⟩

/-- From the precondition and the guard's reading: `GuardOk n M b` for the statics `b` of the
precondition's `NaugraphAt` (the fast path's starting point: the three blocks are big enough). -/
theorem tpre_guardOk {n : Nat} {rows : Array (VSet n)} {g : BitVec 64} {gw : Nat → BitVec 64}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level tcLevel : Nat} {hint : Int} {M : Nat}
    {dnSz dn : Int} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (hp : TPre rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn R ra t)
    (hg : GuardMem n M t.dmem) :
    ∃ nb : NaugraphF → Int, nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ GuardOk n M nb ∧
      ∃ F, t.dmem =⋆ naugraphR.At nb ⋆ F := by
  obtain ⟨-, -, nb, -, -, h1, h2, h3, h4, h5, -, -, ⟨F, hF⟩⟩ :=
    tguard_cells rows g gw lab ptn labv ptnv level hint M dnSz dn R ra _ _ hp.1.2.2
  exact ⟨nb, h1, h2, Track3.Refine.guardOk_of_mem hF h3 h4 h5 hg, F, hF⟩

end Track3.Targetcell
