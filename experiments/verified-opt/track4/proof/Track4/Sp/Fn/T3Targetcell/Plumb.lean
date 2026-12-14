import Track4.Sp.Fn.T3Targetcell.Segs
import Track4.Lib.SparseDispatch

/-!
# Plumbing: `t3s_targetcell`'s contract from its guard, the old `targetcell_sg` and the fast path

`t3s_targetcell` starts with a guard: if one of nausparse.c's `work1_sz .. work4_sz` is below
`n` (unsigned), it tail-jumps to gcc's `targetcell_sg` at `0x409610` (`oldTargetcellSgA`),
having changed only `rax` and the flags (`Track3.Refine.Agree` allows `rax`, `r10`, `r11`);
otherwise it continues at its fast path (`fast`, H). This file proves `TargetcellSgC` at the
new entry from

* `hguard`: the guard, as an `Eventually` of the sparse image's Kraken semantics from the new
  entry, ending at the old entry or at `fast` (with `GuardMemS n`, `FastRegs n`), `Agree`ing with
  the entry;
* `hold`: the old `targetcell_sg`'s contract at `0x409610` (`Track4.Sp.Fn.sparse_targetcell_sg_spec`);
* `hfast`: `FastContract` at `fast`: the contract's pre with `GuardMemS` and `FastRegs`, and its
  post.

Both branches are covered (dense `Fn/T3Targetcell/Plumb.lean`'s `contract_of_guard`).
-/

namespace Track3.SpTargetcell

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Track3.Refine (Agree)

/-- **The dispatch condition, as the guard reads it**: the four size statics, as 8-byte
unsigned loads, are at least `n`. -/
def GuardMemS (n : Nat) (m : DataMem) : Prop :=
  ∃ z1 z2 z3 z4 : Nat, m.loadInt work1SzA 8 = some (z1 : Int) ∧
    m.loadInt work2SzA 8 = some (z2 : Int) ∧ m.loadInt work3SzA 8 = some (z3 : Int) ∧
    m.loadInt work4SzA 8 = some (z4 : Int) ∧ n ≤ z1 ∧ n ≤ z2 ∧ n ≤ z3 ∧ n ≤ z4

/-- The register the guard leaves for the fast path: `rax` = n (the `movslq` of the stack `int`,
which is `< 2^31`). -/
def FastRegs (n : Nat) (d : MachineData) : Prop :=
  d.regs.rax.toBitVec = BitVec.ofNat 64 n

section
variable {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64)
  (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int)
  (R : Mem 64 → Prop) (ra : Int64)

/-- `TargetcellSgC`'s precondition. -/
def TPre (t : MachineData) : Prop :=
  SysV.Call targetcellSgD
      (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t ∧
    t.regs.rdi.toBitVec = sg ∧ t.regs.rsi.toBitVec = lab ∧ t.regs.rdx.toBitVec = ptn ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
    t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel ∧
    TBounds n M level tcLevel hint

/-- `TargetcellSgC`'s postcondition. -/
def TPost (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  os' = os ∧
    SysV.Ret targetcellSgD
      (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t s ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32
      (Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint)

theorem targetcellSgC_eq (entry : Int64) :
    TargetcellSgC entry G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra =
    ProcSpec sparseImage entry ra
      (fun _ t => TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t)
      (TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra) := rfl

/-- **The fast path's contract** at `fast`: `TargetcellSgC` with the dispatch condition
(`GuardMemS n`, read from memory) and `rax = n` added to the precondition. -/
def FastContract (fast : Int64) : Prop :=
  ProcSpec sparseImage fast ra
    (fun _ t => TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t ∧
      GuardMemS n t.dmem ∧ FastRegs n t)
    (TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra)

variable {G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra}

theorem TPre.agree {t s : MachineData} (h : Agree t s)
    (hp : TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t) :
    TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra s := by
  obtain ⟨⟨hal, hdf, hm⟩, h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, h6⟩ <;>
    simp only [EntryAligned, h.rsp, h.df, h.dmem, h.rdi, h.rsi, h.rdx, h.rcx, h.r8] <;>
    assumption

theorem TPost.agree {t t' : MachineData} (h : Agree t t') {os os' : OS} {s : MachineData}
    (hp : TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t' os' s) :
    TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t os' s := by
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

/-- **`TargetcellSgC` at the new entry from the guard, the old `targetcell_sg` and the fast
path.** Guard fails: the state at `oldTargetcellSgA` `Agree`s with the entry, so `hold`'s pre
holds there and its post is the entry's. Guard passes: the same, with `GuardMemS` for
`hfast`. -/
theorem contract_of_guard (entry fast : Int64)
    (hguard : ∀ t, TPre G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra t →
      Eventually (step1 sparseImage.exe)
        (fun st => Agree t st.data ∧
          (st.pc = Int64.ofInt oldTargetcellSgA ∨
            (st.pc = fast ∧ GuardMemS n st.data.dmem ∧ FastRegs n st.data)))
        ⟨t, entry⟩)
    (hold : TargetcellSgC (Int64.ofInt oldTargetcellSgA) G sg L lab ptn labv ptnv level tcLevel
      hint M snSz sn R ra)
    (hfast : FastContract G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra fast) :
    TargetcellSgC entry G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra := by
  rw [targetcellSgC_eq] at hold ⊢
  intro os t hpre
  refine lift (hguard t hpre) fun ⟨s, pc⟩ ⟨hag, hbr⟩ => ?_
  have hpre' := TPre.agree hag hpre
  have k : ∀ σ : Proc, (σ.exit = none ∧ σ.m.pc = ra ∧
      TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os s σ.os σ.m.data) →
      (σ.exit = none ∧ σ.m.pc = ra ∧
      TPost G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra os t σ.os σ.m.data) :=
    fun σ ⟨h1, h2, h3⟩ => ⟨h1, h2, TPost.agree hag h3⟩
  rcases hbr with hpc | ⟨hpc, hg, hfr⟩
  · simp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ k (hold os s hpre')
  · simp only at hpc hg hfr; subst hpc
    exact eventually_weaken _ _ _ _ k (hfast os s ⟨hpre', hg, hfr⟩)

end

end Track3.SpTargetcell
