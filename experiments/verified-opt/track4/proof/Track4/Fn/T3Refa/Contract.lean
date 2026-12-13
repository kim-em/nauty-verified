import Track4.Fn.T3Refa.Entry
import Track4.Fn.T3Refine.Plumb
import Track4.Dense.All

/-!
# `t3_refa`'s contract (Tier C)

`chunk060` is `t3_refa` (`chunk060_eq`). `dense_entry`: from `RefineContract`'s precondition at
`0x40a3c0` the entry block (`entry_spec`) reaches `t3_refine` (`0x4098c0`) or `.Lra_grow`
(`0x40a3f1`), changing only `rax`, `r10`, `r11` and the flags. `SegGrow`: from `.Lra_grow`,
the three `DYNALLOC1`s and the `jmp` reach `t3_refine` with `RefineContract`'s precondition
again (same parameters; naugraph.c's blocks regrown inside `NaugraphAt dnSz dn`, the old ones
in the heap's `Junk`), the same `rsp` and callee-saved registers, and the same OS.
`dense_t3_refa_spec_of`: `RefineContract` at `0x40a3c0` from `SegGrow` and t3_refine's.
-/

namespace Track3.Refa

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState Track4.RefineC
open Track3.Refine (Agree RefPre RefPost refineContract_eq guard_cells toBytes8_ofInt)
open Std.ExtHashMap
open Hex.GraphIso.Nauty (VSet)

set_option maxRecDepth 100000

/-- The bridge from the generated chunk to the literal program the block proofs are about. -/
theorem chunk060_eq : chunk060 = refaProg := by decide

theorem ra_entry : (letI := chunk060_layout; chunk060.toExecutable.addrOf 0) =
    Int64.ofInt 0x40a3c0 := by
  letI := chunk060_layout; decide
theorem ra_grow : (letI := chunk060_layout; chunk060.toExecutable.addrOf 10) =
    Int64.ofInt 0x40a3f1 := by
  letI := chunk060_layout; decide
set_option maxHeartbeats 0 in
theorem ra_t3 : (letI := chunk060_layout; chunk060.toExecutable.addrOf 10 + -2865) =
    Int64.ofInt 0x4098c0 := by
  letI := chunk060_layout; decide +kernel

/-- `s` keeps `t`'s stack pointer and callee-saved registers. -/
structure Keep (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  sv : SavedRegs t s

section
variable (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
  (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
  (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

/-- **The entry block at `0x40a3c0`**: to `t3_refine` or `.Lra_grow`. -/
theorem dense_entry (t : MachineData)
    (hpre : RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
      R ra t) :
    Eventually (step1 denseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt 0x4098c0 ∨ st.pc = Int64.ofInt 0x40a3f1))
      ⟨t, Int64.ofInt 0x40a3c0⟩ := by
  obtain ⟨⟨-, -, hm⟩, -, -, -, -, -, -, -, -, -⟩ := hpre
  obtain ⟨vn, vM, nb, -, -, -, -, -, ⟨F1, h1⟩, ⟨F2, h2⟩, ⟨F3, h3⟩⟩ :=
    guard_cells d ctx g gw M pl pp pnc pcnt pact pcode _ dnSz dn _ ra t.regs.rsp.toBitVec t.dmem hm
  have hw := naugraphR.load h3 .workpermSz
  have hb := naugraphR.load h3 .bucketSz
  have hs := naugraphR.load h3 .worksetSz
  rw [show naugraphR.width .workpermSz = 8 from rfl,
    show naugraphR.addr .workpermSz = Track3.Refine.workpermSzA by decide, ← toBytes8_ofInt] at hw
  rw [show naugraphR.width .bucketSz = 8 from rfl,
    show naugraphR.addr .bucketSz = Track3.Refine.bucketSzA by decide, ← toBytes8_ofInt] at hb
  rw [show naugraphR.width .worksetSz = 8 from rfl,
    show naugraphR.addr .worksetSz = Track3.Refine.worksetSzA by decide, ← toBytes8_ofInt] at hs
  have key : ∀ q : Program, q = refaProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable) (fun st => Agree t st.data ∧
        (st.pc = q.toExecutable.addrOf 10 + -2865 ∨ st.pc = q.toExecutable.addrOf 10))
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact entry_spec t vn vM _ _ _ h1 h2 hw hb hs
  rw [denseImage_exe, ← ra_entry]
  refine eventually_weaken _ _ _ _ ?_
    (chunk060_eventually' (@key chunk060 chunk060_eq chunk060_layout))
  rintro ⟨s, pc⟩ ⟨ha, hpc | hpc⟩
  · exact ⟨ha, Or.inl (hpc.trans ra_t3)⟩
  · exact ⟨ha, Or.inr (hpc.trans ra_grow)⟩

/-- **The grow path** (`.Lra_grow` to the `jmp t3_refine`), as a process-level statement. -/
def SegGrow : Prop :=
  ∀ (os : OS) (t : MachineData),
    RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra t →
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = Int64.ofInt 0x4098c0 ∧ σ.os = os ∧ Keep t σ.m.data ∧
        RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
          σ.m.data)
      ⟨⟨t, Int64.ofInt 0x40a3f1⟩, os, none⟩

variable {d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra}

theorem RefPost.keep {t t' : MachineData} (h : Keep t t') {os os' : OS} {s : MachineData}
    (hp : RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
      ra os t' os' s) :
    RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
      os t os' s := by
  obtain ⟨hos, hrsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, hm⟩ := hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.sv
  refine ⟨hos, ?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp, h.rsp]
  · rw [hbx, h1]
  · rw [hbp, h2]
  · rw [h12, h3]
  · rw [h13, h4]
  · rw [h14, h5]
  · rw [h15, h6]
  · rw [h.rsp] at hm; exact hm

theorem Keep.of_agree {t s : MachineData} (h : Agree t s) : Keep t s :=
  ⟨h.rsp, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩

theorem Keep.trans {t s u : MachineData} (h1 : Keep t s) (h2 : Keep s u) : Keep t u :=
  ⟨h2.rsp.trans h1.rsp, h2.sv.1.trans h1.sv.1, h2.sv.2.1.trans h1.sv.2.1,
    h2.sv.2.2.1.trans h1.sv.2.2.1, h2.sv.2.2.2.1.trans h1.sv.2.2.2.1,
    h2.sv.2.2.2.2.1.trans h1.sv.2.2.2.2.1, h2.sv.2.2.2.2.2.trans h1.sv.2.2.2.2.2⟩

variable (d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra)

/-- **`t3_refa`'s contract** at `0x40a3c0`, from the grow path and `t3_refine`'s contract. -/
theorem dense_t3_refa_spec_of
    (hgrow : SegGrow d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn
      R ra)
    (h3 : RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x40a3c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra := by
  rw [refineContract_eq] at h3 ⊢
  intro os t hpre
  refine lift (dense_entry d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
    dnSz dn R ra t hpre) fun ⟨s, pc⟩ ⟨hag, hbr⟩ => ?_
  have hpre' := Track3.Refine.RefPre.agree hag hpre
  rcases hbr with hpc | hpc
  · simp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ (fun σ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, RefPost.keep (Keep.of_agree hag) h3⟩) (h3 os s hpre')
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (hgrow os s hpre') fun ⟨⟨u, pc⟩, os', ex⟩ ⟨hex, hpc, hos,
      hk, hpu⟩ => ?_
    simp only at hex hpc hos hk hpu; subst hex hpc hos
    exact eventually_weaken _ _ _ _ (fun σ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, RefPost.keep ((Keep.of_agree hag).trans hk) h3⟩) (h3 _ u hpu)

end

end Track3.Refa
