import Track4.Sp.Fn.Nauty.Addr

/-!
# `nauty()`: composing the body in the process

The body is a chain of `Eventually (Proc.step sparseImage) (Pt pc Q)` facts: the process is
running (`exit = none`) at `pc` with `Q os data`. `pt_run` lifts a chunk-25 segment, `pt_call`
uses a callee's `ProcSpec`, `pt_trans` chains. `NT` (the read-only tables `nauty()` and its
callees read) holds along any execution from a state where it holds (`eventually_nt`), so a
point of the chain can get it from the entry (`pt_nt`).

The stack below the body's frame (`Owned (D - 136) (sp - D)`) splits at a call into the
return-address slot, the callee's reservation and the rest (`stk_call`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search

/-! ## Read-only tables -/

private theorem nb_inRom_d000 {o n : Nat} (h : o + n ≤ 4096) :
    InRom sparseImage.romMem (BitVec.ofNat 64 (0x411000 + o)) n := by
  intro i hi
  rw [Track4.Sp.Fn.sparse_romMem]
  have ha : BitVec.ofNat 64 (0x411000 + o) + BitVec.ofNat 64 i =
      BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (o + i) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hl := sparsePiece_11000_length
  have hg := get?_At_idx (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000))
    (BitVec.ofNat 64 0x411000) (o + i) (by omega)
    (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])
  rw [ha, mem_iff_isSome_getElem?, Mem.storeBytes, ← get?_eq_getElem?, get?_eq_getElem?, union_eq,
    getElem?_union, ← get?_eq_getElem?, hg]
  rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  simp

theorem nb_nautyRoA_inRom : InRom sparseImage.romMem nautyRoA 64 :=
  nb_inRom_d000 (o := 0x30) (by omega)

theorem nb_nautyOneA_inRom : InRom sparseImage.romMem nautyOneA 8 :=
  nb_inRom_d000 (o := 0x828) (by omega)

/-- The read-only tables `nauty()` and its callees read stay readable. -/
def NT (s : MachineData) : Prop :=
  Tabs s ∧ RomInv sparseImage.romMem nautyRoA 64 s ∧ RomInv sparseImage.romMem nautyOneA 8 s

theorem eventually_nt {P : Proc → Prop} {σ : Proc} (h : Eventually (Proc.step sparseImage) P σ)
    (hs : NT σ.m.data) : Eventually (Proc.step sparseImage) (fun σ' => P σ' ∧ NT σ'.m.data) σ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hs
  have := eventually_romInv nb_nautyOneA_inRom (eventually_romInv nb_nautyRoA_inRom
    (eventually_romInv sparse_revMask_inRom (eventually_romInv sparse_sparseBit_inRom
      (eventually_romInv sparse_nautilBit_inRom (eventually_romInv sparse_nautyBit_inRom h h1) h2) h3)
      h4) h5) h6
  exact eventually_weaken _ _ _ _ (fun _ ⟨⟨⟨⟨⟨⟨hp, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ =>
    ⟨hp, ⟨a1, a2, a3, a4⟩, a5, a6⟩) this

/-! ## Points of the body -/

/-- The process runs at `pc` with `Q os data`. -/
def Pt (pc : Int64) (Q : OS → MachineData → Prop) : Proc → Prop :=
  fun σ => σ.exit = none ∧ σ.m.pc = pc ∧ Q σ.os σ.m.data

theorem pt_trans {σ : Proc} {pc : Int64} {Q : OS → MachineData → Prop} {P : Proc → Prop}
    (h : Eventually (Proc.step sparseImage) (Pt pc Q) σ)
    (k : ∀ os d, Q os d → Eventually (Proc.step sparseImage) P ⟨⟨d, pc⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P σ := by
  refine eventually_trans _ _ _ _ h ?_
  rintro ⟨⟨d, pc'⟩, os, ex⟩ ⟨hx, hpc, hq⟩
  simp only at hx hpc hq; subst hx hpc
  exact k os d hq

theorem pt_weaken {σ : Proc} {pc : Int64} {Q Q' : OS → MachineData → Prop}
    (h : Eventually (Proc.step sparseImage) (Pt pc Q) σ) (hq : ∀ os d, Q os d → Q' os d) :
    Eventually (Proc.step sparseImage) (Pt pc Q') σ :=
  eventually_weaken _ _ _ _ (fun _ ⟨a, b, c⟩ => ⟨a, b, hq _ _ c⟩) h

theorem pt_nt {σ : Proc} {pc : Int64} {Q : OS → MachineData → Prop}
    (h : Eventually (Proc.step sparseImage) (Pt pc Q) σ) (hs : NT σ.m.data) :
    Eventually (Proc.step sparseImage) (Pt pc (fun os d => Q os d ∧ NT d)) σ :=
  eventually_weaken _ _ _ _ (fun _ ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩) (eventually_nt h hs)

theorem pt_done {os : OS} {d : MachineData} {pc : Int64} {Q : OS → MachineData → Prop}
    (h : Q os d) : Eventually (Proc.step sparseImage) (Pt pc Q) ⟨⟨d, pc⟩, os, none⟩ :=
  .done _ ⟨rfl, rfl, h⟩

section
attribute [local instance] chunk025_layout

/-- A chunk-25 segment in the process. -/
theorem pt_run {os : OS} {s : MachineData} {k : Nat} {P : MachineState → Prop}
    (h : Eventually (step1 chunk025.toExecutable) P ⟨s, A k⟩) :
    Eventually (Proc.step sparseImage) (fun σ => σ.exit = none ∧ σ.os = os ∧ P σ.m)
      ⟨⟨s, A k⟩, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk025_eventually' h)
    fun m hm => .done _ ⟨rfl, rfl, hm⟩

end

/-- A call through a callee's contract. -/
theorem pt_call {σ0 : Proc} {e ra : Int64} {P : Proc → Prop}
    {Pre : OS → MachineData → Prop} {Post : OS → MachineData → OS → MachineData → Prop}
    (h : Eventually (Proc.step sparseImage) P σ0) (hs : ProcSpec sparseImage e ra Pre Post)
    (hP : ∀ σ, P σ → σ.exit = none ∧ σ.m.pc = e ∧ Pre σ.os σ.m.data) :
    Eventually (Proc.step sparseImage)
      (fun σ' => σ'.exit = none ∧ σ'.m.pc = ra ∧
        ∃ σ, P σ ∧ Post σ.os σ.m.data σ'.os σ'.m.data) σ0 := by
  refine eventually_trans _ _ _ _ h fun σ hσ => ?_
  obtain ⟨hx, hpc, hpre⟩ := hP σ hσ
  obtain ⟨⟨d, pc⟩, os, ex⟩ := σ
  simp only at hx hpc hpre; subst hx hpc
  exact eventually_weaken _ _ _ _ (fun _ ⟨a, b, c⟩ => ⟨a, b, _, hσ, c⟩) (hs os d hpre)

/-! ## The stack at a call -/

/-- The body's stack below the frame at a call from the body (`rsp = sp - 136`): the return
address slot at `sp - 144`, the callee's reservation of `d` bytes, the rest. -/
theorem stk_call (sp : BitVec 64) (D d : Nat) (h : 144 + d ≤ D) (hD : D < 2 ^ 64) :
    Owned (D - 136) (sp - BitVec.ofNat 64 D) =
      Owned 8 (sp - 144) ⋆ (Reserve d (sp - 144) ⋆ Owned (D - 144 - d) (sp - BitVec.ofNat 64 D)) := by
  have e1 := Owned.split (D - 144 - d) (d + 8) (sp - BitVec.ofNat 64 D) (by omega)
  have e2 := Owned.split d 8 (sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 144 - d)) (by omega)
  rw [show D - 144 - d + (d + 8) = D - 136 by omega] at e1
  rw [e1, e2, Reserve]
  have hD' : BitVec.ofNat 64 D = BitVec.ofNat 64 (D - 144 - d) + (144#64 + BitVec.ofNat 64 d) := by
    rw [show (144#64 : BitVec 64) = BitVec.ofNat 64 144 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]; congr 1; omega
  have a1 : sp - BitVec.ofNat 64 D + BitVec.ofNat 64 (D - 144 - d) = sp - 144 - BitVec.ofNat 64 d := by
    rw [hD']; generalize BitVec.ofNat 64 (D - 144 - d) = x; generalize BitVec.ofNat 64 d = y; bv_omega
  have a2 : sp - 144 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = sp - 144 := by
    generalize BitVec.ofNat 64 d = y; bv_omega
  rw [a1]; rw [a2]
  ac_rfl

end Track4.Sp.Fn.NautyBody
