import Correct
import HexSpec

namespace KrakenPilot

open Hex.GraphIso.Nauty NautyVerified.Proofs.Nextelement

/-- The symbol and instruction addresses extracted from each actual linked ELF. -/
abbrev linkedLayout (b : Build) : Kraken.WellFormedLayout (program b) :=
  match b with
  | .speed => layoutO2
  | .size => layoutOs

/-- One kernel-checked theorem about the full machine call and the pinned
    executable Lean reference, including the ABI postcondition. -/
theorem isautom_refines_hex (b : Build) [Kraken.WellFormedLayout (program b)] (d : GraphInput)
    (rows : Array (VSet d.n)) (perm : Array Nat) (ra : Int64)
    (repr : ∀ i < d.n, ∀ j, rows[i]!.mem j = true ↔ InSet (d.row i) d.m j)
    (lookup : ∀ i < d.n, d.perm i = perm[i]!) :
    CallSpec (program b) "isautom" ra (fun s => InputImage b d s ra)
      (fun s t => t.regs.rax = (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1 else 0) ∧
        Restored s.regs t.regs ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.df = s.df ∧ loopImage b d s t.dmem)
      (by cases b <;> decide) := by
  have run := isautom_correct b d ra
  have spec := hex_iff_word_rows rows perm d.row d.perm repr lookup d.permBound
  intro s input
  refine eventually_weaken _ _ _ _ ?_ (run s input)
  rintro ⟨t,pc⟩ ⟨rfl, result, abi⟩
  refine ⟨rfl,?_,abi⟩
  rcases result with ⟨val,yes⟩ | ⟨val,no⟩
  · rw [spec.mpr yes]; exact val
  · rw [Bool.eq_false_iff.mpr (fun h => no (spec.mp h))]; exact val

#print axioms isautom_refines_hex

/-- The empty graph takes the vacuous-success branch before any graph or
    permutation load. Only the register-save area and return slot are needed. -/
theorem isautom_empty_refines_hex (b : Build) [Kraken.WellFormedLayout (program b)]
    (rows : Array (VSet 0)) (perm : Array Nat) (ra : Int64) :
    CallSpec (program b) "isautom" ra
      (fun s => s.regs.r8.toBitVec.setWidth 32 = 0 ∧ stackAllocated b s ∧
        stackReads b (afterSave b s).dmem (allocatedRegs b s).rsp s.regs ra)
      (fun s t => t.regs.rax = (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1 else 0) ∧
        Restored s.regs t.regs ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.df = s.df ∧ t.dmem = (afterSave b s).dmem)
      (by cases b <;> decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? (k := 0) (by cases b <;> rfl)]
  rintro s ⟨zero,room,read⟩
  refine eventually_trans _ _ _ _ (enterEmpty b s zero room) ?_
  rintro ⟨t,pc⟩ ⟨rfl,rt,mt,dt⟩
  dsimp only at *
  refine eventually_weaken _ _ _ _ ?_ (returnFrame b t s.regs ra (by rw [mt,rt]; exact read))
  rintro ⟨z,pc⟩ ⟨rfl,saved,val,sp,mz,dz⟩
  dsimp only at *
  have hex : Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true :=
    Hex.GraphIso.Nauty.isautom_iff .. |>.mpr (by intro i hi; omega)
  exact ⟨rfl,by rw [hex,val,rt]; rfl,saved,by rw [sp,rt,originalSP],dz.trans dt,mz.trans mt⟩

abbrev linked_isautom_refines_hex (b : Build) := @isautom_refines_hex b (linkedLayout b)
abbrev linked_empty_refines_hex (b : Build) := @isautom_empty_refines_hex b (linkedLayout b)

#print axioms isautom_empty_refines_hex

end KrakenPilot
