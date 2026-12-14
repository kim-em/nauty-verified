import Track4.Sp.Fn.T3NtCount.Body
import Track4.Dense.Layout

/-!
# `t3s_ntcount`: the slice's own sized layout

`ntLayout`: `ntProg` at `0x40dd80` with the A2 ELF's instruction sizes (`ntSizes`, from
`chunk060_expected`; the trap has the exit `jmp`'s 5 bytes). Under it the entry is `0x40dd80`
and the trap `0x40de03` (the exit `jmp`'s address); `nt_body_own` is `nt_body` there.
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Track4.Dense (sizedLayout size_sizedLayout)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

/-- The sizes of `ntProg`'s directives in the A2 ELF. -/
def ntSizes : List Nat :=
  [0, 5, 0, 4, 5, 4, 5, 4, 3, 2, 5, 4, 4, 4, 4, 2, 4, 2, 3, 0, 3, 4, 3, 2, 5, 2, 0, 4, 0, 4, 4, 3, 2,
   5, 2, 0, 4, 0, 4, 3, 2, 0, 4, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 2, 0, 5, 5, 4, 4, 0, 4, 4,
   7, 5, 2, 2]

/-- `ntProg` with its sizes. -/
def ntSized : List (Directive × Nat) := ntProg.zip ntSizes

theorem ntSized_fst : ntSized.map Prod.fst = ntProg := by decide +kernel
theorem ntSized_snd : ntSized.map Prod.snd = ntSizes := by decide +kernel
theorem ntSized_sizeOk : ntSized.all Track4.SizeOk = true := by decide +kernel
theorem ntSizes_sum : ntSizes.sum = 220 := by decide +kernel
theorem ntProg_labels_nodup : (Kraken.Program.labels ntProg).Nodup := by decide +kernel

/-- `ntProg` on its own: at `0x40dd80`, with its own sizes. -/
@[instance_reducible]
noncomputable def ntLayout : WellFormedLayout ntProg :=
  @WellFormedLayout.mk _ _ ntProg (sizedLayout 0x40dd80 ntProg ntSizes)
    (by rw [size_sizedLayout ntSized_fst ntSized_snd ntSized_sizeOk, ntSizes_sum]; decide)
    ntProg_labels_nodup

theorem nt_entry_layout : (letI := ntLayout; ntProg.toExecutable.addrOf 0) = 0x40dd80 := by
  decide +kernel

theorem nt_trap_layout : (letI := ntLayout; ntProg.toExecutable.addrOf 45) = 0x40de03 := by
  decide +kernel

/-- **`nt_body` in the slice's own layout**: from `OH q` at `0x40dd80` to `OX` at `0x40de03`. -/
theorem nt_body_own (t : MachineData) (P : RP) (st : Hex.GraphIso.Nauty.Sparse.RefineSt P.n)
    (split : Nat) (V0 V : BV) (q : Nat) (s : MachineData)
    (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!)
    (hO : OH t P st split V0 V q s) (hci : CInv P.G (sX P st V0.w3) split q 0) :
    letI := ntLayout
    Eventually (step1 ntProg.toExecutable) (fun m =>
      m.pc = 0x40de03 ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40dd80⟩ := by
  letI := ntLayout
  have h := nt_body t P st split V0 V q s hF hv hcell hce hqe hO hci
  rw [nt_entry_layout, nt_trap_layout] at h
  exact h

end Track4.Sp.Fn.T3NtCount
