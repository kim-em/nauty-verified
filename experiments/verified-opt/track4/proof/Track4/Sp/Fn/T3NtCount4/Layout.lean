import Track4.Sp.Fn.T3NtCount4.Body
import Track4.Dense.Layout

/-!
# `t3s_ntc4`: the slice's own sized layout

`ntcLayout`: `ntcProg` at `0x40e580` with the n16 ELF's instruction sizes (`ntcSizes`, from
`chunk086_expected`; the trap has the exit `jmp`'s 5 bytes). Under it the entry is `0x40e580`
and the trap `0x40e87b` (the exit `jmp`'s address); `nt_body_own` is `nt_body` there.
-/

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Track4.Dense (sizedLayout size_sizedLayout)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

/-- `ntcProg` with its sizes. -/
def ntcSized : List (Directive × Nat) := ntcProg.zip ntcSizes

theorem ntcSized_fst : ntcSized.map Prod.fst = ntcProg := by decide +kernel
theorem ntcSized_snd : ntcSized.map Prod.snd = ntcSizes := by decide +kernel
theorem ntcSized_sizeOk : ntcSized.all Track4.SizeOk = true := by decide +kernel
theorem ntcSizes_sum : ntcSizes.sum = 1488 := by decide +kernel
theorem ntcProg_labels_nodup : (Kraken.Program.labels ntcProg).Nodup := by decide +kernel

/-- `ntcProg` on its own: at `0x40e580`, with its own sizes. -/
@[instance_reducible]
noncomputable def ntcLayout : WellFormedLayout ntcProg :=
  @WellFormedLayout.mk _ _ ntcProg (sizedLayout 0x40e580 ntcProg ntcSizes)
    (by rw [size_sizedLayout ntcSized_fst ntcSized_snd ntcSized_sizeOk, ntcSizes_sum]; decide)
    ntcProg_labels_nodup

theorem ntc_entry_layout : (letI := ntcLayout; ntcProg.toExecutable.addrOf 0) = 0x40e580 := by
  decide +kernel

theorem ntc_trap_layout : (letI := ntcLayout; ntcProg.toExecutable.addrOf 242) = 0x40e87b := by
  decide +kernel

/-- **`nt_body` in the slice's own layout**: from `OH q` at `0x40e580` to `OX` at `0x40e87b`. -/
theorem nt_body_own (t : MachineData) (P : RP) (st : Hex.GraphIso.Nauty.Sparse.RefineSt P.n)
    (split : Nat) (V0 V : BV) (q : Nat) (s : MachineData)
    (hF : Fixed t P) (hv : st.Valid P.level)
    (hcell : Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split))
    (hce : (withScrX st V0.w3).cellend[split]! < P.n)
    (hqe : q ≤ (withScrX st V0.w3).cellend[split]!)
    (hO : OH t P st split V0 V q s) (hci : CInv P.G (sX P st V0.w3) split q 0) :
    letI := ntcLayout
    Eventually (step1 ntcProg.toExecutable) (fun m =>
      m.pc = 0x40e87b ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40e580⟩ := by
  letI := ntcLayout
  have h := nt_body t P st split V0 V q s hF hv hcell hce hqe hO hci
  rw [ntc_entry_layout, ntc_trap_layout] at h
  exact h

end Track4.Sp.Fn.T3NtCount4
