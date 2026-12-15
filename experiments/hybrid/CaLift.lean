import CaAsm

/-!
# `cheapautom` under its entry label

The decoded programs are `caBody` behind an entry label: `cheapautom` for the dense ELF and
`cheapautom_sg` for the sparse one (`CaPrograms`, `SparseCaPrograms`). `ca_lift`: for every
label `nm` and every well-formed layout of `.label nm :: caBody`, the routine meets `CaNative`.
The label has size `0`, so the entry is `caBody`'s under the induced layout, and Kraken's
`Eventually.append_right` carries `caBody`'s runs over (`ca_native`).
-/

namespace NautyVerified.Hybrid.CaAsm

open Kraken (WellFormedLayout Layout)
open NautyVerified.Hybrid.CellsAsm

set_option linter.deprecated false
set_option maxRecDepth 100000

/-- The routine behind the entry label `nm`. -/
abbrev entryL (nm : String) : Program := [.label nm]

theorem body_bound : Program.usedLabels caBody ⊆ Kraken.Program.labels caBody := by
  decide +kernel

/-- The entry of `.label nm :: caBody` is that of `caBody` under the induced layout. -/
theorem entry_drop (nm : String) [l : WellFormedLayout (entryL nm ++ caBody)] :
    (entryL nm ++ caBody).toExecutable.addrOf 0 =
      (@Kraken.Program.toExecutable _ _ caBody (WellFormedLayout.drop (entryL nm)).toLayout).addrOf 0 := by
  rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
  show l.start = l.start + _
  simp [Layout.size]

/-- **`cheapautom` behind any entry label**, under every layout, meets `CaNative`. -/
theorem ca_lift (nm : String) [l : WellFormedLayout (entryL nm ++ caBody)] :
    CaNative (entryL nm ++ caBody).toExecutable := by
  intro s ra R level dg n res outs hpc hret hrdi hrsi hrdx hrcx hlens hholds hpair hsmall hon
  have key := @ca_native (WellFormedLayout.drop (entryL nm)) s ra R level dg n res outs
    (hpc.trans (entry_drop nm)) hret hrdi hrsi hrdx hrcx hlens hholds hpair hsmall hon
  exact @Eventually.append_right (entryL nm) caBody l body_bound _ s key

/-- `ca_lift` for a program known to be `caBody` behind the label `nm`. -/
theorem ca_native_of (p : Program) (nm : String) (hp : p = entryL nm ++ caBody) [WellFormedLayout p] :
    CaNative p.toExecutable := by
  subst hp
  exact ca_lift nm

end NautyVerified.Hybrid.CaAsm
