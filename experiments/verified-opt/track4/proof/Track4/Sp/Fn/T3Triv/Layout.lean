import Track4.Sp.Fn.T3Triv.Segs
import Track4.Dense.Layout

/-!
# TPMC: the pass's own sized layout

`tpLayout`: `tpProg` at `0x40de80` with the ELF's instruction sizes (`tpSizes`). Under it the
program points the segments meet at have their ELF addresses: the entries `t3s_tp963` (0),
`t3s_tp887` (2), `t3s_tp950` (22), the traps 26 / 31 (the stamp `jg`s), 213 / 216 (the exit
`jmp`s), the return point 95 and the half boundary 99.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Track4.Dense (sizedLayout size_sizedLayout)

/-- `tpProg` with its sizes. -/
def tpSized : List (Directive × Nat) := tpProg.zip tpSizes

theorem tpSized_fst : tpSized.map Prod.fst = tpProg := by decide +kernel
theorem tpSized_snd : tpSized.map Prod.snd = tpSizes := by decide +kernel
theorem tpSized_sizeOk : tpSized.all Track4.SizeOk = true := by decide +kernel
theorem tpSizes_sum : tpSizes.sum = 926 := by decide +kernel
theorem tpProg_labels_nodup : (Kraken.Program.labels tpProg).Nodup := by decide +kernel

/-- `tpProg` on its own: at `0x40de80`, with its own sizes. -/
@[instance_reducible]
noncomputable def tpLayout : WellFormedLayout tpProg :=
  @WellFormedLayout.mk _ _ tpProg (sizedLayout 0x40de80 tpProg tpSizes)
    (by rw [size_sizedLayout tpSized_fst tpSized_snd tpSized_sizeOk, tpSizes_sum]; decide)
    tpProg_labels_nodup

theorem tp_addr0 : (letI := tpLayout; tA 0) = 0x40de80 := by decide +kernel
theorem tp_addr2 : (letI := tpLayout; tA 2) = 0x40de83 := by decide +kernel
theorem tp_addr22 : (letI := tpLayout; tA 22) = 0x40deda := by decide +kernel
theorem tp_addr26 : (letI := tpLayout; tA 26) = 0x40dee9 := by decide +kernel
theorem tp_addr31 : (letI := tpLayout; tA 31) = 0x40df08 := by decide +kernel
theorem tp_addr95 : (letI := tpLayout; tA 95) = 0x40e01f := by decide +kernel
theorem tp_addr99 : (letI := tpLayout; tA 99) = 0x40e036 := by decide +kernel
theorem tp_addr213 : (letI := tpLayout; tA 213) = 0x40e1d6 := by decide +kernel
theorem tp_addr216 : (letI := tpLayout; tA 216) = 0x40e1e0 := by decide +kernel

/-- The `call` at 94 lands on `t3s_sortints`. -/
theorem tp_call94 :
    (letI := tpLayout; tA 95 + -1631) = Int64.ofInt Track4.Sp.Fn.SortStmt.t3sSortintsA := by
  decide +kernel

end Track4.Sp.Fn.T3Triv
