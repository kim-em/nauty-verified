import Track4.Sp.Fn.Nauty.Small
import Track4.Lib.SparseDispatch

/-!
# `nausparse_check` meets `NausparseCheckC`

`nausparse_check(64, m, n, 0x7274)` (chunk 51, `0x4095b0`). The proof of the code is spPort's
port `Track4.Sp.Fn.sparse_nausparse_check_spec` (`CheckC`, no stack used on the path taken: the
`fwrite`/`exit` error branches are not taken because `edi = 64` and `ecx = 0x7274 > 0x7273`).
`NausparseCheckC` reserves `nausparseCheckD = 8` bytes; `call_reserve0`/`ret_reserve0` move the
reservation into the frame.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Kraken.Stack (Owned Reserve)

namespace Track4.Sp.Fn

namespace NausparseCheckS

/-- A `d`-byte reservation is a `0`-byte one with the `d` bytes in the frame. -/
theorem call_reserve0 {d : Nat} {R : Mem 64 → Prop} {ra : Int64} {t : MachineData}
    (h : SysV.Call d R ra t) : SysV.Call 0 (Reserve d t.regs.rsp.toBitVec ⋆ R) ra t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  simp only [Reserve, BitVec.sub_zero, Owned.zero, Std.ExtHashMap.emp_sep] at h3 ⊢
  exact h3

theorem ret_reserve0 {d : Nat} {R : Mem 64 → Prop} {ra : Int64} {t s : MachineData}
    (h : SysV.Ret 0 (Reserve d t.regs.rsp.toBitVec ⋆ R) ra t s) : SysV.Ret d R ra t s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  simp only [Reserve, BitVec.sub_zero, Owned.zero, Std.ExtHashMap.emp_sep] at h4 ⊢
  exact h4

end NausparseCheckS

open NausparseCheckS in
/-- **`nausparse_check`** meets its dispatch contract `NausparseCheckC`. -/
theorem sparse_nausparse_check_disp_spec (R : Mem 64 → Prop) (ra : Int64) :
    Track4.SparseDispatch.NausparseCheckC (Int64.ofInt Track4.SparseDispatch.nausparseCheckA)
      R ra := by
  intro os t ⟨hc, hdi, hcx⟩
  have h := sparse_nausparse_check_spec
    (Reserve Track4.SparseDispatch.nausparseCheckD t.regs.rsp.toBitVec ⋆ R) ra os t
    ⟨call_reserve0 hc, hdi, hcx⟩
  rw [show Track4.Sp.NautyState.nausparseCheckA = Track4.SparseDispatch.nausparseCheckA
    from rfl] at h
  exact eventually_trans _ _ _ _ h fun σ ⟨he, hpc, hos, hret, hdm, hrom⟩ =>
    .done _ ⟨he, hpc, hos, ret_reserve0 hret, hdm, hrom⟩

end Track4.Sp.Fn
