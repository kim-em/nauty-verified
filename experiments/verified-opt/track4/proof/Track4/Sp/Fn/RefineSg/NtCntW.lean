import Track4.Sp.Fn.RefineSg.NtCntL
import Track4.Sp.Fn.T3NtCount.Labels

/-!
# `refine_sg`'s nontrivial pass, part 1h: the count scan in the whole program (446 → 510)

In the sparse ELF the count scan's back edge (`jg`, piece 60's directive 508; the trap at 509 in
`refineSgProg`) goes to the NT A2 slice `t3s_ntcount` (`L40dd80`, piece 80), which scans the
splitter cell's remaining positions and jumps back to `L40b25b` (refine_sg's 510). `count_whole`:
gcc's first position on `refineSgProg` (`count_scan`, moved by `xfer`), the `jg` in the whole
program (`chunk_jcc_detour`); taken, the slice (`NtWhole`); not taken, the fall-through
`L40b25b`. Both end at 510 in `OX`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Dense
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial

set_option maxRecDepth 100000

/-- The NT A2 slice in the whole program: from `refine_sg`'s count-scan head `OH q` (past the
splitter cell's first position) at the slice's entry `0x40dd80`, the run reaches `refine_sg`'s
510 (`0x40b25b`) in `OX`. -/
def NtWhole : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q : Nat)
    (s : MachineData), Fixed t P → st.Valid P.level →
    Hex.GraphIso.Nauty.IsCell st.ptn P.level split
      ((withScrX st V0.w3).cellend[split]! + 1 - split) →
    (withScrX st V0.w3).cellend[split]! < P.n →
    q ≤ (withScrX st V0.w3).cellend[split]! →
    OH t P st split V0 V q s → CInv P.G (sX P st V0.w3) split q 0 →
    Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = 0x40b25b ∧ ∃ V', OX t P st split V0 V' m.data) ⟨s, 0x40dd80⟩

/-- Piece 60's addresses in the whole program. -/
theorem p60_addrOf (k : Nat) :
    (@Kraken.Program.toExecutable _ _ sparseProgs[60]
      (chunkWF sparseProgs sparseLayoutCat 60 (by decide)).toLayout).addrOf k =
      (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf k := congrArg (·.addrOf k) sg_placed

theorem p60_jg : sparseProgs[60][508]? =
    some (.instr (.regular .W64 .W64 (.jcc .g "L40dd80"))) := by
  show Sparse.chunk060[508]? = _; decide +kernel

theorem lab_slice : (Kraken.Executable.labels sparseProg.toExecutable).label? "L40dd80" =
    some 0x40dd80 := Track4.Sp.Fn.T3NtCount.sparse_label_L40dd80

theorem sA_509 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 508 = sA 509 := by
  decide +kernel

theorem sA_510 : (placedExe 0x40aa40 Sparse.chunk060_expected).addrOf 509 = sA 510 := by
  decide +kernel

theorem sA_510' : sA 510 = 0x40b25b := by sgaval

/-- **The count scan** in the whole program (446 → 510): from `NtR` to `OX`. -/
theorem count_whole (hNT : NtWhole) (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hv : st.Valid P.level) (hstart : split = 0 ∨ st.ptn[split - 1]! ≤ P.level)
    (hR : NtR t P st split V s) :
    Eventually (step1 sparseProg.toExecutable) (fun m =>
      m.pc = sA 510 ∧ ∃ V', OX t P st split V V' m.data) ⟨s, sA 446⟩ := by
  obtain ⟨hcell, -, hce⟩ := split_cell (withScrX_valid hv V.w3) hR.lt hstart
  have hseg := xfer (fun A m => m.pc = A 509 ∧ JgSt t P st split V split m.data) 446 (by omega) s
    fun {_} hA => count_scan t P st split V s hA hF hv hstart hR
  refine chunk_jcc_detour sparseProgs sparseLayoutCat 60 (by decide) (k := 508) p60_jg
    lab_slice (R := JgSt t P st split V split) ?_ ?_ ?_
  · rw [p60_addrOf, sA_509]
    exact hseg
  · intro m hJ hg
    obtain ⟨hle, hci, V', hO⟩ := hJ.1 hg
    refine ev_post (hNT t P st split V V' (split + 1) m hF hv hcell hce hle hO hci) ?_
    rintro m' ⟨hpc, hX⟩
    exact ⟨hpc.trans sA_510'.symm, hX⟩
  · intro m hJ hg
    obtain ⟨V', hX⟩ := hJ.2 hg
    rw [p60_addrOf, sA_510]
    exact .done _ ⟨rfl, V', hX⟩

end Track4.Sp.Fn.RefineSg
