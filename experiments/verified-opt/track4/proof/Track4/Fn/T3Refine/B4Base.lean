import Track4.Fn.T3Refine.NcSplitGrp
import Track4.Fn.T3Refine.NcSplitEntry
import Track4.Fn.T3Refine.NcPlace
import Track4.Fn.T3Refine.NcCountBlocks
import Track4.Fn.T3Refine.Rb4Prog
import Track4.Fn.T3Refine.B4Pure

/-!
# DQ-B4 (`t3_rb4`): directive addresses

`b4A k`: directive `k` of `t3rb4Prog` under any layout (the dense image's is `L86`, B4Layout).
Directives: 0 entry (`bmax - bmin > 3` or `n > 65535`: to 119 `.Lb4_old`), 6 tally setup,
8 `.Lb4_tally`, 18, 19 `.Lb4_bk`, 27 (pack `bmin` into `r11`), 30 `.Lb4_groups`, 31 `.Lb4_grp`
(head, 32-bit compare), 77 `.Lb4_grouped`, 83 `.Lb4_pk`, 90, 92 `.Lb4_place`, 107, 109 `.Lb4_wb`,
117 `rsi = workperm`, 118 `jmp .Ln_placed`, 119 `.Lb4_old` (`rax = bmin; jmp .Ln_zero`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)

/-- Directive `k` of `t3_rb4`. -/
noncomputable abbrev b4A [WellFormedLayout t3rb4Prog] (k : Nat) : Int64 :=
  t3rb4Prog.toExecutable.addrOf k

end Track3.Refine
