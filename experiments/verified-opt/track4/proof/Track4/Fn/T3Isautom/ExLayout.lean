import Track4.Fn.T3Isautom.Prog
import Track4.Fn.T3Isautom.ExProg
import Track4.Dense.Chunks
import Track4.Fn.KStep
import Kraken.Tactics

/-!
# `t3_isautom` (chunk058) and `t3_iaex` (chunk080) in the dense image (EW3/EW4)

`chunk058` is `jmp t3_iaex` followed by the old body `iaProg` (`.Lia_orig`, `chunk058_split`);
`LB` is the layout of `iaProg` that the dense image induces (the `drop` of chunk058's), and
`liftB` transfers a run of it. `chunk080` is `iaexProg` (`L80`, `lift80`, `xA k`). The jumps:
`jmp_iaex` (chunk058's `jmp rel32` to `xA 0`) and `jmp_orig` (`xA 16`'s `jmp rel32` back to
`LB`'s directive 0).
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64
open Track4.Dense (denseProg chunk058 chunk058_layout chunk058_eventually' chunk080 chunk080_layout
  chunk080_eventually' Closed)

set_option maxRecDepth 100000

theorem exe_castI {p q : Program} (h : q = p) (L : WellFormedLayout q) :
    (letI : WellFormedLayout p := h ▸ L; p.toExecutable) = (letI := L; q.toExecutable) := by
  subst h; rfl

theorem chunk058_split : chunk058 = chunk058.take 1 ++ iaProg := by decide

noncomputable def L58 : WellFormedLayout (chunk058.take 1 ++ iaProg) :=
  chunk058_split ▸ chunk058_layout

/-- `iaProg` (the old body) at `0x40a445`, as the dense image places it. -/
noncomputable def LB : WellFormedLayout iaProg :=
  @WellFormedLayout.drop _ _ (chunk058.take 1) iaProg L58

theorem iaProg_closed : Closed iaProg := Track4.Dense.Closed.of_check (by decide +kernel)

theorem liftB {post : MachineState → Prop} {init : MachineState}
    (h : letI := LB; Eventually (step1 iaProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init := by
  have h2 := @Eventually.append_right (chunk058.take 1) iaProg L58 iaProg_closed post init h
  apply chunk058_eventually'
  rw [L58, exe_castI chunk058_split chunk058_layout] at h2
  exact h2

theorem chunk080_eq : chunk080 = iaexProg := by decide

/-- `iaexProg` placed as chunk080. -/
noncomputable def L80 : WellFormedLayout iaexProg := chunk080_eq ▸ chunk080_layout

/-- Directive `k` of `t3_iaex`. -/
noncomputable abbrev xA [WellFormedLayout iaexProg] (k : Nat) : Int64 :=
  iaexProg.toExecutable.addrOf k

theorem exe80 :
    (letI := L80; iaexProg.toExecutable) = (letI := chunk080_layout; chunk080.toExecutable) :=
  exe_castI chunk080_eq chunk080_layout

theorem lift80 {post : MachineState → Prop} {init : MachineState}
    (h : letI := L80; Eventually (step1 iaexProg.toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  chunk080_eventually' (by rw [exe80] at h; exact h)

theorem a80 (k : Nat) : (@xA L80 k) = (letI := chunk080_layout; chunk080.toExecutable.addrOf k) := by
  show (letI := L80; iaexProg.toExecutable).addrOf k = _; rw [exe80]

set_option maxHeartbeats 0

theorem xA0 : @xA L80 0 = Int64.ofInt 0x40b4c0 := by
  rw [a80]; letI := chunk080_layout; decide +kernel

theorem lb0 : (letI := LB; iaProg.toExecutable.addrOf 0) = Int64.ofInt 0x40a445 := by
  decide +kernel

theorem jmp_iaex : (letI := chunk058_layout; chunk058.toExecutable.addrOf 1) + 4219 = @xA L80 0 := by
  rw [xA0]; letI := chunk058_layout; decide +kernel

theorem jmp_orig : @xA L80 17 + -4264 = (letI := LB; iaProg.toExecutable.addrOf 0) := by
  rw [lb0, a80]; letI := chunk080_layout; decide +kernel

end Track3.Isautom
