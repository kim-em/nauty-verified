import Std.Tactic.Do
import Std.WP

namespace NautyVerified.Build.AllocationVC

open Std.WP Lean Parser.Tactic

private theorem okSpec {ε α : Type} (x : α) (post : α → Prop) (onError : ε → Prop) :
    Triple (Except.ok (ε := ε) x) (post x) post onError := ⟨fun h => h⟩

/-- Let a recursive continuation return its own result, including an error. -/
theorem resultSpec {ε α : Type} (x : Except ε α) :
    Triple x True (fun a => .ok a = x) (fun e => .error e = x) := by
  constructor
  cases x <;> exact fun _ => rfl

private theorem eq_of_wp {ε α : Type} (prog expected : Except ε α)
    (h : wp prog (fun v => .ok v = expected) (fun e => .error e = expected)) : prog = expected :=
  Except.of_eq_wp rfl (fun r => r = expected) h

/-- Prove an equality of `Except` computations from local equations or specifications.
With `open scoped Std.WP`, give the definitions to expose and the checkpoints in any
order. Unknown calls become proof obligations, so `finish` can discard unreachable
branches using the context. Reachable calls still need evidence. -/
macro "allocation_run" "[" facts:simpLemma,* "]" : tactic => do
  let args : Syntax.TSepArray [``simpStar, ``simpErase, ``simpLemma] "," := ⟨facts.elemsAndSeps⟩
  `(tactic| (apply eq_of_wp
             set_option experimental.vcgen true in
               vcgen (errorOnMissingSpec := false) [okSpec, $args,*] with finish))

end NautyVerified.Build.AllocationVC
