import Track4.Proc

/-!
# Lifting Kraken proofs to the process

A proof about code that makes no system call is a Kraken `Eventually (step1 exe)` proof. Such a
proof holds for the process too, because `Sys` agrees with `Effects.All` everywhere except at
`syscall`, which `Effects.All` rejects. The operating system's part of the process is unchanged
along the way.
-/

namespace Track4

open Kraken in
/-- Effects all of whose outcomes satisfy `post` (in Kraken's sense, so with no system call)
satisfy `Sys`, for any operating-system state. -/
theorem sys_of_all {img : Image} {post : MachineState → Prop} {P : Proc → Prop} {os : OS}
    (h : ∀ m, post m → P ⟨m, os, none⟩) (e : Effects) : Kraken.Effects.All post e → Sys img P os e := by
  induction e with
  | done m => exact h m
  | undefined k ih => exact fun he v => ih v (he v)
  | require_read_access _ ok ih => exact ih ()
  | require_write_access _ ok ih => exact ih ()
  | require_exec_access _ ok ih => exact ih ()
  | _ => exact False.elim

/-- A Kraken proof that the code reaches `Q` without a system call lifts to the process, which
then continues as `hQ` says. -/
theorem lift {img : Image} {Q : MachineState → Prop} {P : Proc → Prop} {m : MachineState}
    {os : OS} (h : Eventually (step1 img.exe) Q m)
    (hQ : ∀ m', Q m' → Eventually (Proc.step img) P ⟨m', os, none⟩) :
    Eventually (Proc.step img) P ⟨m, os, none⟩ := by
  induction h with
  | done m hm => exact hQ m hm
  | step m mid ht _ ih =>
    refine .step _ (fun σ => σ.exit = none ∧ σ.os = os ∧ mid σ.m) ⟨rfl, ?_⟩ ?_
    · exact sys_of_all (fun m' hm' => ⟨rfl, rfl, hm'⟩) _ ht
    · rintro ⟨m', os', exit⟩ ⟨h1, h2, h3⟩
      cases h1; cases h2
      exact ih m' h3

end Track4
