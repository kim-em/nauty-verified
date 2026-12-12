import Track4.Proc

/-!
# Executing a `syscall` instruction in the process

`eventually_syscall`: at a `syscall` instruction, the process continues as `Syscall` says, with
`rcx` holding the address of the next instruction and `r11` anything.
-/

namespace Track4

open Kraken (WellFormedLayout)

theorem Syscall.mono {img : Image} {os : OS} {s : MachineData} {R R' : OS → MachineData → Prop}
    {E E' : Nat → Prop} (hR : ∀ os s, R os s → R' os s) (hE : ∀ c, E c → E' c) :
    Syscall img os s R E → Syscall img os s R' E' := by
  unfold Syscall
  dsimp only
  split <;> intro h
  · exact ⟨h.1, h.2.1, fun n hn => hR _ _ (h.2.2 n hn)⟩
  · obtain ⟨h1, bs, h2, h3⟩ := h
    exact ⟨h1, bs, h2, fun n hn => hR _ _ (h3 n hn)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, fun a ha => hR _ _ (h7 a ha)⟩
  · exact hE _ h
  · exact hE _ h
  · exact h

theorem eventually_syscall {img : Image} {p : Program} [l : WellFormedLayout p]
    (hexe : img.exe = p.toExecutable) {k : Nat} {aw ow : Width}
    (hd : p[k]? = some (.instr (.regular aw ow .syscall))) {os : OS} {s : MachineData}
    {P : Proc → Prop}
    (h : ∀ r11 : BitVec 64,
      let rcx := (p.toExecutable.addrOf (k + 1)).toBitVec
      let s' := { s with regs := (s.regs.set64 .rcx rcx).set64 .r11 r11 }
      Syscall img os s'
        (fun os' s'' => Eventually (Proc.step img) P ⟨⟨s'', p.toExecutable.addrOf (k + 1)⟩, os', none⟩)
        (fun c => P ⟨⟨s', 0⟩, os, some c⟩)) :
    Eventually (Proc.step img) P ⟨⟨s, p.toExecutable.addrOf k⟩, os, none⟩ := by
  have hc : p.toExecutable.program[k]? = some {directive := .instr (.regular aw ow .syscall), size := l.size k} := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  have hz : 0 < l.size k := by
    have := l.instrSize_pos k
    simp only [Kraken.Layout.size, hd]; exact this
  refine .step _ (Eventually (Proc.step img) P) ⟨rfl, ?_⟩ fun _ h => h
  rw [hexe]
  unfold Executable.step
  dsimp only
  letI : Kraken.Labels := p.toExecutable.labels
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix
    (Kraken.Program.directivesAtAddress_addrOf p hd hz)]
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp, Sys, ← hsucc]
  intro r11
  refine Syscall.mono (fun os' s'' hs => ?_) (fun c hc => .done _ hc) (h r11)
  simpa [Sys, Directives.interp, Int64.add_zero] using hs

end Track4
