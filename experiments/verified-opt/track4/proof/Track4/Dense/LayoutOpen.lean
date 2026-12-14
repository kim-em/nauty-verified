import Track4.Dense.Layout

/-!
# Transfer from a chunk that is not closed (route M prototype)

* `Eventually.sim`: a run of `e₁` is a run of `e₂` when every step of `e₁` is a step of `e₂`
  or a stutter.
* `Embeds p q`: `p`'s labels are `q`'s, and at every address of `p` the directives of `q` are a
  zero-size prefix followed by `p`'s. Transitive; holds for both halves of an append and for every
  chunk of a `catAll` (`embeds_chunk`).
* `eventually_chunk_own`: `eventually_chunk` that needs only the chunk itself to be closed.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

/-- A run of `e₁` is a run of `e₂` when each step of `e₁` is a step of `e₂` or keeps the state. -/
theorem Eventually.sim {e₁ e₂ : Executable} {post : MachineState → Prop}
    (hsim : ∀ s P, step1 e₁ s P → step1 e₂ s P ∨ P s) {init : MachineState}
    (h : Eventually (step1 e₁) post init) : Eventually (step1 e₂) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    rcases hsim s mid hstep with h2 | hs
    · exact .step s mid h2 ih
    · exact ih s hs

/-- `p` sits inside `q`: same labels, and at each address of `p` the same directives up to a
zero-size prefix. -/
structure Embeds (p : Program) [Layout p] (q : Program) [Layout q] : Prop where
  labels : p.toExecutable.labels ⊆ q.toExecutable.labels
  dirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
    Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
      (p.toExecutable.directivesAtAddress pc)
  contains : ∀ pc, Kraken.Program.ContainsAddr p pc → Kraken.Program.ContainsAddr q pc

theorem zeroSizePrefix_trans {D : Type} {a b c : List (Kraken.Sized D)}
    (h₁ : Kraken.ZeroSizePrefix a b) (h₂ : Kraken.ZeroSizePrefix b c) :
    Kraken.ZeroSizePrefix a c := by
  obtain ⟨p₁, rfl, hz₁⟩ := h₁
  obtain ⟨p₂, rfl, hz₂⟩ := h₂
  refine ⟨p₁ ++ p₂, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h | h
  · exact hz₁ x h
  · exact hz₂ x h

theorem Embeds.trans {p q r : Program} [Layout p] [Layout q] [Layout r]
    (h₁ : Embeds p q) (h₂ : Embeds q r) : Embeds p r where
  labels := fun l a ha => h₂.labels l a (h₁.labels l a ha)
  dirs := fun pc hpc => zeroSizePrefix_trans (h₂.dirs pc (h₁.contains pc hpc)) (h₁.dirs pc hpc)
  contains := fun pc hpc => h₂.contains pc (h₁.contains pc hpc)

theorem size_take_sum (p₁ p₂ : Program) [l : Layout (p₁ ++ p₂)] :
    Kraken.Program.size p₁ (layout := l.take p₁) = (p₁.mapIdx fun i _ => l.size i).sum := by
  unfold Kraken.Program.size
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.getElem_mapIdx]
  exact Kraken.Layout.size_take p₁ (by simpa using h₁)

theorem Embeds.take (p₁ p₂ : Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Embeds p₁ (l.take p₁).toLayout (p₁ ++ p₂) l.toLayout :=
  letI := l.toLayout.take p₁
  { labels := Kraken.labels_append_left_subset p₁ p₂
    dirs := fun pc hpc => ⟨[], by
      rw [Kraken.Program.directivesAtAddress_append_left p₁ p₂ pc hpc]; rfl, by simp⟩
    contains := fun pc ⟨off, hoff, hpc⟩ => ⟨off, by
      rw [Kraken.Program.size_append]; omega, hpc⟩ }

theorem Embeds.drop (p₁ p₂ : Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    @Embeds p₂ (l.drop p₁).toLayout (p₁ ++ p₂) l.toLayout :=
  letI := l.toLayout.drop p₁
  { labels := Kraken.labels_append_right_subset p₁ p₂
    dirs := Kraken.Program.directivesAtAddress_append_right p₁ p₂
    contains := fun pc ⟨off, hoff, hpc⟩ => by
      refine ⟨(p₁.mapIdx fun i _ => l.toLayout.size i).sum + off, ?_, ?_⟩
      · rw [Kraken.Program.size_append, size_take_sum]; omega
      · rw [hpc]
        show l.start + Int64.ofNat _ + Int64.ofNat off = _
        rw [Int64.ofNat_add, Int64.add_assoc] }

/-- The `i`-th chunk of `catAll cs`, under the layout it induces, sits inside the whole. -/
theorem embeds_chunk : (cs : List Program) → (l : WellFormedLayout (catAll cs)) → (i : Nat) →
    (h : i < cs.length) →
    @Embeds cs[i] (chunkWF cs l i h).toLayout (catAll cs) l.toLayout
  | [_], l, 0, _ => @Embeds.mk _ l.toLayout _ l.toLayout (fun _ _ h => h)
      (fun _ _ => ⟨[], rfl, by simp⟩) (fun _ h => h)
  | a :: b :: rest, l, 0, _ => @Embeds.take a (catAll (b :: rest)) l
  | a :: b :: rest, l, i + 1, h =>
    @Embeds.trans _ _ _ (chunkWF (b :: rest) (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l) i
        (by simp at h ⊢; omega)).toLayout
      (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l).toLayout l.toLayout
      (embeds_chunk (b :: rest) (@WellFormedLayout.drop _ _ a (catAll (b :: rest)) l) i
        (by simp at h ⊢; omega)) (@Embeds.drop a (catAll (b :: rest)) l)
  | [_], _, _ + 1, h => absurd h (by simp)

/-- `eventually_chunk` needing only the chunk itself to be closed. -/
theorem eventually_chunk_own (cs : List Program) (l : WellFormedLayout (catAll cs)) (i : Nat)
    (h : i < cs.length) (hc : Closed cs[i]) (post : MachineState → Prop) (init : MachineState)
    (hev : @Eventually _ (step1 (@Kraken.Program.toExecutable _ _ cs[i] (chunkWF cs l i h).toLayout))
      post init) :
    Eventually (step1 (@Kraken.Program.toExecutable _ _ (catAll cs) l.toLayout)) post init :=
  have he := embeds_chunk cs l i h
  @Eventually.mono_of_zeroSizePrefix cs[i] (catAll cs) (chunkWF cs l i h).toLayout l.toLayout
    (@Embeds.labels _ (chunkWF cs l i h).toLayout _ l.toLayout he) hc
    (@Embeds.dirs _ (chunkWF cs l i h).toLayout _ l.toLayout he) post init hev

end Track4.Dense
