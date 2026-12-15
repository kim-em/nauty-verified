import Track4.Sp.Fn.T3Sortints.Ewn

/-!
# `t3s_sortints`: the loops (min/max, zero, extraction) by induction (any layout)
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr arrInt)

section
variable [WellFormedLayout siProg]

/-- The min/max loop, from any round to its exit at 25. -/
theorem mm_loop (P : Par) (hB : Base P) (Q : MachineState → Prop)
    (K : ∀ lo hi s, SM P P.len lo hi s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 25⟩) :
    ∀ k i lo hi s, P.len - i = k → i < P.len → SM P i lo hi s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 16⟩ := by
  intro k
  induction k with
  | zero => intro i lo hi s hk hi' _; omega
  | succ k ih =>
    intro i lo hi s hk hil hs
    refine mm_step P hB i lo hi s hs hil Q ⟨fun h s' hs' => ih _ _ _ s' (by omega) h hs'⟩
      ⟨fun h s' hs' => ?_⟩
    have : i + 1 = P.len := by have := hs.il; omega
    rw [this] at hs'
    exact K _ _ s' hs'

/-- The zero loop, to the set loop's entry at 38. -/
theorem z_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (Q : MachineState → Prop)
    (K : ∀ Bv s, SS P base W (fun _ => 0#64) 0 Bv s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 38⟩) :
    ∀ k c Bv s, W - c = k → SZ P base W c Bv s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 32⟩ := by
  intro k
  induction k with
  | zero => intro c Bv s hk hs; have := hs.cw; omega
  | succ k ih =>
    intro c Bv s hk hs
    exact z_step P hB base W c hW Bv s hs Q
      ⟨fun h s' hs' => ih _ _ s' (by omega) hs'⟩ ⟨fun Bv' s' hs' => K Bv' s' hs'⟩

/-- The bit loop of word `d`, to `.Lsi_wn` (70). -/
theorem b_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d : Nat) (Bv : Nat → Int) (Q : MachineState → Prop)
    (K : ∀ i xv s, i = (offs B (64 * (d + 1))).length → SX P base W B d i Bv xv s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 70⟩) :
    ∀ k c i word xv s, 64 - c = k → SB P base W B d i c word Bv xv s → word ≠ 0#64 →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 60⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c i word xv s hk hs hnz
    obtain ⟨b, hL⟩ := lb_of_ne hnz
    obtain ⟨hcb, -⟩ := bit_step B d c b word hs.hw hL.b64 hL.set hL.low
    have hb := hL.b64
    refine b_pre P base W B d i c word b hL Bv xv s hs Q ⟨fun s1 hs1 => ?_⟩
    refine b_post P hB base W hW B hF d i c word b Bv xv s1 hs1 Q ⟨fun hz s2 hs2 => ?_⟩
      ⟨fun hi s2 hs2 => K _ _ s2 hi hs2⟩
    exact ih (64 - (b + 1)) (by omega) (b + 1) _ _ _ s2 rfl hs2 hz

/-- The word loop, from `.Lsi_w` with `d` to the return. -/
theorem w_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (Bv : Nat → Int) (Q : MachineState → Prop)
    (K : ∀ st, Done P st → Q st) :
    ∀ k d i xv s, W - d = k → SX P base W B d i Bv xv s → i = (offs B (64 * d)).length →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 56⟩ := by
  intro k
  induction k with
  | zero => intro d i xv s hk hs _; have := hs.dw; omega
  | succ k ih =>
    intro d i xv s hk hs hi
    have h70 : ∀ i' xv' s', i' = (offs B (64 * (d + 1))).length →
        SX P base W B d i' Bv xv' s' →
        Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 70⟩ := by
      intro i' xv' s' hi' hs'
      exact wn_step P hB base W hW B hF d i' Bv xv' s' hs' hi' Q
        ⟨fun _ s'' hs'' => ih (d + 1) i' xv' s'' (by omega) hs'' hi'⟩ ⟨K⟩
    refine w_load P base W hW B d i Bv xv s hs hi Q ⟨fun hz s' hs' => ?_⟩
      ⟨fun hz s' hs' => b_loop P hB base W hW B hF d Bv Q h70 _ 0 i _ xv s' rfl hs' hz⟩
    refine h70 i xv s' ?_ hs'
    rw [hi, offs_zero_word B d hz]

end
end Track3.SpSortints
