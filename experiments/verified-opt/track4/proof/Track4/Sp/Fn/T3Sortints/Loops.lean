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

/-- The bit loop of word `d - 1`, to `.Lsi_wn` (68). -/
theorem b_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (d : Nat) (Bv : Nat → Int) (Q : MachineState → Prop)
    (K : ∀ i xv s, i = (offs B (64 * (d - 1))).length → SX P base W B d i Bv xv s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 69⟩) :
    ∀ c i word xv s, SB P base W B d i c word Bv xv s → word ≠ 0#64 →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 60⟩ := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro i word xv s hs hnz
    have hl := Track3.Isautom.clz_toNat_lt hnz
    obtain ⟨hbc, -⟩ := bit_facts P hB hW hF hs.d1 hs.dw hs.c64 hs.hw hs.hi hnz
    refine b_store P hB base W hW B hF d i c word Bv xv s hs hnz Q ⟨fun s1 hs1 => ?_⟩
    refine b_shl P base W B d i c word Bv _ s1 hs1 Q ⟨fun s2 hs2 => ?_⟩
    refine b_next P base W B d i c word Bv _ s2 hs2 Q ⟨fun hz s3 hs3 => ?_⟩
      ⟨fun hi s3 hs3 => K _ _ s3 hi hs3⟩
    exact ih _ hbc _ _ _ s3 hs3 hz

/-- The word loop, from `.Lsi_w` with `d` to the return. -/
theorem w_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (B : Nat → BitVec 64)
    (hF : Final P base W B) (Bv : Nat → Int) (Q : MachineState → Prop)
    (K : ∀ st, Done P st → Q st) :
    ∀ d i xv s, SX P base W B d i Bv xv s → i = (offs B (64 * d)).length →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 53⟩ := by
  intro d
  induction d with
  | zero => intro i xv s hs _; have := hs.d1; omega
  | succ d ih =>
    intro i xv s hs hi
    have h68 : ∀ i' xv' s', i' = (offs B (64 * (d + 1 - 1))).length →
        SX P base W B (d + 1) i' Bv xv' s' →
        Eventually (step1 siProg.toExecutable) Q ⟨s', siProg.toExecutable.addrOf 69⟩ := by
      intro i' xv' s' hi' hs'
      refine wn_step P hB base W hW B hF (d + 1) i' Bv xv' s' hs' hi' Q
        ⟨fun hd s'' hs'' => ih _ _ s'' hs'' (by simpa using hi')⟩ ⟨K⟩
    refine w_load P base W hW B (d + 1) i Bv xv s hs hi Q ⟨fun hz s' hs' => ?_⟩
      ⟨fun hz s' hs' => b_loop P hB base W hW B hF (d + 1) Bv Q h68 64 i _ xv s' hs' hz⟩
    refine h68 i xv s' ?_ hs'
    rw [hi, show d + 1 - 1 = d by omega, offs_zero_word B d (by simpa using hz)]

end
end Track3.SpSortints
