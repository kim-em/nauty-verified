import Track4.Sp.Fn.T3Sortints.So
import Track4.Sp.Fn.T3Sortints.Loops

/-!
# `t3s_sortints`: the set loop by induction, and the whole body (any layout)

* `s_loop`: from `.Lsi_s` (38) with `SS i`, to `SOld` at 73 or the extraction's `SX W n` at 53.
* `t3s_body`: from the entry, `Done P` or `Old P` at the fallback target `addrOf 75 + -23207`.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (CellsAt cell cellAddr arrInt)

theorem base_of_ok (P : Par) (hok : P.Ok) : Base P :=
  ⟨hok.hb, hok.hl, fun q hq => hok.hx (P.start + q) (by omega) (by omega), hok.hp4, hok.hp,
    hok.rdi, hok.rsi⟩

theorem xs_in (P : Par) {base W : Nat} (hW : Win P base W) :
    ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
  intro v hv
  simp only [xs, List.mem_map, List.mem_range] at hv
  obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq

theorem xs_length (P : Par) : (xs P).length = P.len := by simp [xs]

section
variable [WellFormedLayout siProg]

/-- The set loop, from any round to its exits. -/
theorem s_loop (P : Par) (hB : Base P) (base W : Nat) (hW : Win P base W) (Q : MachineState → Prop)
    (K0 : ∀ s, SOld P s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 73⟩)
    (K2 : ∀ B Bv s, Final P base W B → SX P base W B W P.len Bv (arrInt P.X) s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 53⟩) :
    ∀ k i B Bv s, P.len - i = k → SS P base W B i Bv s →
      Eventually (step1 siProg.toExecutable) Q ⟨s, siProg.toExecutable.addrOf 38⟩ := by
  intro k
  induction k with
  | zero => intro i B Bv s hk hs; have := hs.il; omega
  | succ k ih =>
    intro i B Bv s hk hs
    refine s_load P hB base W hW B i Bv s hs Q ⟨fun s1 hs1 => ?_⟩
    refine s_lea P base W B i Bv s1 hs1 Q ⟨fun s2 hs2 => ?_⟩
    refine s_test P hB base W hW B i Bv s2 hs2 Q ⟨fun s' h => K0 s' h⟩ ⟨fun hbit s3 hs3 => ?_⟩
    exact s_or P hB base W hW B i Bv s3 hs3 hbit Q
      ⟨fun _ s4 hs4 => ih _ _ _ s4 (by omega) hs4⟩
      ⟨fun _ hF s4 hs4 => K2 _ _ s4 hF hs4⟩

/-- The whole body of `t3s_sortints`. -/
theorem t3s_body (P : Par) (hok : P.Ok) :
    Eventually (step1 siProg.toExecutable)
      (fun st => Done P st ∨ Old P (siProg.toExecutable.addrOf 75 + -23207) st)
      ⟨P.t, siProg.toExecutable.addrOf 0⟩ := by
  by_cases h1 : P.len ≤ 1
  · exact small1_spec P hok h1 _
  by_cases h2 : P.len = 2
  · exact small2_spec P hok h2 _
  have hl : 3 ≤ P.len := by omega
  have hB := base_of_ok P hok
  refine big_entry P hok hl _ ⟨fun s hs => ?_⟩
  refine mm_loop P hB _ (fun lo hi s' hs' => ?_) (P.len - 1) 1 _ _ s rfl (by omega) hs
  refine win_spec P hB hl lo hi s' hs' _
    ⟨fun s'' h => old_spec P s'' h _ ⟨fun st h => Or.inr h⟩⟩ ⟨fun hW Bv s'' hs'' => ?_⟩
  refine z_loop P hB _ _ hW _ (fun Bv0 s0 hs0 => ?_) _ 0 Bv s'' rfl hs''
  refine s_loop P hB _ _ hW _ (fun s5 h => old_spec P s5 h _ ⟨fun st h => Or.inr h⟩)
    (fun B Bv1 s5 hF hs5 => ?_) _ 0 _ _ s0 rfl hs0
  refine w_loop P hB _ _ hW B hF Bv1 _ (fun st h => Or.inl h) _ _ _ s5 hs5 ?_
  rw [offs_length (xs P) _ _ B hF.nd (xs_in P hW) hF.rep, xs_length]

end
end Track3.SpSortints
