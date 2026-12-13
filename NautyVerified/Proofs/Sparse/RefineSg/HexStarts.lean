import NautyVerified.Proofs.Sparse.RefineSg.Corr
import NautyVerified.Proofs.Sparse.RefineSg.HexBasic
import HexGraphIso.Nauty.Sparse.Window

/-!
# `CELLSTART` against the cell index

From a valid state, the model's `starts` writes, at every vertex, the cell start
HexGraphIso's index holds (`starts_rep`): `n` for a singleton, the start of its cell
otherwise. The invariant `Written k`: the vertices at positions below `k` are done.
-/

namespace NautyVerified.Sparse.RefineSg

open Hex.GraphIso.Nauty.Sparse (RefineSt perm_bound perm_injective)
open Hex.GraphIso.Nauty (IsCell)

variable {n : Nat}

/-- The vertices at positions below `k` hold their cell start. -/
def Written (t : RefineSt n) (cst : Nat → Int) (k : Nat) : Prop :=
  ∀ j < k, cst t.lab[j]! = (t.cellstart[t.lab[j]!]! : Int)

theorem Written.store {level : Nat} {t : RefineSt n} {cst : Nat → Int} {k : Nat} (hv : t.Valid level)
    (hw : Written t cst k) (hk : k < n) {x : Int} (hx : (t.cellstart[t.lab[k]!]! : Int) = x) :
    Written t (upd cst t.lab[k]! x) (k + 1) := by
  intro j hj
  by_cases he : j = k
  · subst he; rw [upd_same, hx]
  · rw [upd_ne _ _ (fun e => he (perm_injective hv.lab (by omega) hk e)), hw j (by omega)]

/-- The cell start of every vertex of the cell at `first`. -/
theorem starts_cell {level : Nat} {t : RefineSt n} (hv : t.Valid level) {first : Nat} (hf : first < n)
    (hstart : first = 0 ∨ t.ptn[first - 1]! ≤ level) {j : Nat} (h1 : first ≤ j)
    (h2 : j ≤ t.cellend[first]!) :
    t.cellstart[t.lab[j]!]! = if first < t.cellend[first]! then first else n := by
  obtain ⟨hcell, hle, hlt⟩ := hv.cell hf hstart
  rw [hv.index.starts_eq first _ hcell (by omega) hf j h1 (by omega)]
  by_cases h : first < t.cellend[first]!
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-- The run of one nontrivial cell from position `i`. -/
theorem startRun_rep {P : Par} {s : St} {level : Nat} {t : RefineSt n} (hv : t.Valid level)
    (hlev : P.level = (level : Int)) (hl : ∀ i < n, s.lab i = (t.lab[i]! : Int))
    (hp : ∀ i < n, s.ptn i = (t.ptn[i]! : Int)) {first : Nat} (hf : first < n)
    (hstart : first = 0 ∨ t.ptn[first - 1]! ≤ level) (hnt : first < t.cellend[first]!) :
    ∀ (k i : Nat) (cst : Nat → Int), first ≤ i → i ≤ t.cellend[first]! →
      t.cellend[first]! + 1 ≤ i + k → Written t cst i →
      (startRun P s.lab s.ptn first k i cst).1 = t.cellend[first]! + 1 ∧
        Written t (startRun P s.lab s.ptn first k i cst).2 (t.cellend[first]! + 1)
  | 0, i, cst, h1, h2, h3, hw => by omega
  | k + 1, i, cst, h1, h2, h3, hw => by
    obtain ⟨hcell, hle, hlt⟩ := hv.cell hf hstart
    have hin : i < n := by omega
    have hw' := hw.store hv hin (x := (first : Int)) (by rw [starts_cell hv hf hstart h1 h2, if_pos hnt])
    simp only [startRun]
    rw [hl i hin, Int.toNat_natCast, hp i hin, hlev]
    by_cases hi : i < t.cellend[first]!
    · have hgt : t.ptn[i]! > level := hcell.2.2.1 i h1 (by omega)
      rw [if_pos (by omega)]
      exact startRun_rep hv hlev hl hp hf hstart hnt k (i + 1) _ (by omega) (by omega) (by omega) hw'
    · have he : i = t.cellend[first]! := by omega
      have hend := hcell.2.2.2
      rw [show first + (t.cellend[first]! + 1 - first) - 1 = t.cellend[first]! by omega, ← he] at hend
      rw [if_neg (by omega)]
      exact ⟨by simp [he], by rw [← he]; exact hw'⟩

/-- The loop over the cells from the cell starting at `i`. -/
theorem starts_loop {P : Par} {s : St} {level : Nat} {t : RefineSt n} (hv : t.Valid level)
    (hn : P.n = n) (hlev : P.level = (level : Int)) (hl : ∀ i < n, s.lab i = (t.lab[i]! : Int))
    (hp : ∀ i < n, s.ptn i = (t.ptn[i]! : Int)) :
    ∀ (k i : Nat) (cst : Nat → Int), i ≤ n → (i = 0 ∨ t.ptn[i - 1]! ≤ level) → n ≤ i + k →
      Written t cst i → Written t (starts P s.lab s.ptn k i cst) n
  | 0, i, cst, h1, _, h3, hw => by
    have : i = n := by omega
    subst this; exact hw
  | k + 1, i, cst, h1, hstart, h3, hw => by
    simp only [starts]
    by_cases hin : i < n
    · rw [if_pos (by omega)]
      obtain ⟨hcell, hle, hlt⟩ := hv.cell hin hstart
      rw [hp i hin, hlev]
      by_cases hs : t.ptn[i]! ≤ level
      · rw [if_pos (by omega)]
        have he : t.cellend[i]! = i := by
          rcases Nat.lt_or_ge i t.cellend[i]! with h | h
          · have := hcell.2.2.1 i (Nat.le_refl _) (by omega); omega
          · omega
        have hw' := hw.store hv hin (x := (P.n : Int))
          (by rw [starts_cell hv hin hstart (Nat.le_refl _) (by omega), if_neg (by omega), hn])
        rw [hl i hin, Int.toNat_natCast]
        exact starts_loop hv hn hlev hl hp k (i + 1) _ (by omega) (.inr (by simpa using hs)) (by omega) hw'
      · rw [if_neg (by omega)]
        have hnt : i < t.cellend[i]! := by
          rcases Nat.lt_or_ge i t.cellend[i]! with h | h
          · exact h
          · have hend := hcell.2.2.2
            rw [show i + (t.cellend[i]! + 1 - i) - 1 = i by omega] at hend
            omega
        obtain ⟨r1, r2⟩ := startRun_rep hv hlev hl hp hin hstart hnt (P.n - i) i cst (Nat.le_refl _)
          (by omega) (by omega) hw
        rw [r1]
        have hend := hcell.2.2.2
        rw [show i + (t.cellend[i]! + 1 - i) - 1 = t.cellend[i]! by omega] at hend
        exact starts_loop hv hn hlev hl hp k _ _ (by omega) (.inr (by simpa using hend)) (by omega) r2
    · rw [if_neg (by omega)]
      have : i = n := by omega
      subst this; exact hw

/-- `CELLSTART` from a valid state holds its cell index. -/
theorem starts_rep {P : Par} {s : St} {level : Nat} {t : RefineSt n} (hv : t.Valid level)
    (hn : P.n = n) (hlev : P.level = (level : Int)) (hl : ∀ i < n, s.lab i = (t.lab[i]! : Int))
    (hp : ∀ i < n, s.ptn i = (t.ptn[i]! : Int)) (cst : Nat → Int) :
    ∀ v < n, starts P s.lab s.ptn P.n 0 cst v = (t.cellstart[v]! : Int) := by
  have hw := starts_loop hv hn hlev hl hp P.n 0 cst (Nat.zero_le _) (.inl rfl) (by omega)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  intro v hv'
  have hs : t.lab.size = n := by simpa using hv.lab.length_eq
  have hm : v ∈ t.lab.toList := hv.lab.mem_iff.mpr (List.mem_range.mpr hv')
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < n := by simpa [hs] using hj
  have he' : t.lab[j]! = v := by
    rw [getElem!_pos t.lab j (by omega)]; simpa using he
  rw [← he']
  exact hw j hj'

end NautyVerified.Sparse.RefineSg
