import NautyVerified.Proofs.RefineCore.Scan

/-!
# The model's cell scan, step by step

`refine_core`'s entry walk is the model's cell scan `RefineCore.scan`, cell by cell. The
walk's invariant (`ScanAt R cnt prev p`) says that the whole scan's result `R` is the scan
from position `p` with `count = cnt`, last listed cell `prev`, and `posp` holding the ends of
the cells below `p` (`pospCF`) over the entry's `posp`. `scanAt_skip` and `scanAt_link` are
the walk's two cases, `scanAt_done` its end. `entryLoop` is the state `RefineCore.run` hands
to the main loop (`run_eq`).
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd PospI cvOf cvOf_upd)
open NautyVerified.Proofs.Refine.CellList (SpliceInv ListOk Start IsEnd isEnd_cellEnd)

/-- `posp` after the walk passed the cells below `q`: each start's end, else `p0`'s entry. -/
def pospCF (ptn : Array Nat) (level : Nat) (p0 : Nat → Int) (q : Nat) : Nat → Int :=
  fun j => if j < q ∧ (j = 0 ∨ ptn[j - 1]! ≤ level) then (cellEnd ptn level j : Int) else p0 j

theorem pospCF_zero (ptn : Array Nat) (level : Nat) (p0 : Nat → Int) :
    pospCF ptn level p0 0 = p0 := by
  funext j; simp [pospCF]

theorem pospCF_step {ptn : Array Nat} {level n c : Nat} (p0 : Nat → Int) (hs : ptn.size = n)
    (hlast : ptn[n - 1]! ≤ level) (hc : c < n) (hst : Start ptn level c) :
    upd (pospCF ptn level p0 c) c (cellEnd ptn level c) =
      pospCF ptn level p0 (cellEnd ptn level c + 1) := by
  have hce := isEnd_cellEnd hs hlast hc
  have hle := hce.le
  funext j
  simp only [pospCF, upd]
  by_cases hjc : j = c
  · subst hjc
    rw [if_pos rfl, if_pos ⟨by omega, hst⟩]
  · rw [if_neg hjc]
    by_cases hlt : j < c
    · by_cases hs' : Start ptn level j
      · rw [if_pos ⟨hlt, hs'⟩, if_pos ⟨by omega, hs'⟩]
      · rw [if_neg (fun h => hs' h.2), if_neg (fun h => hs' h.2)]
    · rw [if_neg (fun h => hlt h.1)]
      by_cases hje : j < cellEnd ptn level c + 1
      · rw [if_neg]
        rintro ⟨-, h0 | h0⟩
        · omega
        · have := hce.run (j - 1) (by omega) (by omega); omega
      · rw [if_neg (fun h => hje h.1)]

/-- The walk at position `p`: the whole scan's result `R` is the scan from `p`. -/
def ScanAt (P : Par) (f : Nat → Int) (ptn : Array Nat) (level : Nat) (p0 : Nat → Int)
    (R : Option ((Nat → Int) × (Nat → Int))) (cnt : Nat → Int) (prev p : Nat) : Prop :=
  ∃ k, P.n ≤ p + k ∧ R = scan P f k p prev cnt (pospCF ptn level p0 p)

section
variable {level : Nat} {P : Par} {f : Nat → Int} {ptn : Array Nat} {p0 : Nat → Int}
  {R : Option ((Nat → Int) × (Nat → Int))}

theorem scanAt_init (c0 : Nat → Int) :
    ScanAt P f ptn level p0 (scan P f P.n 0 0 c0 p0) c0 0 0 :=
  ⟨P.n, by omega, by rw [pospCF_zero]⟩

theorem scanAt_done {cnt : Nat → Int} {prev : Nat} (h : ScanAt P f ptn level p0 R cnt prev P.n) :
    R = some (cnt, pospCF ptn level p0 P.n) := by
  obtain ⟨k, -, rfl⟩ := h
  cases k <;> simp [scan]

theorem cellEnd_model (hl : P.level = (level : Int)) (hs : ptn.size = P.n)
    (hf : ∀ i < P.n, f i = (ptn[i]! : Int)) {c : Nat} (hc : c < P.n) :
    RefineCells.cellEnd f P.level (P.n - c) c = cellEnd ptn level c := by
  rw [hl, ← hs]
  exact RefineCells.cellEnd_eq f ptn level c (fun j _ hj => hf j (by omega)) _ c
    (Nat.le_refl _) (by omega)

theorem scanAt_skip (hl : P.level = (level : Int)) (hs : ptn.size = P.n)
    (hlast : ptn[P.n - 1]! ≤ level) (hf : ∀ i < P.n, f i = (ptn[i]! : Int))
    {cnt : Nat → Int} {prev p : Nat} (h : ScanAt P f ptn level p0 R cnt prev p) (hp : p < P.n)
    (hst : Start ptn level p)
    (hno : p = cellEnd ptn level p ∨ p = 0) :
    ScanAt P f ptn level p0 R cnt prev (cellEnd ptn level p + 1) := by
  obtain ⟨k, hk, rfl⟩ := h
  have hce := isEnd_cellEnd hs hlast hp
  have hle := hce.le
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨k, by omega, ?_⟩
  rw [scan, if_pos hp]
  dsimp only
  rw [cellEnd_model hl hs hf hp, if_neg (by omega), pospCF_step p0 hs hlast hp hst]

theorem scanAt_link (hl : P.level = (level : Int)) (hs : ptn.size = P.n)
    (hlast : ptn[P.n - 1]! ≤ level) (hf : ∀ i < P.n, f i = (ptn[i]! : Int))
    {cnt : Nat → Int} {prev p : Nat} (h : ScanAt P f ptn level p0 R cnt prev p) (hp : p < P.n)
    (hst : Start ptn level p)
    (h1 : p ≠ cellEnd ptn level p) (h2 : p ≠ 0) :
    ScanAt P f ptn level p0 R (upd (upd cnt p P.n) prev p) p (cellEnd ptn level p + 1) := by
  obtain ⟨k, hk, rfl⟩ := h
  have hce := isEnd_cellEnd hs hlast hp
  have hle := hce.le
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨k, by omega, ?_⟩
  rw [scan, if_pos hp]
  dsimp only
  rw [cellEnd_model hl hs hf hp, if_pos ⟨h1, h2⟩, pospCF_step p0 hs hlast hp hst]

end

/-- The state `run` hands to the main loop: the init loop, the cell scan, `longcode`,
`hint` and `maxpos`. -/
def entryLoop (P : Par) (s : St) : Option St :=
  match scan P (init P s).ptn P.n 0 0 (init P s).count (init P s).posp with
  | none => none
  | some (count, posp) =>
    some { init P s with count, posp, longcode := (init P s).numcells.toNat, hint := 0,
                         maxpos := 0 }

theorem run_eq {P : Par} {s : St} (h : Dom P s) :
    run P s = (entryLoop P s).bind fun s₀ => (loop P (4 * P.n + 8) s₀).bind fun (s' : St) =>
      if s'.numcells < 0 then none else
      some (((RefineCells.mash s'.longcode s'.numcells.toNat % 32767 : Nat) : Int),
        { s' with longcode := RefineCells.mash s'.longcode s'.numcells.toNat }) := by
  unfold run entryLoop
  rw [if_pos h]
  dsimp only
  generalize scan P (init P s).ptn P.n 0 0 (init P s).count (init P s).posp = r
  rcases r with _ | ⟨c, p⟩
  · rfl
  · dsimp only [Option.bind]
    generalize loop P _ _ = r2
    cases r2 <;> rfl

end NautyVerified.RefineCore
