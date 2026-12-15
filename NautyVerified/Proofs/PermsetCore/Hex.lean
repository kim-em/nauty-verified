import NautyVerified.Proofs.PermsetCore.Model
import NautyVerified.Proofs.Permset.Word
import NautyVerified.Proofs.RefineCells.Hex
import NautyVerified.Proofs.IsautomCore.Hex

/-!
# The model computes HexGraphIso's `permset`

`run_hex`: on `set1` words representing `s : VSet n` and `perm` mapping `[0, n)` into
itself, the model `PermsetCore.run` returns `set2` words representing `s.permset perm`.
Loop by loop (`Permset.Covers acc s perm D`: `acc` holds the images of the members `u` of `s`
with `D u`): `bits_hex` (the bit loop of word `w` from the bits `x` still set adds the images
of those members; it never runs out of fuel, since each step clears a later bit) and
`words_hex` (the words from `w`).
-/

namespace NautyVerified.PermsetCore

open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCells (addElt)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)
open NautyVerified.Proofs.Permset (Covers covers_image)
open NautyVerified.IsautomCore (bitmask getMsbD_bitmask eq_zero_of)

/-- The members handled before the bits `x` of word `w`: those of earlier words, and those
of word `w` whose bit is clear in `x`. -/
def Done (w : Nat) (x : BitVec 64) (u : Nat) : Prop :=
  u < 64 * w ∨ (u / 64 = w ∧ x.getMsbD (u % 64) = false)

/-- The inputs: `set1` represents `s`, `perm` is the array `perm` below `n`. -/
structure Inputs {n : Nat} (P : Par) (s : VSet n) (perm : Array Nat) : Prop where
  n_eq : P.n = n
  rep : SetRep P.set1 P.m s
  perm_eq : ∀ u < n, P.perm u = perm[u]!
  perm_lt : ∀ u < n, perm[u]! < n

theorem bits_hex {n : Nat} {P : Par} {s : VSet n} {perm : Array Nat} (h : Inputs P s perm)
    (w : Nat) (hw : w < P.m) : ∀ k (x : BitVec 64) (sw : Nat → BitVec 64) (acc : VSet n),
    (∀ j < 64 - k, x.getMsbD j = false) →
    (∀ b < 64, x.getMsbD b = true → s.mem (64 * w + b) = true) →
    SetRep sw P.m acc → Covers acc s perm (Done w x) →
    ∃ sw' acc', bits P w k x sw = some sw' ∧ SetRep sw' P.m acc' ∧
      Covers acc' s perm (· < 64 * (w + 1))
  | k, x, sw, acc, hk, hsub, hrep, hcov => by
    by_cases hx : x = 0#64
    · subst hx
      refine ⟨sw, acc, by cases k <;> simp [bits], hrep, hcov.congr fun u _ => ?_⟩
      simp only [Done, BitVec.getMsbD_zero, and_true]
      omega
    · cases k with
      | zero => exact absurd (eq_zero_of fun j hj => hk j (by omega)) hx
      | succ k =>
      obtain ⟨hb, hxb, hlt⟩ := clzOf_spec hx
      have hbk : 64 - (k + 1) ≤ clzOf x := by
        refine Nat.le_of_not_lt fun hc => ?_
        rw [hk _ hc] at hxb
        cases hxb
      have hx' : ∀ j < 64 - k, (x &&& bitmask (clzOf x)).getMsbD j = false := by
        intro j hj
        rw [BitVec.getMsbD_and, getMsbD_bitmask (by omega)]
        by_cases hjb : clzOf x < j
        · omega
        · simp [hjb]
      have hsub' : ∀ b < 64, (x &&& bitmask (clzOf x)).getMsbD b = true → s.mem (64 * w + b) = true := by
        intro b hb' hm
        rw [BitVec.getMsbD_and, Bool.and_eq_true] at hm
        exact hsub b hb' hm.1
      have hu0 := hsub _ hb hxb
      have hn0 : 64 * w + clzOf x < n := VSet.mem_lt hu0
      have hpl := h.perm_lt _ hn0
      have hrep' := NautyVerified.RefineCells.setRep_addElt hrep hpl
      have hcov' := hcov.insert hu0 hpl (Done w (x &&& bitmask (clzOf x))) fun u => by
        simp only [Done, BitVec.getMsbD_and, Bool.and_eq_false_iff]
        constructor
        · rintro (hu | ⟨hu1, hu2 | hu2⟩)
          · exact .inl (.inl hu)
          · exact .inl (.inr ⟨hu1, hu2⟩)
          · have hm := Nat.mod_lt u (show 64 > 0 by decide)
            rw [getMsbD_bitmask hm] at hu2
            simp only [decide_eq_false_iff_not, Nat.not_lt] at hu2
            rcases Nat.lt_or_eq_of_le hu2 with hl | he
            · exact .inl (.inr ⟨hu1, hlt _ hl⟩)
            · exact .inr (by omega)
        · rintro ((hu | ⟨hu1, hu2⟩) | rfl)
          · exact .inl hu
          · exact .inr ⟨hu1, .inl hu2⟩
          · refine .inr ⟨by omega, .inr ?_⟩
            rw [show (64 * w + clzOf x) % 64 = clzOf x by omega, getMsbD_bitmask hb]
            simp
      have e : bits P w (k + 1) x sw =
          bits P w k (x &&& bitmask (clzOf x)) (addElt sw perm[64 * w + clzOf x]!) := by
        simp only [bits, hx, if_false]
        rw [h.perm_eq _ hn0, Int.toNat_natCast]
      rw [e]
      exact bits_hex h w hw k _ _ _ hx' hsub' hrep' hcov'

theorem words_hex {n : Nat} {P : Par} {s : VSet n} {perm : Array Nat} (h : Inputs P s perm) :
    ∀ k w (sw : Nat → BitVec 64) (acc : VSet n), w + k = P.m →
    SetRep sw P.m acc → Covers acc s perm (· < 64 * w) →
    ∃ sw' acc', words P k w sw = some sw' ∧ SetRep sw' P.m acc' ∧
      Covers acc' s perm (· < 64 * P.m)
  | 0, w, sw, acc, hk, hrep, hcov => ⟨sw, acc, rfl, hrep, by rw [← hk, Nat.add_zero]; exact hcov⟩
  | k + 1, w, sw, acc, hk, hrep, hcov => by
    have hw : w < P.m := by omega
    have hmem : ∀ u, s.mem u = true → s.mem u = (P.set1 (u / 64)).getMsbD (u % 64) := by
      intro u hu
      have hun := VSet.mem_lt hu
      have := h.rep.2 u (by have := h.rep.1; omega)
      rw [← this]; rfl
    obtain ⟨sw1, acc1, hb, hrep1, hcov1⟩ := bits_hex h w hw 64 (P.set1 w) sw acc
      (fun j hj => by omega)
      (fun b hb hm => by
        have := h.rep.2 (64 * w + b) (by omega)
        rw [← this]
        simp only [SetwordsMem, show (64 * w + b) / 64 = w by omega,
          show (64 * w + b) % 64 = b by omega, hm])
      hrep (hcov.congr fun u hu => by
        simp only [Done]
        have := hmem u hu
        rw [hu] at this
        constructor
        · exact .inl
        · rintro (h1 | ⟨h1, h2⟩)
          · exact h1
          · rw [h1] at this; rw [h2] at this; cases this)
    simp only [words, hb]
    exact words_hex h k (w + 1) sw1 acc1 (by omega) hrep1 hcov1

/-- The model's domain from the inputs. -/
theorem Inputs.dom {n : Nat} {P : Par} {s : VSet n} {perm : Array Nat} (h : Inputs P s perm)
    (hn : 0 < n) (hM : 64 * P.m < 2 ^ 31) : Dom P := by
  have hn' := h.n_eq
  refine ⟨by omega, by have := h.rep.1; omega, hM, fun i hi => ?_, fun j hj => ?_⟩
  · rw [h.perm_eq _ (by omega)]
    have := h.perm_lt i (by omega)
    omega
  · have := h.rep.2 (P.n + j) (by omega)
    simp only [SetwordsMem] at this
    rw [this]
    cases hm : s.mem (P.n + j)
    · rfl
    · have := VSet.mem_lt hm; omega

/-- The model computes HexGraphIso's `permset`. -/
theorem run_hex {n : Nat} {P : Par} {s : VSet n} {perm : Array Nat} (h : Inputs P s perm)
    (hn : 0 < n) (hM : 64 * P.m < 2 ^ 31) :
    ∃ sF, run P = some sF ∧ SetRep sF P.m (s.permset perm) := by
  have hrep0 : SetRep (fun _ => 0#64) P.m (VSet.empty : VSet n) :=
    ⟨h.rep.1, fun v _ => by simp [SetwordsMem]⟩
  obtain ⟨sF, acc, hw, hrep, hcov⟩ := words_hex h P.m 0 _ _ (Nat.zero_add _) hrep0
    (fun t => by simp)
  refine ⟨sF, by simp only [run, ite_eq_left (h.dom hn hM)]; exact hw, ?_⟩
  rw [← covers_image (hcov.congr fun u hu => ?_) h.perm_lt]
  · exact hrep
  · have := VSet.mem_lt hu
    have := h.rep.1
    simp only [iff_true]; omega

end NautyVerified.PermsetCore
