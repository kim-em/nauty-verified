import Track4.Sp.Fn.T3Sortints.Inv
import Track4.Fn.T3Isautom.PureBits

/-!
# `t3s_sortints`: pure facts for the extraction (52..71)

`top_bit` (bsr's result is the top set bit), `offs_len_mono`, the bound of a written value,
and the final array (`final_eq`, `final_extract`).
-/

namespace Track3.SpSortints

open Track4 (arrInt)
open Hex.GraphIso.Nauty.Sparse (sortCells)

theorem top_bit {w : BitVec 64} (hw : w ≠ 0#64) :
    w.getLsbD (63 - w.clz.toNat) = true ∧
      ∀ r, 63 - w.clz.toNat < r → r < 64 → w.getLsbD r = false := by
  have hl := Track3.Isautom.clz_toNat_lt hw
  constructor
  · have h := Track3.Isautom.getMsbD_clz hw
    rw [BitVec.getMsbD_eq_getLsbD] at h
    simpa [hl] using h
  · intro r h1 h2
    have h := Track3.Isautom.getMsbD_lt_clz (x := w) (j := 63 - r) (by omega)
    rw [BitVec.getMsbD_eq_getLsbD] at h
    simpa [show 63 - r < 64 by omega, show 64 - 1 - (63 - r) = r by omega] using h

theorem offs_len_mono (B : Nat → BitVec 64) {θ θ' : Nat} (h : θ ≤ θ') :
    (offs B θ).length ≤ (offs B θ').length := by
  obtain ⟨T, hT⟩ := offs_prefix B θ (θ' - θ)
  rw [show θ' = θ + (θ' - θ) by omega, hT, List.length_append]; omega

/-- `xs P` as an array is the segment. -/
theorem xs_toArray (P : Par) (hb : P.start + P.len ≤ P.X.size) :
    (xs P).toArray = P.X.extract P.start (P.start + P.len) := by
  apply Array.ext
  · simp [xs]; omega
  · intro q h1 h2
    simp only [xs, List.size_toArray, List.length_map, List.length_range] at h1
    simp [xs, x, getElem!_pos, show P.start + q < P.X.size by omega]

/-- A set offset below `64 W` is an entry's offset, so its value is below `2 ^ 31`. -/
theorem off_val (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64}
    (hF : Final P base W B) {o : Nat} (ho : o ∈ offs B (64 * W)) : base + o < 2 ^ 31 := by
  rw [mem_offs] at ho
  have h := (hF.rep o ho.1).1 ho.2
  simp only [xs, List.mem_map, List.mem_range] at h
  obtain ⟨q, hq, e⟩ := h
  have := hB.hx q hq
  rw [← e]; exact this

/-- The final list. -/
abbrev outL (base W : Nat) (B : Nat → BitVec 64) : List Nat := (offs B (64 * W)).map (base + ·)

theorem final_arr (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64} {xv : Nat → Int}
    (hF : Final P base W B) (hW : Win P base W) (hwr : Wr P base W B 0 xv) :
    arrInt (splice P.X P.start (outL base W B)) = xv := by
  have hlen : (outL base W B).length = P.len := by
    rw [List.length_map, offs_length (xs P) base W B hF.nd (fun v hv => ?_) hF.rep]
    · simp [xs]
    · simp only [xs, List.mem_map, List.mem_range] at hv
      obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hb := hB.hb
  funext q
  simp only [arrInt]
  by_cases hseg : P.start ≤ q ∧ q < P.start + P.len
  · have hq : q < P.X.size := by omega
    rw [splice_get _ _ _ hq, if_pos (by rw [hlen]; exact hseg)]
    have := hwr.seg (q - P.start) (Nat.zero_le _) (by omega)
    rw [show P.start + (q - P.start) = q by omega] at this
    rw [this]
    have hql : q - P.start < (offs B (64 * W)).length := by
      rw [List.length_map] at hlen; omega
    simp [outL, getElem!_pos, hql]
  · rw [splice_out _ _ _ q (by rw [hlen]; omega), hwr.out q (by omega)]
    rfl

theorem final_extract (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64}
    (hF : Final P base W B) (hW : Win P base W) :
    (splice P.X P.start (outL base W B)).extract P.start (P.start + P.len) =
      sortCells (P.X.extract P.start (P.start + P.len)) := by
  have hin : ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hlen : (outL base W B).length = P.len := by
    rw [List.length_map, offs_length (xs P) base W B hF.nd hin hF.rep]
    simp [xs]
  have e := splice_extract P.X P.start (outL base W B) (by rw [hlen]; exact hB.hb)
  rw [hlen] at e
  rw [e, ← xs_toArray P hB.hb, outL, bitmap_sorted (xs P) base W B hF.nd hin hF.rep]

end Track3.SpSortints
