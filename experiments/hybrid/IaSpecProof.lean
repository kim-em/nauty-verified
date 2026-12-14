import IaNative
import IaSpec

/-!
# `CtxSpec` gives the byte-level contract `IaNative`

`ia_native_of_ctx`: from the hypotheses of `IaNative` it builds the context `E` (the region bases,
the `digraph` bits, the model's inputs decoded from the region bytes, the entry data), shows
`E.Ok` and applies `CtxSpec`. The byte helpers are copies of `BcSpecProof`'s private ones.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore
open NautyVerified.RefineCells (intAt wordAt le)

set_option linter.deprecated false

private theorem le_ofBytes : ∀ l : List UInt8, ((le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l
  | [] => rfl
  | b :: l => by
    show ((b.toNat + 256 * le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l * 256 + (b.toNat : Int)
    rw [← le_ofBytes l]; omega

private theorem le_lt : ∀ l : List UInt8, le (l.map UInt8.toNat) < 256 ^ l.length
  | [] => by simp [le]
  | b :: l => by
    have := le_lt l
    have := b.toNat_lt
    simp only [List.map_cons, le, List.length_cons, Nat.pow_succ]
    omega

/-- A word of a region, loaded natively, is the model's word. -/
private theorem word_load {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) {i : Nat} (hi : 8 * i + 8 ≤ R[k].2.1) (hL : R[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (R[k].1 + BitVec.ofNat 64 (8 * i)) 8 = some ((wordAt (regionBytes R[k]) i).toNat : Int) := by
  rw [load_region hm hp hk hi hL]
  have e : ((regionBytes R[k]).drop (8 * i)).take 8 = ((List.range 8).map fun j => R[k].2.2 (8 * i + j)).map UInt8.toNat := by
    apply List.ext_getElem (by simp [regionBytes]; omega)
    intro t h1 h2
    simp [regionBytes]
  have lt := le_lt ((List.range 8).map fun j => R[k].2.2 (8 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [wordAt, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, le_ofBytes]

/-- An `int` of a region, loaded natively, is the model's `int` (mod `2^32`). -/
private theorem int_load {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) {i : Nat} (hi : 4 * i + 4 ≤ R[k].2.1) (hL : R[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (R[k].1 + BitVec.ofNat 64 (4 * i)) 4 = some (intAt (regionBytes R[k]) i % 2 ^ 32) := by
  rw [load_region hm hp hk hi hL]
  have e : ((regionBytes R[k]).drop (4 * i)).take 4 = ((List.range 4).map fun j => R[k].2.2 (4 * i + j)).map UInt8.toNat := by
    apply List.ext_getElem (by simp [regionBytes]; omega)
    intro t h1 h2
    simp [regionBytes]
  have lt := le_lt ((List.range 4).map fun j => R[k].2.2 (4 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [← le_ofBytes]
  unfold intAt
  dsimp only
  rw [e]
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [this] at lt
  generalize le (List.map UInt8.toNat (List.map (fun j => R[k].2.2 (4 * i + j)) (List.range 4))) = u at lt ⊢
  split <;> (congr 1; omega)

/-- A nonnegative 32-bit value is the `ofNat` of its value. -/
theorem ofNat_toInt_toNat (x : BitVec 32) (h : 0 ≤ x.toInt) : BitVec.ofNat 32 x.toInt.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := x.isLt
  split at h <;> split <;> omega

theorem ia_native_of_ctx [Kraken.WellFormedLayout ia] (h : CtxSpec) : IaNative ia.toExecutable := by
  intro s ra R dg m n res outs hpc hret hlen hrdi hrsi hrdx hrcx hr8 hlens hholds hpair hsmall hon
  obtain ⟨r0, r1, rfl⟩ : ∃ r0 r1, R = [r0, r1] := by
    match R, hlen with
    | [r0, r1], _ => exact ⟨r0, r1, rfl⟩
  simp only [List.map_cons, List.map_nil, lengths, List.cons.injEq] at hlens
  obtain ⟨e0, e1, -⟩ := hlens
  unfold onBytes at hon
  split at hon
  rotate_left
  · cases hon
  rename_i P hd
  obtain ⟨r, hrun, he⟩ := Option.map_eq_some_iff.mp hon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have dom : Dom P := by
    unfold run at hrun; split at hrun
    · assumption
    · cases hrun
  simp only [List.map_cons, List.map_nil, decode] at hd
  split at hd
  rotate_left
  · cases hd
  rename_i hc
  cases hd
  obtain ⟨data, pc⟩ := s
  simp only at hpc
  subst hpc
  generalize hPdef : Par.mk n.toInt.toNat m.toInt.toNat dg.toInt (wordAt (regionBytes r0))
    (intAt (regionBytes r1)) = P at hrun dom
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPm : P.m = m.toInt.toNat := by rw [← hPdef]
  rw [← hPn] at e1
  rw [← hPm, ← hPn] at e0
  have hL : ∀ r ∈ [r0, r1], r.2.1 < 2 ^ 64 := fun r hr => by
    have := hsmall r hr; omega
  let E : Ctx := ⟨r0.1, r1.1, dg, P, data⟩
  have ok : E.Ok := by
    refine ⟨dom, by dsimp only [E]; rw [← hPdef], ?_, ?_⟩
    · intro k hk
      dsimp only [E] at hk ⊢
      have := word_load hholds hpair (k := 0) (by simp) (i := k)
        (by show 8 * k + 8 ≤ r0.2.1; rw [e0, Nat.mul_assoc]; omega) (hL _ (by simp))
      rw [← hPdef]
      exact this
    · intro k hk
      dsimp only [E] at hk ⊢
      have := int_load hholds hpair (k := 1) (by simp) (i := k)
        (by show 4 * k + 4 ≤ r1.2.1; rw [e1]; omega) (hL _ (by simp))
      rw [← hPdef]
      exact this
  have hcx : data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.m := by
    dsimp only [E]; rw [hPm, ofNat_toInt_toNat m hc.1]; exact hrcx
  have h8 : data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.n := by
    dsimp only [E]; rw [hPn, ofNat_toInt_toNat n hc.2]; exact hr8
  have key := h E r ra ok hrdi hrsi hrdx hcx h8 hret hrun
  exact key

end NautyVerified.Hybrid.IaAsm
