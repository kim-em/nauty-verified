import PsNative
import PsSpec

/-!
# `CtxSpec` gives the byte-level contract `PsNative`

`ps_native_of_ctx`: from the hypotheses of `PsNative` it builds the context `E` (the region bases,
the entry bytes of `set1` and `perm`, the model's inputs decoded from the region bytes, the entry
data), shows `E.Ok` and the entry image, applies `CtxSpec`, and turns the image of the model's
`set2` into the written regions. The byte helpers are copies of `IaSpecProof`'s private ones.
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PermsetCore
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

/-- A word of a region's bytes is the model's word. -/
private theorem word_bytes (r : Region) {i : Nat} (hi : 8 * i + 8 ≤ r.2.1) :
    Int.ofBytes ((List.range 8).map fun j => r.2.2 (8 * i + j)) = ((wordAt (regionBytes r) i).toNat : Int) := by
  have e : ((regionBytes r).drop (8 * i)).take 8 = ((List.range 8).map fun j => r.2.2 (8 * i + j)).map UInt8.toNat := by
    apply List.ext_getElem (by simp [regionBytes]; omega)
    intro t h1 h2
    simp [regionBytes]
  have lt := le_lt ((List.range 8).map fun j => r.2.2 (8 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [wordAt, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, le_ofBytes]

/-- An `int` of a region's bytes is the model's `int` (mod `2^32`). -/
private theorem int_bytes (r : Region) {i : Nat} (hi : 4 * i + 4 ≤ r.2.1) :
    Int.ofBytes ((List.range 4).map fun j => r.2.2 (4 * i + j)) = intAt (regionBytes r) i % 2 ^ 32 := by
  have e : ((regionBytes r).drop (4 * i)).take 4 = ((List.range 4).map fun j => r.2.2 (4 * i + j)).map UInt8.toNat := by
    apply List.ext_getElem (by simp [regionBytes]; omega)
    intro t h1 h2
    simp [regionBytes]
  have lt := le_lt ((List.range 4).map fun j => r.2.2 (4 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [← le_ofBytes]
  unfold intAt
  dsimp only
  rw [e]
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [this] at lt
  generalize le (List.map UInt8.toNat (List.map (fun j => r.2.2 (4 * i + j)) (List.range 4))) = u at lt ⊢
  split <;> omega

/-- A nonnegative 32-bit value is the `ofNat` of its value. -/
theorem ofNat_toInt_toNat (x : BitVec 32) (h : 0 ≤ x.toInt) : BitVec.ofNat 32 x.toInt.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := x.isLt
  split at h <;> split <;> omega

private theorem ofNat_toNat_u8 (x : UInt8) : UInt8.ofNat x.toNat = x := by
  apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofNat']

theorem ps_native_of_ctx [Kraken.WellFormedLayout ps] (h : CtxSpec) : PsNative ps.toExecutable := by
  intro s ra R m n res outs hpc hret hlen hrdi hrsi hrdx hrcx hr8 hlens hholds hpair hslot hsmall hon
  obtain ⟨r0, r1, r2, rfl⟩ : ∃ r0 r1 r2, R = [r0, r1, r2] := by
    match R, hlen with
    | [r0, r1, r2], _ => exact ⟨r0, r1, r2, rfl⟩
  simp only [List.map_cons, List.map_nil, lengths, List.cons.injEq] at hlens
  obtain ⟨e0, e1, e2, -⟩ := hlens
  unfold onBytes at hon
  split at hon
  rotate_left
  · cases hon
  rename_i P hd
  obtain ⟨st, hrun, he⟩ := Option.map_eq_some_iff.mp hon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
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
  generalize hPdef : Par.mk n.toInt.toNat m.toInt.toNat (wordAt (regionBytes r0))
    (intAt (regionBytes r2)) = P at hrun dom
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPm : P.m = m.toInt.toNat := by rw [← hPdef]
  have hP1 : P.set1 = wordAt (regionBytes r0) := by rw [← hPdef]
  have hP3 : P.perm = intAt (regionBytes r2) := by rw [← hPdef]
  rw [← hPm] at e0 e1
  rw [← hPn] at e2
  obtain ⟨a0, L0, f0⟩ := r0
  obtain ⟨a1, L1, f1⟩ := r1
  obtain ⟨a2, L2, f2⟩ := r2
  simp only at e0 e1 e2
  subst e0 e1 e2
  let E : Ctx := ⟨a0, a1, a2, f0, f2, P, data⟩
  have hreg : ∀ g, E.regions g = [(a0, 8 * P.m, f0), (a1, 8 * P.m, g), (a2, 4 * P.n, f2)] := fun _ => rfl
  have ok : E.Ok := by
    refine ⟨dom, ?_, ?_, ?_, ?_⟩
    · intro g
      rw [hreg]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true] at hpair ⊢
      exact ⟨⟨hpair.1.1, hpair.1.2⟩, hpair.2⟩
    · intro g r hr a ha
      rw [hreg] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hslot _ (by simp) a ha
      · exact hslot (a1, 8 * P.m, f1) (by simp) a ha
      · exact hslot _ (by simp) a ha
    · intro k hk
      dsimp only [E] at hk ⊢
      rw [word_bytes (a0, 8 * P.m, f0) (i := k) (by show 8 * k + 8 ≤ 8 * P.m; omega), hP1]
    · intro k hk
      dsimp only [E] at hk ⊢
      rw [int_bytes (a2, 4 * P.n, f2) (i := k) (by show 4 * k + 4 ≤ 4 * P.n; omega), hP3]
  have hI : E.Img f1 data.dmem := hholds
  have hdx : data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.m := by
    dsimp only [E]; rw [hPm, ofNat_toInt_toNat m hc.1]; exact hrdx
  have key := h E st ra f1 ok hrdi hrsi hdx hr8 hret hI hrun
  refine eventually_weaken _ _ _ _ ?_ key
  rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hfin⟩
  refine ⟨hpc, by rw [hrax]; rfl, hrsp, hregs, hdf, ?_⟩
  intro x
  rw [hfin x]
  apply view_congr
  refine ⟨⟨rfl, rfl, fun j hj => ?_⟩, ⟨rfl, rfl, fun j hj => ?_⟩, ⟨rfl, rfl, fun j hj => ?_⟩, trivial⟩
  · show f0 j = UInt8.ofNat ((regionBytes (a0, 8 * P.m, f0)).getD j 0)
    have hj' : j < 8 * P.m := hj
    simp [regionBytes, List.getD_eq_getElem?_getD, List.getElem?_range hj', ofNat_toNat_u8]
  · show wb st j = UInt8.ofNat ((RefineCells.words st P.m).getD j 0)
    rw [words_getD _ _ _ hj]; rfl
  · show f2 j = UInt8.ofNat ((regionBytes (a2, 4 * P.n, f2)).getD j 0)
    have hj' : j < 4 * P.n := hj
    simp [regionBytes, List.getD_eq_getElem?_getD, List.getElem?_range hj', ofNat_toNat_u8]

end NautyVerified.Hybrid.PsAsm
