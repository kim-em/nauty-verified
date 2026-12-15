import PuNative
import PuSpec

/-!
# `CtxSpec` gives the byte-level contract `PuNative`

`pu_native_of_ctx`: from the hypotheses of `PuNative` it builds the context `E`: the region
bases, the entry bytes of `a`, the model's inputs decoded from the arguments and the region
bytes, and the entry data. It shows `E.Ok` and the entry image, applies `CtxSpec`, and turns
the image of the model's `buf` into the written regions. The byte helpers are copies of
`PsSpecProof`'s private ones.
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PutCore
open NautyVerified.RefineCells (intAt le)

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

private theorem take4 (r : Region) {i : Nat} (hi : 4 * i + 4 ≤ r.2.1) :
    ((regionBytes r).drop (4 * i)).take 4 = ((List.range 4).map fun j => r.2.2 (4 * i + j)).map UInt8.toNat := by
  apply List.ext_getElem (by simp [regionBytes]; omega)
  intro t h1 h2
  simp [regionBytes]

/-- An `int` of a region's bytes is the model's `int` (mod `2^32`). -/
private theorem int_bytes (r : Region) {i : Nat} (hi : 4 * i + 4 ≤ r.2.1) :
    Int.ofBytes ((List.range 4).map fun j => r.2.2 (4 * i + j)) = intAt (regionBytes r) i % 2 ^ 32 := by
  have lt := le_lt ((List.range 4).map fun j => r.2.2 (4 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [← le_ofBytes]
  unfold intAt
  dsimp only
  rw [take4 r hi]
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [this] at lt
  generalize le (List.map UInt8.toNat (List.map (fun j => r.2.2 (4 * i + j)) (List.range 4))) = u at lt ⊢
  split <;> omega

/-- An `int` of a region's bytes is in the range of `int`. -/
private theorem int_range (r : Region) {i : Nat} (hi : 4 * i + 4 ≤ r.2.1) :
    -2 ^ 31 ≤ intAt (regionBytes r) i ∧ intAt (regionBytes r) i < 2 ^ 31 := by
  have lt := le_lt ((List.range 4).map fun j => r.2.2 (4 * i + j))
  simp only [List.length_map, List.length_range] at lt
  unfold intAt
  dsimp only
  rw [take4 r hi]
  have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  rw [this] at lt
  generalize le (List.map UInt8.toNat (List.map (fun j => r.2.2 (4 * i + j)) (List.range 4))) = u at lt ⊢
  split <;> omega

/-- A nonnegative 64-bit value is the `ofNat` of its value. -/
theorem ofNat_toInt_toNat64 (x : BitVec 64) (h : 0 ≤ x.toInt) : BitVec.ofNat 64 x.toInt.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := x.isLt
  split at h <;> split <;> omega

theorem pu_native_of_ctx [Kraken.WellFormedLayout pu] (h : CtxSpec) : PuNative pu.toExecutable := by
  intro s ra R n j pos res outs hpc hret hlen hrdi hrsi hrdx hrcx hr8 hlens hholds hpair hslot hsmall hon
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
  generalize hPdef : Par.mk n.toInt.toNat j.toInt.toNat pos.toInt.toNat (intAt (regionBytes r0))
    (regionBytes r1) = P at hrun dom
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPj : P.j = j.toInt.toNat := by rw [← hPdef]
  have hPp : P.pos = pos.toInt.toNat := by rw [← hPdef]
  have hPa : P.a = intAt (regionBytes r0) := by rw [← hPdef]
  have hPb : P.buf = regionBytes r1 := by rw [← hPdef]
  rw [← hPn] at e0
  obtain ⟨a0, L0, f0⟩ := r0
  obtain ⟨a1, L1, f1⟩ := r1
  simp only at e0 e1
  subst e0 e1
  let E : Ctx := ⟨a0, a1, f0, P, data⟩
  have hreg : ∀ g, E.regions g = [(a0, 4 * P.n, f0), (a1, cap, g)] := fun _ => rfl
  have ok : E.Ok := by
    refine ⟨dom, ?_, ?_, ?_, ?_⟩
    · intro g
      rw [hreg]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true] at hpair ⊢
      exact ⟨hpair.1, fun _ h => h.elim⟩
    · intro g r hr a ha
      rw [hreg] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hslot _ (by simp) a ha
      · exact hslot (a1, cap, f1) (by simp) a ha
    · intro k hk
      dsimp only [E] at hk ⊢
      rw [int_bytes (a0, 4 * P.n, f0) (i := k) (by show 4 * k + 4 ≤ 4 * P.n; omega), hPa]
    · intro k hk
      dsimp only [E] at hk ⊢
      rw [hPa]; exact int_range (a0, 4 * P.n, f0) (i := k) (by show 4 * k + 4 ≤ 4 * P.n; omega)
  have hI : E.Img (bufOf P.buf) data.dmem := by
    refine Ctx.img_congr (g := f1) hholds fun j hj => ?_
    show f1 j = UInt8.ofNat (P.buf.getD j 0)
    rw [hPb]
    simp [regionBytes, List.getD_eq_getElem?_getD, List.getElem?_range hj]
  have hsi : data.regs.rsi.toBitVec = BitVec.ofNat 64 E.P.n := by
    dsimp only [E]; rw [hPn, ofNat_toInt_toNat64 n hc.1]; exact hrsi
  have hdx : data.regs.rdx.toBitVec = BitVec.ofNat 64 E.P.j := by
    dsimp only [E]; rw [hPj, ofNat_toInt_toNat64 j hc.2.1]; exact hrdx
  have hcx : data.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.pos := by
    dsimp only [E]; rw [hPp, ofNat_toInt_toNat64 pos hc.2.2]; exact hrcx
  have key := h E st ra ok hrdi hsi hdx hcx hr8 hret hI hrun
  refine eventually_weaken _ _ _ _ ?_ key
  rintro u ⟨hpc, hrax, hrsp, hregs, hdf, hfin⟩
  refine ⟨hpc, by rw [hrax, BitVec.ofInt_natCast], hrsp, hregs, hdf, ?_⟩
  intro x
  rw [hfin x]
  apply view_congr
  refine ⟨⟨rfl, rfl, fun j hj => ?_⟩, ⟨rfl, rfl, fun j hj => rfl⟩, trivial⟩
  show f0 j = UInt8.ofNat ((regionBytes (a0, 4 * P.n, f0)).getD j 0)
  have hj' : j < 4 * P.n := hj
  simp [regionBytes, List.getD_eq_getElem?_getD, List.getElem?_range hj']

end NautyVerified.Hybrid.PuAsm
