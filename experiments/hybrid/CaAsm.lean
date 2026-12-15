import CaLoops
import CaNative

/-!
# `cheapautom.S` implements `CheapautomLeaf.onBytes`

`ctx_spec` runs `caBody` from its first instruction: `digraph != 0` returns `0` (`blk_dg`,
`blk_ret0`), `n <= 0` returns `1` (`blk_n`, `blk_ret`), and otherwise the scan from `0`
(`blk_init`, `loop_main`) returns the model's verdict. `ca_native`: from the hypotheses of
`CaNative`, the context (`ptn`'s base, the model's inputs decoded from the region bytes, the
entry data) meets `Ctx.Ok`, so every layout of `caBody` meets the byte-level contract. The byte
helpers are copies of `IaSpecProof`'s private ones.
-/

namespace NautyVerified.Hybrid.CaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.CheapautomLeaf
open NautyVerified.RefineCells (intAt le)

set_option linter.deprecated false

/-- A nonnegative 32-bit value is the `ofNat` of its value. -/
theorem ofNat_toInt_toNat' (x : BitVec 32) (h : 0 ≤ x.toInt) : BitVec.ofNat 32 x.toInt.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := x.isLt
  split at h <;> split <;> omega

section
variable [Kraken.WellFormedLayout ca]

/-- The fixed registers at the entry. -/
theorem fx_entry {E : Ctx} (hdi : E.s0.regs.rdi.toBitVec = E.A)
    (hsi : E.s0.regs.rsi.toBitVec.setWidth 32 = BitVec.ofInt 32 E.P.level) {d : MachineData}
    (hr : d.regs = E.s0.regs) (hz : d.zmms = E.s0.zmms) (hm : d.dmem = E.s0.dmem) (hdf : d.df = E.s0.df) :
    Fx E d :=
  ⟨by rw [hr]; exact hdi, by rw [hr]; exact hsi, by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr], hz, hdf, hm⟩

/-- **The routine's model-level contract**, on `caBody`. -/
theorem ctx_spec (E : Ctx) (h : E.Ok) (dg nb : BitVec 32) (hdgP : E.P.digraph = dg.toInt)
    (hnP : E.P.n = nb.toInt.toNat) (hdi : E.s0.regs.rdi.toBitVec = E.A)
    (hsi : E.s0.regs.rsi.toBitVec.setWidth 32 = BitVec.ofInt 32 E.P.level)
    (hdx : E.s0.regs.rdx.toBitVec.setWidth 32 = dg) (hcx : E.s0.regs.rcx.toBitVec.setWidth 32 = nb) :
    At 0 E.s0 (Fin E (result E.P)) := by
  refine At.seq (blk_dg E.s0 dg hdx) ?_
  intro d0 hr0 hz0 hm0 hdf0
  have fx0 : Fx E d0 := fx_entry hdi hsi hr0 hz0 hm0 hdf0
  by_cases hd : dg = 0
  · rw [if_pos hd]
    have hdg : E.P.digraph = 0 := by rw [hdgP, hd]; rfl
    refine At.seq (blk_n d0 nb (by rw [hr0]; exact hcx)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have fx1 : Fx E d1 := fx0.of_regs (c := d0.regs.rcx) (x := d0.regs.rdx) (e := d0.regs.r8)
      (f := d0.regs.r9) (by rw [hr1]) hz1 hm1 hdf1
    by_cases hn0 : nb.toInt ≤ 0
    · rw [if_pos hn0]
      have hn : E.P.n = 0 := by rw [hnP]; omega
      have hres : result E.P = 1 := by unfold result; rw [if_neg (by rw [hdg]; decide), if_pos hn]
      rw [hres]
      unfold At
      refine eventually_weaken _ _ _ _ ?_ (blk_ret d1 E.ra (h.ret' fx1))
      rintro u ⟨hpc, hr, hm, hdf⟩
      exact Fin.of_ret fx1 hpc (by rw [hr, hr1]; rfl) (by rw [hr]) hm hdf
    · rw [if_neg hn0]
      have hn : 0 < E.P.n := by rw [hnP]; omega
      have hcx' : d1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.P.n := by
        rw [hr1, hr0, hnP, ofNat_toInt_toNat' nb (by omega)]; exact hcx
      refine At.seq (blk_init d1 E.P.n h.n_lt hcx') ?_
      intro d2 hr2 hz2 hm2 hdf2
      have hs2 : Sg E 0 0 0 d2 :=
        ⟨fx1.of_regs (x := d1.regs.rdx) (by rw [hr2]) hz2 hm2 hdf2, by rw [hr2]; rfl, by rw [hr2],
          by rw [hr2]; rfl, by rw [hr2]; rfl⟩
      have hres : result E.P = val E.P 0 0 0 := by
        unfold result val
        rw [if_neg (by rw [hdg]; decide), if_neg (by omega), Nat.sub_zero]
      rw [hres]
      exact (loop_main h hdg _ 0 0 0 d2 rfl hn (Nat.le_refl _) (Nat.le_refl _) hs2).1
  · rw [if_neg hd]
    have hres : result E.P = 0 := by
      unfold result
      rw [if_pos (by
        rw [hdgP]; intro h0; exact hd (BitVec.eq_of_toInt_eq (by rw [h0]; rfl)))]
    rw [hres]
    unfold At
    refine eventually_weaken _ _ _ _ ?_ (blk_ret0 d0 E.ra (h.ret' fx0))
    rintro u ⟨hpc, hr, hm, hdf⟩
    exact Fin.of_ret fx0 hpc (by rw [hr]; rfl) (by rw [hr]) hm hdf

end

/-! ## The byte-level contract -/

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

theorem ofInt_mod32 (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl

/-- `cheapautom`'s body, under every layout, meets the byte-level contract. -/
theorem ca_native [Kraken.WellFormedLayout ca] : CaNative ca.toExecutable := by
  intro s ra R level dg n res outs hpc hret hrdi hrsi hrdx hrcx hlens hholds hpair hsmall hon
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
  have hr : result P = r := by
    unfold run at hrun; rw [if_pos dom] at hrun; exact Option.some.inj hrun
  subst hr
  obtain ⟨data, pc⟩ := s
  simp only at hpc
  subst hpc
  -- the context
  obtain ⟨A, hA, hload, hPn⟩ : ∃ A : BitVec 64, data.regs.rdi.toBitVec = A ∧
      (∀ k < P.n, Mem.loadInt data.dmem (A + BitVec.ofNat 64 (4 * k)) 4 =
        some ((BitVec.ofInt 32 (P.ptn k)).toNat : Int)) ∧ P.n = n.toInt.toNat := by
    match R, hlens, hd, hrdi with
    | [], hl, hd, _ =>
      unfold lengths at hl
      split at hl
      · simp only [List.map_nil, decode] at hd
        split at hd
        · cases hd
          exact ⟨_, rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp only; omega⟩
        · cases hd
      · cases hl
    | [r0], hl, hd, hdi =>
      unfold lengths at hl
      split at hl
      · cases hl
      rename_i hn0
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      simp only [List.map_cons, List.map_nil, decode] at hd
      split at hd
      · cases hd
        refine ⟨r0.1, hdi r0 (by simp), fun k hk => ?_, rfl⟩
        have := int_load hholds hpair (k := 0) (by simp) (i := k)
          (by simp only [List.getElem_cons_zero]; rw [hl]; dsimp only at hk; omega)
          (by simp only [List.getElem_cons_zero]; have := hsmall r0 (by simp); omega)
        rw [ofInt_mod32]; exact this
      · cases hd
    | _ :: _ :: _, hl, _, _ =>
      unfold lengths at hl
      split at hl <;> simp at hl
  have hlv : P.level = level.toInt := by
    match R, hd with
    | [], hd => simp only [List.map_nil, decode] at hd; split at hd <;> cases hd; rfl
    | [_], hd => simp only [List.map_cons, List.map_nil, decode] at hd; split at hd <;> cases hd; rfl
  have hdgP : P.digraph = dg.toInt := by
    match R, hd with
    | [], hd => simp only [List.map_nil, decode] at hd; split at hd <;> cases hd; rfl
    | [_], hd => simp only [List.map_cons, List.map_nil, decode] at hd; split at hd <;> cases hd; rfl
  let E : Ctx := ⟨A, P, data, ra⟩
  have ok : E.Ok := ⟨dom, hload, hret⟩
  exact ctx_spec E ok dg n hdgP hPn hA (by show _ = BitVec.ofInt 32 P.level; rw [hlv, BitVec.ofInt_toInt]; exact hrsi)
    hrdx hrcx

end NautyVerified.Hybrid.CaAsm
