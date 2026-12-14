import CellsBytes
import SgBytes
import BsNative
import BsSpec

/-!
# `CtxSpec` gives the byte-level contract `BsNative`

`bs_native_of_ctx`: from the hypotheses of `BsNative` it builds the context `E` (the struct
address, the region bases, the model's read-only inputs, the entry data) and the model state
`st` decoded from the region bytes, shows `E.Ok` and `E.Img st`, applies `CtxSpec`, and reads
the written regions back from `E.Img st'`. It follows `BcSpecProof.bc_native_of_ctx`, with
`SgSpecProof`'s handling of the wide `size_t` region `v` (`uAt8`) and the `sAt 4` decoders
(`sAt4`); the byte helpers are copies of `SgSpecProof`'s private ones.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (uAt sAt arr)
open NautyVerified.Hybrid.SgAsm (sAt4 uAt8 le_take_lt arr4)

set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-! ## Views -/

/-- A region whose bytes are the default's can be dropped from a separated view. -/
private theorem view_drop {d : BitVec 64 → Option UInt8} {a : BitVec 64} :
    ∀ (l1 : List Region) (r : Region) (l2 : List Region), (l1 ++ r :: l2).Pairwise Apart →
    (∀ a, Inside r.1 r.2.1 a → d a = some (r.2.2 (a - r.1).toNat)) →
    view (l1 ++ r :: l2) d a = view (l1 ++ l2) d a
  | [], r, l2, hp, hr => by
    rw [List.nil_append, List.pairwise_cons] at hp
    obtain ⟨b, L, f⟩ := r
    simp only [List.nil_append, view]
    split
    · rename_i hin
      rw [view_outside fun r' hr' => hp.1 r' hr' a hin, hr a hin]
    · rfl
  | x :: l1, r, l2, hp, hr => by
    rw [List.cons_append, List.pairwise_cons] at hp
    obtain ⟨b, L, f⟩ := x
    simp only [List.cons_append, view]
    split
    · rfl
    · exact view_drop l1 r l2 hp.2 hr

/-- The base and length of a region. -/
private def shape (r : Region) : BitVec 64 × Nat := (r.1, r.2.1)

private theorem pairwise_of_shape {rs rs' : List Region} (hp : rs.Pairwise Apart)
    (h : rs'.map shape = rs.map shape) : rs'.Pairwise Apart := by
  have : (rs.map shape).Pairwise (fun x y => ∀ a, Inside x.1 x.2 a → ¬ Inside y.1 y.2 a) :=
    List.pairwise_map.mpr hp
  rw [← h, List.pairwise_map] at this
  exact this

/-! ## Region bytes -/

private theorem regionBytes_length (r : Region) : (regionBytes r).length = r.2.1 := by
  simp [regionBytes]

private theorem regionBytes_getD (r : Region) {j : Nat} (hj : j < r.2.1) :
    (regionBytes r).getD j 0 = (r.2.2 j).toNat := by
  simp [regionBytes, List.getD_eq_getElem?_getD, hj]

private theorem regionBytes_lt (r : Region) : ∀ b ∈ regionBytes r, b < 256 := by
  intro b hb
  simp only [regionBytes, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb
  exact (r.2.2 j).toNat_lt

private theorem ib_region (r : Region) (f : Nat → Int) {j : Nat} (h4 : 4 * (j / 4) + 4 ≤ r.2.1)
    (hf : f (j / 4) = RefineCells.intAt (regionBytes r) (j / 4)) : ib f j = r.2.2 j := by
  rw [ib, hf, intByte_intAt _ (regionBytes_lt r) _ _ (by rw [regionBytes_length]; exact h4)
    (Nat.mod_lt _ (by decide)), show 4 * (j / 4) + j % 4 = j by omega, regionBytes_getD r (by omega),
    UInt8.ofNat_toNat]

private theorem le_ofBytes : ∀ l : List UInt8, ((RefineCells.le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l
  | [] => rfl
  | b :: l => by
    show ((b.toNat + 256 * RefineCells.le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l * 256 + (b.toNat : Int)
    rw [← le_ofBytes l]; omega

private theorem intAt_range (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i : Nat) :
    -2 ^ 31 ≤ RefineCells.intAt bs i ∧ RefineCells.intAt bs i < 2 ^ 31 := by
  have h := le_take_lt bs hb (4 * i) 4
  unfold RefineCells.intAt
  dsimp only
  split <;> omega

private theorem le_lt : ∀ l : List UInt8, RefineCells.le (l.map UInt8.toNat) < 256 ^ l.length
  | [] => by simp [RefineCells.le]
  | b :: l => by
    have := le_lt l
    have := b.toNat_lt
    simp only [List.map_cons, RefineCells.le, List.length_cons, Nat.pow_succ]
    omega

private theorem take_drop_bytes (R : Region) (o w : Nat) (hon : o + w ≤ R.2.1) :
    ((regionBytes R).drop o).take w = ((List.range w).map fun j => R.2.2 (o + j)).map UInt8.toNat := by
  apply List.ext_getElem (by simp [regionBytes]; omega)
  intro t h1 h2
  simp [regionBytes]

/-- A word of a region, loaded natively, is the model's word. -/
private theorem word_load {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) {i : Nat} (hi : 8 * i + 8 ≤ R[k].2.1) (hL : R[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (R[k].1 + BitVec.ofNat 64 (8 * i)) 8 =
      some ((RefineCells.wordAt (regionBytes R[k]) i).toNat : Int) := by
  rw [load_region hm hp hk hi hL]
  have lt := le_lt ((List.range 8).map fun j => R[k].2.2 (8 * i + j))
  simp only [List.length_map, List.length_range] at lt
  rw [RefineCells.wordAt, take_drop_bytes _ _ _ hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, le_ofBytes]

/-- An `int` of a region, loaded natively, is the model's `int` modulo `2 ^ 32`. -/
private theorem int_load {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) {i : Nat} (hi : 4 * i + 4 ≤ R[k].2.1) (hL : R[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (R[k].1 + BitVec.ofNat 64 (4 * i)) 4 =
      some (RefineCells.intAt (regionBytes R[k]) i % 2 ^ 32) := by
  rw [load_region hm hp hk hi hL]
  have lt := le_lt ((List.range 4).map fun j => R[k].2.2 (4 * i + j))
  simp only [List.length_map, List.length_range] at lt
  congr 1
  rw [RefineCells.intAt, take_drop_bytes _ _ _ hi, ← le_ofBytes]
  generalize RefineCells.le (List.map UInt8.toNat (List.map (fun j => R[k].2.2 (4 * i + j)) (List.range 4))) = u at lt ⊢
  split <;> omega

private theorem toNat_emod (x : BitVec 32) : (x.toNat : Int) = x.toInt % 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

private theorem toNat_of_nonneg {w : Nat} (x : BitVec w) (h : 0 ≤ x.toInt) : (x.toNat : Int) = (x.toInt.toNat : Int) := by
  rw [Int.toNat_of_nonneg h, BitVec.toInt_eq_toNat_cond] at *
  have := x.isLt
  split at h <;> split <;> omega

/-! ## The bridge -/

/-- Dropping five leading regions whose bytes are the default's. -/
private theorem view_drop5 {d : BitVec 64 → Option UInt8} (q0 q1 q2 q3 q4 : Region) (l : List Region)
    (hp : (q0 :: q1 :: q2 :: q3 :: q4 :: l).Pairwise Apart)
    (a0 : ∀ a, Inside q0.1 q0.2.1 a → d a = some (q0.2.2 (a - q0.1).toNat))
    (a1 : ∀ a, Inside q1.1 q1.2.1 a → d a = some (q1.2.2 (a - q1.1).toNat))
    (a2 : ∀ a, Inside q2.1 q2.2.1 a → d a = some (q2.2.2 (a - q2.1).toNat))
    (a3 : ∀ a, Inside q3.1 q3.2.1 a → d a = some (q3.2.2 (a - q3.1).toNat))
    (a4 : ∀ a, Inside q4.1 q4.2.1 a → d a = some (q4.2.2 (a - q4.1).toNat)) (a : BitVec 64) :
    view (q0 :: q1 :: q2 :: q3 :: q4 :: l) d a = view l d a := by
  have h0 := view_drop (d := d) (a := a) [] q0 _ hp a0
  have hp1 : (q1 :: q2 :: q3 :: q4 :: l).Pairwise Apart := (List.pairwise_cons.mp hp).2
  have h1 := view_drop (d := d) (a := a) [] q1 _ hp1 a1
  have hp2 : (q2 :: q3 :: q4 :: l).Pairwise Apart := (List.pairwise_cons.mp hp1).2
  have h2 := view_drop (d := d) (a := a) [] q2 _ hp2 a2
  have hp3 : (q3 :: q4 :: l).Pairwise Apart := (List.pairwise_cons.mp hp2).2
  have h3 := view_drop (d := d) (a := a) [] q3 _ hp3 a3
  have hp4 : (q4 :: l).Pairwise Apart := (List.pairwise_cons.mp hp3).2
  have h4 := view_drop (d := d) (a := a) [] q4 _ hp4 a4
  simp only [List.nil_append] at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]

theorem bs_native_of_ctx [Kraken.WellFormedLayout bs] (h : CtxSpec) : BsNative bs.toExecutable := by
  intro s ra sa R elen level n res outs hpc hrdi hret hlen hptr hel hlv hn hlens hholds hpair hstruct hslot
    hsmall hon
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rfl⟩ :
      ∃ r0 r1 r2 r3 r4 r5 r6 r7 r8, R = [r0, r1, r2, r3, r4, r5, r6, r7, r8] := by
    match R, hlen with
    | [r0, r1, r2, r3, r4, r5, r6, r7, r8], _ => exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rfl⟩
  simp only [List.map_cons, List.map_nil, lengths, List.cons.injEq] at hlens
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hlens
  unfold onBytes at hon
  split at hon
  rotate_left
  · cases hon
  rename_i P st hd
  obtain ⟨⟨r, st'⟩, hrun, he⟩ := Option.map_eq_some_iff.mp hon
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
  generalize hPdef : Par.mk n.toInt.toNat level.toInt elen.toInt.toNat (uAt 8 (regionBytes r0))
    (sAt 4 (regionBytes r1)) (sAt 4 (regionBytes r2)) (sAt 4 (regionBytes r3)) (sAt 4 (regionBytes r4)) = P
    at hrun hon dom ⊢
  generalize hst : St.mk (sAt 4 (regionBytes r5)) (sAt 4 (regionBytes r6)) (sAt 4 (regionBytes r7))
    (sAt 4 (regionBytes r8)) = st at hrun
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPe : P.elen = elen.toInt.toNat := by rw [← hPdef]
  rw [← hPn] at e0 e1 e3 e4 e5 e6 e7 e8
  rw [← hPe] at e2
  have hL : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8], r.2.1 < 2 ^ 64 := hsmall
  have pw := List.pairwise_iff_getElem.mp hpair
  let E : Ctx := ⟨sa, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, P, data⟩
  have shapeE : ∀ s, (E.regions s).map shape = [r5, r6, r7, r8].map shape := by
    intro s
    simp only [Ctx.regions, List.map_cons, List.map_nil, shape, E, e5, e6, e7, e8]
  have sub : [r5, r6, r7, r8].Sublist [r0, r1, r2, r3, r4, r5, r6, r7, r8] := by
    repeat (first | exact List.Sublist.slnil | apply List.Sublist.cons₂ | apply List.Sublist.cons)
  have apartE : ∀ s, (E.regions s).Pairwise Apart := fun s => pairwise_of_shape (hpair.sublist sub) (shapeE s)
  -- the written regions are apart from the read-only ones
  have away : ∀ r ∈ [r5, r6, r7, r8], ∀ a, Inside r.1 r.2.1 a →
      ¬ Inside r0.1 r0.2.1 a ∧ ¬ Inside r1.1 r1.2.1 a ∧ ¬ Inside r2.1 r2.2.1 a ∧
        ¬ Inside r3.1 r3.2.1 a ∧ ¬ Inside r4.1 r4.2.1 a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) a ha
    · exact ⟨fun h0 => pw 0 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 3 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 4 5 (by simp) (by simp) (by decide) a h0 ha⟩
    · exact ⟨fun h0 => pw 0 6 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 6 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 6 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 3 6 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 4 6 (by simp) (by simp) (by decide) a h0 ha⟩
    · exact ⟨fun h0 => pw 0 7 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 7 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 7 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 3 7 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 4 7 (by simp) (by simp) (by decide) a h0 ha⟩
    · exact ⟨fun h0 => pw 0 8 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 8 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 8 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 3 8 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 4 8 (by simp) (by simp) (by decide) a h0 ha⟩
  have memE : ∀ s, ∀ r ∈ E.regions s, ∃ r' ∈ [r5, r6, r7, r8], r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
    intro s r hr
    have : shape r ∈ (E.regions s).map shape := List.mem_map_of_mem hr
    rw [shapeE] at this
    obtain ⟨r', hr', e⟩ := List.mem_map.mp this
    simp only [shape, Prod.mk.injEq] at e
    exact ⟨r', hr', e.1.symm, e.2.symm⟩
  have sub' : ∀ r ∈ [r5, r6, r7, r8], r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8] := fun r hr => sub.subset hr
  have ok : E.Ok := by
    refine ⟨dom.n_lt, ?_, ?_, apartE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · have := hsmall r2 (by simp); dsimp only [E]; omega
    · dsimp only [E]; rw [← hPdef]
      exact ⟨by have := BitVec.le_toInt level; simpa using this, by have := @BitVec.toInt_lt 32 level; simpa using this⟩
    · intro a fa s r hr hin
      obtain ⟨r', hr', e1', e2'⟩ := memE s r hr
      rw [e1', e2'] at hin
      rcases fa with f | f | f | f | f | f | f
      · exact hstruct r' (sub' r' hr') a hin f
      · exact (away r' hr' a hin).1 (by show Inside r0.1 r0.2.1 a; rw [e0]; exact f)
      · exact (away r' hr' a hin).2.1 (by show Inside r1.1 r1.2.1 a; rw [e1]; exact f)
      · exact (away r' hr' a hin).2.2.1 (by show Inside r2.1 r2.2.1 a; rw [e2]; exact f)
      · exact (away r' hr' a hin).2.2.2.1 (by show Inside r3.1 r3.2.1 a; rw [e3]; exact f)
      · exact (away r' hr' a hin).2.2.2.2 (by show Inside r4.1 r4.2.1 a; rw [e4]; exact f)
      · have := hslot r' (sub' r' hr') a hin
        dsimp only at this
        dsimp only [E] at f
        simp only [Inside] at f
        omega
    · have := hptr 0 (by decide); simpa using this
    · exact hptr 1 (by decide)
    · exact hptr 2 (by decide)
    · exact hptr 3 (by decide)
    · exact hptr 4 (by decide)
    · exact hptr 5 (by decide)
    · exact hptr 6 (by decide)
    · exact hptr 7 (by decide)
    · exact hptr 8 (by decide)
    · dsimp only [E]; rw [hlv, ← hPdef, toNat_emod]
    · dsimp only [E]; rw [hn, hPn, toNat_of_nonneg n hc.2]
    · intro x hx
      dsimp only [E] at hx ⊢
      have := word_load hholds hpair (k := 0) (by simp) (i := x)
        (by show 8 * x + 8 ≤ r0.2.1; rw [e0]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [uAt8 _ _ (regionBytes_lt r0)]
    · intro x hx
      dsimp only [E] at hx ⊢
      have := int_load hholds hpair (k := 1) (by simp) (i := x)
        (by show 4 * x + 4 ≤ r1.2.1; rw [e1]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro p hp
      dsimp only [E] at hp ⊢
      have := int_load hholds hpair (k := 2) (by simp) (i := p)
        (by show 4 * p + 4 ≤ r2.2.1; rw [e2]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro x hx
      dsimp only [E] at hx ⊢
      have := int_load hholds hpair (k := 3) (by simp) (i := x)
        (by show 4 * x + 4 ≤ r3.2.1; rw [e3]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro x hx
      dsimp only [E] at hx ⊢
      have := int_load hholds hpair (k := 4) (by simp) (i := x)
        (by show 4 * x + 4 ≤ r4.2.1; rw [e4]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro x
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [uAt8 _ _ (regionBytes_lt r0)]
      exact BitVec.isLt _
    · intro x
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [sAt4]
      exact intAt_range _ (regionBytes_lt r1) x
    · intro x _
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [sAt4]
      exact intAt_range _ (regionBytes_lt r4) x
  have agree : ∀ k (hk : k < 9), ∀ a, Inside [r0, r1, r2, r3, r4, r5, r6, r7, r8][k].1
      [r0, r1, r2, r3, r4, r5, r6, r7, r8][k].2.1 a →
      data.dmem[a]? = some ([r0, r1, r2, r3, r4, r5, r6, r7, r8][k].2.2
        (a - [r0, r1, r2, r3, r4, r5, r6, r7, r8][k].1).toNat) := fun k hk a ha => by
    rw [hholds a]; exact view_inside hpair (k := k) (by simpa using hk) ha
  have img : E.Img st data.dmem := by
    intro a
    rw [hholds a, view_drop5 _ _ _ _ _ _ hpair (agree 0 (by decide)) (agree 1 (by decide))
      (agree 2 (by decide)) (agree 3 (by decide)) (agree 4 (by decide)) a]
    apply view_congr
    simp only [Ctx.regions, AllSame, E]
    refine ⟨⟨rfl, e5, fun j hj => ?_⟩, ⟨rfl, e6, fun j hj => ?_⟩, ⟨rfl, e7, fun j hj => ?_⟩,
      ⟨rfl, e8, fun j hj => ?_⟩, trivial⟩
    · exact (ib_region r5 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r6 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r7 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r8 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
  have key := h E st st' r ra ok hrdi hret img hrun
  refine eventually_weaken _ _ _ _ ?_ key
  rintro u ⟨hpc, hrax, hrsp, hregs, hdf, himg⟩
  refine ⟨hpc, hrax, hrsp, hregs, hdf, ?_⟩
  have hW : written [r0, r1, r2, r3, r4, r5, r6, r7, r8]
      (encode P st' (List.map regionBytes [r0, r1, r2, r3, r4, r5, r6, r7, r8])) =
      [(r0.1, r0.2.1, fun j => UInt8.ofNat ((regionBytes r0).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((regionBytes r1).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((regionBytes r2).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((regionBytes r3).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((regionBytes r4).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w1 P.n).getD j 0)),
      (r6.1, r6.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w2 P.n).getD j 0)),
      (r7.1, r7.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w3 P.n).getD j 0)),
      (r8.1, r8.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w4 P.n).getD j 0))] := by
    simp only [written, encode, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.getD_cons_succ, List.getD_cons_zero, arr4]
  rw [hW]
  intro a
  rw [himg a]
  have pW := pairwise_of_shape hpair (rs' := [(r0.1, r0.2.1, fun j => UInt8.ofNat ((regionBytes r0).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((regionBytes r1).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((regionBytes r2).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((regionBytes r3).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((regionBytes r4).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w1 P.n).getD j 0)),
      (r6.1, r6.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w2 P.n).getD j 0)),
      (r7.1, r7.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w3 P.n).getD j 0)),
      (r8.1, r8.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.w4 P.n).getD j 0))]) (by simp [shape])
  have ro : ∀ (q : Region) (k : Nat) (hk : k < 9), q = [r0, r1, r2, r3, r4, r5, r6, r7, r8][k] →
      ∀ a, Inside q.1 q.2.1 a → data.dmem[a]? = some (UInt8.ofNat ((regionBytes q).getD (a - q.1).toNat 0)) := by
    intro q k hk e a ha
    rw [agree k hk a (by rw [← e]; exact ha), ← e, regionBytes_getD q ha, UInt8.ofNat_toNat]
  rw [view_drop5 _ _ _ _ _ _ pW (ro r0 0 (by decide) rfl) (ro r1 1 (by decide) rfl) (ro r2 2 (by decide) rfl)
    (ro r3 3 (by decide) rfl) (ro r4 4 (by decide) rfl) a]
  apply view_congr
  simp only [Ctx.regions, AllSame, E]
  refine ⟨⟨rfl, e5.symm, fun j hj => ?_⟩, ⟨rfl, e6.symm, fun j hj => ?_⟩, ⟨rfl, e7.symm, fun j hj => ?_⟩,
    ⟨rfl, e8.symm, fun j hj => ?_⟩, trivial⟩
  all_goals dsimp only at hj ⊢
  all_goals rw [ib, ints_getD _ _ _ hj]

end NautyVerified.Hybrid.BsAsm
