import SgSpec

/-!
# `CtxSpec` gives the byte-level contract `SgNative`

`sg_native_of_ctx`: from the hypotheses of `SgNative` it builds the context `E` (the
struct address, the region bases, the model's read-only inputs, the entry data) and the
model state `st` decoded from the region bytes, shows `E.Ok` and `E.Img st`, applies
`CtxSpec`, and reads the written regions back from `E.Img st'`. It follows
`CellsSpecProof.cells_native_of_ctx`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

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

private theorem hb_region (r : Region) (f : Nat → Int) {j : Nat} (h2 : 2 * (j / 2) + 2 ≤ r.2.1)
    (hf : f (j / 2) = sAt 2 (regionBytes r) (j / 2)) : hb f j = r.2.2 j := by
  rw [hb, hf, hByte_sAt2 _ (regionBytes_lt r) _ _ (by rw [regionBytes_length]; exact h2)
    (Nat.mod_lt _ (by decide)), show 2 * (j / 2) + j % 2 = j by omega, regionBytes_getD r (by omega),
    UInt8.ofNat_toNat]

private theorem wb_region (r : Region) (f : Nat → BitVec 64) {j : Nat} (h8 : 8 * (j / 8) + 8 ≤ r.2.1)
    (hf : f (j / 8) = RefineCells.wordAt (regionBytes r) (j / 8)) : wb f j = r.2.2 j := by
  rw [wb, hf, wordByte_wordAt _ (regionBytes_lt r) _ _ (by rw [regionBytes_length]; exact h8)
    (Nat.mod_lt _ (by decide)), show 8 * (j / 8) + j % 8 = j by omega, regionBytes_getD r (by omega),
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

private theorem toInt_ne_zero (x : BitVec 32) : (x.toInt ≠ 0) ↔ (x ≠ 0) := by
  constructor
  · intro h e; apply h; rw [e]; rfl
  · intro h e; apply h; apply BitVec.eq_of_toInt_eq; rw [e]; rfl

/-! ## The tail -/

private theorem flatMap_range_succ {β : Type} (g : Nat → List β) (k : Nat) :
    (List.range (k + 1)).flatMap g = g 0 ++ (List.range k).flatMap (fun i => g (i + 1)) := by
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

private theorem tail_bytes (s : St) :
    sBytes 4 s.numcells ++ sBytes 4 s.mv1 ++ sBytes 4 s.mv2 ++ RefineCells.ints s.stk 80 =
      RefineCells.ints (tailf s) 83 := by
  unfold RefineCells.ints
  rw [flatMap_range_succ, flatMap_range_succ, flatMap_range_succ]
  simp only [tailf, sBytes4, List.append_assoc]
  rfl

private theorem zeros_flatMap : ∀ k : Nat,
    (List.range k).flatMap (fun _ => RefineCells.intBytes 0) = List.replicate (4 * k) 0
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, zeros_flatMap k, show 4 * (k + 1) = 4 * k + 4 by omega,
      ← List.replicate_append_replicate]
    rfl

/-- The tail with `bm`'s 512 zero bytes is `tailf`'s 211 `int`s. -/
private theorem tail_bm (s : St) :
    RefineCells.ints (tailf s) 83 ++ List.replicate 512 0 = RefineCells.ints (tailf s) 211 := by
  unfold RefineCells.ints
  rw [show 211 = 83 + 128 from rfl, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  rw [show (fun i => RefineCells.intBytes (tailf s (83 + i))) = (fun _ => RefineCells.intBytes 0) from
    funext fun i => by simp only [tailf]; rw [if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)], zeros_flatMap]

/-- An `int` of `bm`'s zero bytes. -/
private theorem intAt_bm (bs : List Nat) (hz : bs.drop 332 = List.replicate 512 0) (i : Nat) (hi : 83 ≤ i)
    (hi' : i < 211) : RefineCells.intAt bs i = 0 := by
  have : (bs.drop (4 * i)).take 4 = [0, 0, 0, 0] := by
    rw [show 4 * i = 332 + (4 * i - 332) by omega, ← List.drop_drop, hz, List.drop_replicate,
      List.take_replicate, show min 4 (512 - (4 * i - 332)) = 4 by omega]
    rfl
  simp only [RefineCells.intAt, this]
  rfl

/-! ## The bridge -/

theorem sg_native_of_ctx [Kraken.WellFormedLayout sg] (h : CtxSpec) : SgNative sgProgram.toExecutable := by
  intro s ra sa R vm1sz vm2sz elen lc level n m na init lc' outs hpc hrdi hret hlen hptr h12 h96 h104 h112
    h120 h128 h132 h136 h140 h144 hlens hholds hpair hstruct hslot hsmall hon
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, rfl⟩ :
      ∃ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12,
        R = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] := by
    match R, hlen with
    | [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12], _ =>
      exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, rfl⟩
  simp only [List.map_cons, List.map_nil, lengths, List.cons.injEq] at hlens
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, -⟩ := hlens
  unfold onBytes at hon
  split at hon
  rotate_left
  · cases hon
  rename_i P st hd
  obtain ⟨st', hrun, he⟩ := Option.map_eq_some_iff.mp hon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have dom : Dom P st := by
    unfold run at hrun; split at hrun
    · assumption
    · cases hrun
  simp only [List.map_cons, List.map_nil, decode] at hd
  split at hd
  rotate_left
  · cases hd
  rename_i hc
  have hz : (regionBytes r12).drop 332 = List.replicate 512 0 := hc.2.2.2.2.2.2.2
  cases hd
  obtain ⟨data, pc⟩ := s
  simp only at hpc
  subst hpc
  generalize hPdef : Par.mk n.toInt.toNat m.toInt.toNat level.toInt (init.toInt ≠ 0) vm1sz.toInt.toNat
    vm2sz.toInt.toNat elen.toInt.toNat (uAt 8 (regionBytes r3)) (sAt 4 (regionBytes r4))
    (sAt 4 (regionBytes r5)) = P at hrun hon dom ⊢
  generalize hst : St.mk (sAt 4 (regionBytes r0)) (sAt 4 (regionBytes r1)) (wordAt (regionBytes r2))
    (sAt 4 (regionBytes r6)) (sAt 4 (regionBytes r7)) (sAt 4 (regionBytes r8)) (sAt 4 (regionBytes r9))
    (sAt 2 (regionBytes r10)) (sAt 2 (regionBytes r11)) (fun i => sAt 4 (regionBytes r12) (i + 3))
    (sAt 4 (regionBytes r12) 0) (sAt 4 (regionBytes r12) 1) (sAt 4 (regionBytes r12) 2) na.toInt.toNat
    lc.toInt.toNat = st at hrun dom
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPm : P.m = m.toInt.toNat := by rw [← hPdef]
  have hP1 : P.vm1sz = vm1sz.toInt.toNat := by rw [← hPdef]
  have hP2 : P.vm2sz = vm2sz.toInt.toNat := by rw [← hPdef]
  have hPe : P.elen = elen.toInt.toNat := by rw [← hPdef]
  rw [← hPn] at e0 e1 e3 e4 e6 e7 e8 e9
  rw [← hPm] at e2
  rw [← hP1] at e10
  rw [← hP2] at e11
  rw [← hPe] at e5
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at h12
  have hL : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12], r.2.1 < 2 ^ 64 := hsmall
  have pw := List.pairwise_iff_getElem.mp hpair
  let E : Ctx := ⟨sa, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1, r10.1, r11.1, init, P, data⟩
  have shapeE : ∀ s, (E.regions s).map shape = [r0, r1, r2, r6, r7, r8, r9, r10, r11, r12].map shape := by
    intro s
    simp only [Ctx.regions, List.map_cons, List.map_nil, shape, E, e0, e1, e2, e6, e7, e8, e9, e10, e11,
      e12, h12]
  have sub : [r0, r1, r2, r6, r7, r8, r9, r10, r11, r12].Sublist
      [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] := by
    repeat (first | exact List.Sublist.slnil | apply List.Sublist.cons₂ | apply List.Sublist.cons)
  have apartE : ∀ s, (E.regions s).Pairwise Apart := fun s => pairwise_of_shape (hpair.sublist sub) (shapeE s)
  -- the written regions are apart from the graph
  have away : ∀ r ∈ [r0, r1, r2, r6, r7, r8, r9, r10, r11, r12], ∀ a, Inside r.1 r.2.1 a →
      ¬ Inside r3.1 r3.2.1 a ∧ ¬ Inside r4.1 r4.2.1 a ∧ ¬ Inside r5.1 r5.2.1 a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) a ha
    · exact ⟨fun h3 => pw 0 3 (by simp) (by simp) (by decide) a ha h3, fun h4 => pw 0 4 (by simp) (by simp) (by decide) a ha h4,
        fun h5 => pw 0 5 (by simp) (by simp) (by decide) a ha h5⟩
    · exact ⟨fun h3 => pw 1 3 (by simp) (by simp) (by decide) a ha h3, fun h4 => pw 1 4 (by simp) (by simp) (by decide) a ha h4,
        fun h5 => pw 1 5 (by simp) (by simp) (by decide) a ha h5⟩
    · exact ⟨fun h3 => pw 2 3 (by simp) (by simp) (by decide) a ha h3, fun h4 => pw 2 4 (by simp) (by simp) (by decide) a ha h4,
        fun h5 => pw 2 5 (by simp) (by simp) (by decide) a ha h5⟩
    · exact ⟨fun h3 => pw 3 6 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 6 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 6 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 7 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 7 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 7 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 8 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 8 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 8 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 9 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 9 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 9 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 10 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 10 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 10 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 11 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 11 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 11 (by simp) (by simp) (by decide) a h5 ha⟩
    · exact ⟨fun h3 => pw 3 12 (by simp) (by simp) (by decide) a h3 ha, fun h4 => pw 4 12 (by simp) (by simp) (by decide) a h4 ha,
        fun h5 => pw 5 12 (by simp) (by simp) (by decide) a h5 ha⟩
  have memE : ∀ s, ∀ r ∈ E.regions s, ∃ r' ∈ [r0, r1, r2, r6, r7, r8, r9, r10, r11, r12],
      r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
    intro s r hr
    have : shape r ∈ (E.regions s).map shape := List.mem_map_of_mem hr
    rw [shapeE] at this
    obtain ⟨r', hr', e⟩ := List.mem_map.mp this
    simp only [shape, Prod.mk.injEq] at e
    exact ⟨r', hr', e.1.symm, e.2.symm⟩
  have sub' : ∀ r ∈ [r0, r1, r2, r6, r7, r8, r9, r10, r11, r12],
      r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] := fun r hr => sub.subset hr
  have ok : E.Ok := by
    refine ⟨dom.n_pos, dom.n_le, dom.m_lt, dom.vm1sz, dom.vm2sz, ?_, ?_, ?_, ?_, ?_, apartE, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hsmall r10 (by simp); dsimp only [E]; omega
    · have := hsmall r11 (by simp); dsimp only [E]; omega
    · have := hsmall r5 (by simp); dsimp only [E]; omega
    · dsimp only [E]; rw [← hPdef]
      exact ⟨by have := BitVec.le_toInt level; simpa using this, by have := @BitVec.toInt_lt 32 level; simpa using this⟩
    · dsimp only [E]; rw [← hPdef]
      exact decide_eq_decide.mpr (toInt_ne_zero init)
    · intro a fa s r hr hin
      obtain ⟨r', hr', e1', e2'⟩ := memE s r hr
      rw [e1', e2'] at hin
      rcases fa with f | f | f | f | f
      · exact hstruct r' (sub' r' hr') a hin f
      · exact (away r' hr' a hin).1 (by show Inside r3.1 r3.2.1 a; rw [e3]; exact f)
      · exact (away r' hr' a hin).2.1 (by show Inside r4.1 r4.2.1 a; rw [e4]; exact f)
      · exact (away r' hr' a hin).2.2 (by show Inside r5.1 r5.2.1 a; rw [e5]; exact f)
      · have := hslot r' (sub' r' hr') a hin
        dsimp only at this
        dsimp only [E] at f
        simp only [Inside] at f
        omega
    · exact hptr 0 (by decide)
    · exact hptr 1 (by decide)
    · exact hptr 2 (by decide)
    · exact hptr 3 (by decide)
    · exact hptr 4 (by decide)
    · exact hptr 5 (by decide)
    · exact hptr 6 (by decide)
    · exact hptr 7 (by decide)
    · exact hptr 8 (by decide)
    · exact hptr 9 (by decide)
    · exact hptr 10 (by decide)
    · exact hptr 11 (by decide)
    · dsimp only [E]; rw [h96, hP1, toNat_of_nonneg vm1sz hc.1]
    · dsimp only [E]; rw [h104, hP2, toNat_of_nonneg vm2sz hc.2.1]
    · dsimp only [E]; rw [h128, ← hPdef, toNat_emod]
    · dsimp only [E]; rw [h132, hPn, toNat_of_nonneg n hc.2.2.2.2.1]
    · exact h144
    · intro x hx
      dsimp only [E] at hx ⊢
      have := word_load hholds hpair (k := 3) (by simp) (i := x)
        (by show 8 * x + 8 ≤ r3.2.1; rw [e3]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [uAt8 _ _ (regionBytes_lt r3)]
    · intro x hx
      dsimp only [E] at hx ⊢
      have := int_load hholds hpair (k := 4) (by simp) (i := x)
        (by show 4 * x + 4 ≤ r4.2.1; rw [e4]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro p hp
      dsimp only [E] at hp ⊢
      have := int_load hholds hpair (k := 5) (by simp) (i := p)
        (by show 4 * p + 4 ≤ r5.2.1; rw [e5]; omega) (hL _ (by simp))
      rw [← hPdef]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this]; dsimp only; rw [sAt4]
    · intro x
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [sAt4]
      have := le_take_lt _ (regionBytes_lt r4) (4 * x) 4
      simp only [RefineCells.intAt]; split <;> omega
    · intro x
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [sAt4]
      have := le_take_lt _ (regionBytes_lt r5) (4 * x) 4
      simp only [RefineCells.intAt]; split <;> omega
    · intro x
      dsimp only [E]; rw [← hPdef]; dsimp only; rw [uAt8 _ _ (regionBytes_lt r3)]
      exact BitVec.isLt _
  have agree : ∀ k (hk : k < 13), ∀ a, Inside [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12][k].1
      [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12][k].2.1 a →
      data.dmem[a]? = some ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12][k].2.2
        (a - [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12][k].1).toNat) := fun k hk a ha => by
    rw [hholds a]; exact view_inside hpair (k := k) (by simpa using hk) ha
  -- dropping the read-only regions from a view with the shape of `R`
  have drop : ∀ (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : Region),
      [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12].Pairwise Apart →
      (∀ a, Inside q3.1 q3.2.1 a → data.dmem[a]? = some (q3.2.2 (a - q3.1).toNat)) →
      (∀ a, Inside q4.1 q4.2.1 a → data.dmem[a]? = some (q4.2.2 (a - q4.1).toNat)) →
      (∀ a, Inside q5.1 q5.2.1 a → data.dmem[a]? = some (q5.2.2 (a - q5.1).toNat)) →
      ∀ a, view [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12] (data.dmem[·]?) a =
        view [q0, q1, q2, q6, q7, q8, q9, q10, q11, q12] (data.dmem[·]?) a := by
    intro q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 hp a3 a4 a5 a
    have d3 := view_drop (d := fun x => data.dmem[x]?) (a := a) [q0, q1, q2] q3
      [q4, q5, q6, q7, q8, q9, q10, q11, q12] hp a3
    have hp' : ([q0, q1, q2] ++ q4 :: [q5, q6, q7, q8, q9, q10, q11, q12]).Pairwise Apart := by
      refine List.Pairwise.sublist ?_ hp
      repeat (first | exact List.Sublist.slnil | apply List.Sublist.cons₂ | apply List.Sublist.cons)
    have d4 := view_drop (d := fun x => data.dmem[x]?) (a := a) [q0, q1, q2] q4
      [q5, q6, q7, q8, q9, q10, q11, q12] hp' a4
    have hp'' : ([q0, q1, q2] ++ q5 :: [q6, q7, q8, q9, q10, q11, q12]).Pairwise Apart := by
      refine List.Pairwise.sublist ?_ hp
      repeat (first | exact List.Sublist.slnil | apply List.Sublist.cons₂ | apply List.Sublist.cons)
    have d5 := view_drop (d := fun x => data.dmem[x]?) (a := a) [q0, q1, q2] q5
      [q6, q7, q8, q9, q10, q11, q12] hp'' a5
    simp only [List.cons_append, List.nil_append] at d3 d4 d5
    rw [d3, d4, d5]
  have img : E.Img st data.dmem := by
    intro a
    rw [hholds a, drop _ _ _ _ _ _ _ _ _ _ _ _ _ hpair (agree 3 (by decide)) (agree 4 (by decide))
      (agree 5 (by decide)) a]
    apply view_congr
    simp only [Ctx.regions, AllSame, E]
    refine ⟨⟨rfl, e0, fun j hj => ?_⟩, ⟨rfl, e1, fun j hj => ?_⟩, ⟨rfl, e2, fun j hj => ?_⟩,
      ⟨rfl, e6, fun j hj => ?_⟩, ⟨rfl, e7, fun j hj => ?_⟩, ⟨rfl, e8, fun j hj => ?_⟩,
      ⟨rfl, e9, fun j hj => ?_⟩, ⟨rfl, e10, fun j hj => ?_⟩, ⟨rfl, e11, fun j hj => ?_⟩,
      ⟨h12, e12, fun j hj => ?_⟩, trivial⟩
    · exact (ib_region r0 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r1 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (wb_region r2 _ (by omega) (by rw [← hst]; exact wordAt_eq _ _)).symm
    · exact (ib_region r6 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r7 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r8 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (ib_region r9 _ (by omega) (by rw [← hst]; exact sAt4 _ _)).symm
    · exact (hb_region r10 _ (by omega) (by rw [← hst])).symm
    · exact (hb_region r11 _ (by omega) (by rw [← hst])).symm
    · refine (ib_region r12 _ (by omega) ?_).symm
      rw [← hst, ← sAt4]
      simp only [tailf]
      split
      · rename_i e; rw [e]
      · split
        · rename_i e; rw [e]
        · split
          · rename_i e; rw [e]
          · split
            · congr 1; omega
            · rw [sAt4, intAt_bm _ hz _ (by omega) (by omega)]
  have rng : Ranged E.P st := by
    have i32 : ∀ r : Region, ∀ i, I32 (sAt 4 (regionBytes r) i) := fun r i => by
      rw [sAt4]; exact intAt_range _ (regionBytes_lt r) i
    have i16 : ∀ r : Region, ∀ i, I16 (sAt 2 (regionBytes r) i) := fun r i =>
      sAt2_range _ (regionBytes_lt r) i
    rw [← hst]
    exact ⟨fun i _ => i32 _ _, fun i _ => i32 _ _, fun i _ => i32 _ _, fun i _ => i32 _ _,
      fun i _ => i32 _ _, fun i _ => i32 _ _, fun i _ => i16 _ _, fun i _ => i16 _ _, i32 _ _, i32 _ _,
      i32 _ _, fun i _ => i32 _ _⟩
  have wide : Wide st := by
    have i32 : ∀ r : Region, ∀ i, I32 (sAt 4 (regionBytes r) i) := fun r i => by
      rw [sAt4]; exact intAt_range _ (regionBytes_lt r) i
    have i16 : ∀ r : Region, ∀ i, I16 (sAt 2 (regionBytes r) i) := fun r i =>
      sAt2_range _ (regionBytes_lt r) i
    rw [← hst]
    exact ⟨fun _ => i32 _ _, fun _ => i32 _ _, fun _ => i32 _ _, fun _ => i32 _ _, fun _ => i32 _ _,
      fun _ => i32 _ _, fun _ => i16 _ _, fun _ => i16 _ _, fun _ => i32 _ _⟩
  have hlc : Mem.loadInt data.dmem (sa + 120) 8 = some (st.longcode : Int) := by
    rw [h120, ← hst, toNat_of_nonneg lc hc.2.2.2.1]
  have hna : Mem.loadInt data.dmem (sa + 140) 4 = some (st.nactive : Int) := by
    rw [h140, ← hst, toNat_of_nonneg na hc.2.2.2.2.2.2.1]
  have key := h E st st' ra ok hrdi hret img rng wide hlc hna hrun
  refine eventually_weaken _ _ _ _ ?_ key
  rintro u ⟨hpc, hrax, hrsp, hregs, hdf, himg⟩
  refine ⟨hpc, hrax, hrsp, hregs, hdf, ?_⟩
  have hW : written [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
      (encode P st' (List.map regionBytes [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12])) =
      [(r0.1, r0.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.lab P.n).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.ptn P.n).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((RefineCells.words st'.active P.m).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((regionBytes r3).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((regionBytes r4).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((regionBytes r5).getD j 0)),
      (r6.1, r6.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.cst P.n).getD j 0)),
      (r7.1, r7.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.act P.n).getD j 0)),
      (r8.1, r8.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.hits P.n).getD j 0)),
      (r9.1, r9.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.hcl P.n).getD j 0)),
      (r10.1, r10.2.1, fun j => UInt8.ofNat ((arr 2 st'.vm1 P.vm1sz).getD j 0)),
      (r11.1, r11.2.1, fun j => UInt8.ofNat ((arr 2 st'.vm2 P.vm2sz).getD j 0)),
      (r12.1, r12.2.1, fun j => UInt8.ofNat ((RefineCells.ints (tailf st') 211).getD j 0))] := by
    simp only [written, encode, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      List.getD_cons_succ, List.getD_cons_zero, arr4, words_eq, tail_bytes, hz, tail_bm]
  rw [hW]
  intro a
  rw [himg a]
  have pW := pairwise_of_shape hpair (rs' := [(r0.1, r0.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.lab P.n).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.ptn P.n).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((RefineCells.words st'.active P.m).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((regionBytes r3).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((regionBytes r4).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((regionBytes r5).getD j 0)),
      (r6.1, r6.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.cst P.n).getD j 0)),
      (r7.1, r7.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.act P.n).getD j 0)),
      (r8.1, r8.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.hits P.n).getD j 0)),
      (r9.1, r9.2.1, fun j => UInt8.ofNat ((RefineCells.ints st'.hcl P.n).getD j 0)),
      (r10.1, r10.2.1, fun j => UInt8.ofNat ((arr 2 st'.vm1 P.vm1sz).getD j 0)),
      (r11.1, r11.2.1, fun j => UInt8.ofNat ((arr 2 st'.vm2 P.vm2sz).getD j 0)),
      (r12.1, r12.2.1, fun j => UInt8.ofNat ((RefineCells.ints (tailf st') 211).getD j 0))]) (by simp [shape])
  have ro : ∀ (r : Region) (k : Nat) (hk : k < 13), r = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12][k] →
      ∀ a, Inside r.1 r.2.1 a → data.dmem[a]? = some (UInt8.ofNat ((regionBytes r).getD (a - r.1).toNat 0)) := by
    intro r k hk e a ha
    rw [agree k hk a (by rw [← e]; exact ha), ← e, regionBytes_getD r ha, UInt8.ofNat_toNat]
  rw [drop _ _ _ _ _ _ _ _ _ _ _ _ _ pW (ro r3 3 (by decide) rfl) (ro r4 4 (by decide) rfl)
    (ro r5 5 (by decide) rfl) a]
  apply view_congr
  simp only [Ctx.regions, AllSame, E]
  refine ⟨⟨rfl, e0.symm, fun j hj => ?_⟩, ⟨rfl, e1.symm, fun j hj => ?_⟩, ⟨rfl, e2.symm, fun j hj => ?_⟩,
    ⟨rfl, e6.symm, fun j hj => ?_⟩, ⟨rfl, e7.symm, fun j hj => ?_⟩, ⟨rfl, e8.symm, fun j hj => ?_⟩,
    ⟨rfl, e9.symm, fun j hj => ?_⟩, ⟨rfl, e10.symm, fun j hj => ?_⟩, ⟨rfl, e11.symm, fun j hj => ?_⟩,
    ⟨h12.symm, e12.symm, fun j hj => ?_⟩, trivial⟩
  all_goals dsimp only at hj ⊢
  · rw [ib, ints_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ hj]
  · rw [wb, words_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ hj]
  · rw [hb, arr2_getD _ _ _ hj]
  · rw [hb, arr2_getD _ _ _ hj]
  · rw [ib, ints_getD _ _ _ (by omega)]

end NautyVerified.Hybrid.SgAsm
