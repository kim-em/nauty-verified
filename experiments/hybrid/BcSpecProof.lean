import CellsBytes
import BcNative
import BcSpec

/-!
# `CtxSpec` gives the byte-level contract `BcNative`

`bc_native_of_ctx`: from the hypotheses of `BcNative` it builds the context `E` (the struct
address, the region bases, the model's read-only inputs, the entry data) and the model state
`st` decoded from the region bytes, shows `E.Ok` and `E.Img st`, applies `CtxSpec`, and reads
the written regions back from `E.Img st'`. It follows `TrivSpecProof.triv_native_of_ctx`; the
byte helpers are copies of that file's private ones.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (intAt wordAt intBytes ints words le leBytes)

set_option linter.deprecated false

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
    (hf : f (j / 4) = intAt (regionBytes r) (j / 4)) : ib f j = r.2.2 j := by
  rw [ib, hf, intByte_intAt _ (regionBytes_lt r) _ _ (by rw [regionBytes_length]; exact h4)
    (Nat.mod_lt _ (by decide)), show 4 * (j / 4) + j % 4 = j by omega, regionBytes_getD r (by omega),
    UInt8.ofNat_toNat]

private theorem wb_region (r : Region) (f : Nat → BitVec 64) {j : Nat} (h8 : 8 * (j / 8) + 8 ≤ r.2.1)
    (hf : f (j / 8) = wordAt (regionBytes r) (j / 8)) : wb f j = r.2.2 j := by
  rw [wb, hf, wordByte_wordAt _ (regionBytes_lt r) _ _ (by rw [regionBytes_length]; exact h8)
    (Nat.mod_lt _ (by decide)), show 8 * (j / 8) + j % 8 = j by omega, regionBytes_getD r (by omega),
    UInt8.ofNat_toNat]

private theorem intBytes_getD (v : Int) {j : Nat} (hj : j < 4) :
    (intBytes v).getD j 0 = intByte v j := by
  simp [intBytes, leBytes, intByte, List.getD_eq_getElem?_getD, hj]

private theorem le_ofBytes : ∀ l : List UInt8, ((le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l
  | [] => rfl
  | b :: l => by
    show ((b.toNat + 256 * le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l * 256 + (b.toNat : Int)
    rw [← le_ofBytes l]; omega

private theorem le_bound : ∀ l : List Nat, (∀ b ∈ l, b < 256) → le l < 256 ^ l.length
  | [] => fun _ => by simp [le]
  | b :: l => fun h => by
    have := le_bound l (fun x hx => h x (by simp [hx]))
    have := h b (by simp)
    simp only [le, List.length_cons, Nat.pow_succ]
    have : 256 * le l + 256 ≤ 256 * 256 ^ l.length := by omega
    rw [Nat.mul_comm (256 ^ l.length)]; omega

private theorem intAt_range (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i : Nat) :
    -2 ^ 31 ≤ intAt bs i ∧ intAt bs i < 2 ^ 31 := by
  have h := le_bound ((bs.drop (4 * i)).take 4)
    (fun b hb' => hb b (List.mem_of_mem_drop (List.mem_of_mem_take hb')))
  have hl : ((bs.drop (4 * i)).take 4).length ≤ 4 := by simp; omega
  have : 256 ^ ((bs.drop (4 * i)).take 4).length ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.pow_le_pow_right (n := 256) (by decide) hl) (by decide)
  unfold intAt
  dsimp only
  split <;> omega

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

private theorem toNat_emod (x : BitVec 32) : (x.toNat : Int) = x.toInt % 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

private theorem toNat_of_nonneg {w : Nat} (x : BitVec w) (h : 0 ≤ x.toInt) : (x.toNat : Int) = (x.toInt.toNat : Int) := by
  rw [Int.toNat_of_nonneg h, BitVec.toInt_eq_toNat_cond] at *
  have := x.isLt
  split at h <;> split <;> omega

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

/-! ## The bridge -/

/-- Dropping three leading regions whose bytes are the default's. -/
private theorem view_drop3 {d : BitVec 64 → Option UInt8} (q0 q1 q2 : Region) (l : List Region)
    (hp : (q0 :: q1 :: q2 :: l).Pairwise Apart)
    (a0 : ∀ a, Inside q0.1 q0.2.1 a → d a = some (q0.2.2 (a - q0.1).toNat))
    (a1 : ∀ a, Inside q1.1 q1.2.1 a → d a = some (q1.2.2 (a - q1.1).toNat))
    (a2 : ∀ a, Inside q2.1 q2.2.1 a → d a = some (q2.2.2 (a - q2.1).toNat)) (a : BitVec 64) :
    view (q0 :: q1 :: q2 :: l) d a = view l d a := by
  have h0 := view_drop (d := d) (a := a) [] q0 _ hp a0
  have hp1 : (q1 :: q2 :: l).Pairwise Apart := (List.pairwise_cons.mp hp).2
  have h1 := view_drop (d := d) (a := a) [] q1 _ hp1 a1
  have hp2 : (q2 :: l).Pairwise Apart := (List.pairwise_cons.mp hp1).2
  have h2 := view_drop (d := d) (a := a) [] q2 _ hp2 a2
  simp only [List.nil_append] at h0 h1 h2
  rw [h0, h1, h2]

theorem bc_native_of_ctx [Kraken.WellFormedLayout bc] (h : CtxSpec) : BcNative bc.toExecutable := by
  intro s ra sa R level m n res outs hpc hrdi hret hlen hptr hlv hm hn hlens hholds hpair hstruct hslot
    hsmall hon
  obtain ⟨r0, r1, r2, r3, r4, r5, rfl⟩ : ∃ r0 r1 r2 r3 r4 r5, R = [r0, r1, r2, r3, r4, r5] := by
    match R, hlen with
    | [r0, r1, r2, r3, r4, r5], _ => exact ⟨r0, r1, r2, r3, r4, r5, rfl⟩
  simp only [List.map_cons, List.map_nil, lengths, List.cons.injEq] at hlens
  obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := hlens
  unfold onBytesZ at hon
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
  generalize hPdef : Par.mk n.toInt.toNat m.toInt.toNat level.toInt (wordAt (regionBytes r0))
    (intAt (regionBytes r1)) (intAt (regionBytes r2)) = P at hrun hon dom ⊢
  generalize hst : St.mk (intAt (regionBytes r3)) (wordAt (regionBytes r4)) (intAt (regionBytes r5)) = st
    at hrun
  have hPn : P.n = n.toInt.toNat := by rw [← hPdef]
  have hPm : P.m = m.toInt.toNat := by rw [← hPdef]
  rw [← hPn] at e1 e2 e3 e5
  rw [← hPm] at e4
  rw [← hPm, ← hPn] at e0
  have hL : ∀ r ∈ [r0, r1, r2, r3, r4, r5], r.2.1 < 2 ^ 64 := fun r hr => by
    have := hsmall r hr; omega
  have pw := List.pairwise_iff_getElem.mp hpair
  let E : Ctx := ⟨sa, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, P, data⟩
  have shapeE : ∀ s, (E.regions s).map shape = [r3, r4, r5].map shape := by
    intro s
    simp only [Ctx.regions, List.map_cons, List.map_nil, shape, E, e3, e4, e5]
  have sub : [r3, r4, r5].Sublist [r0, r1, r2, r3, r4, r5] :=
    ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).trans (List.sublist_cons_self _ _)
  have apartE : ∀ s, (E.regions s).Pairwise Apart := fun s => pairwise_of_shape (hpair.sublist sub) (shapeE s)
  -- the written regions apart from the read-only ones
  have away : ∀ r ∈ [r3, r4, r5], ∀ a, Inside r.1 r.2.1 a →
      ¬ Inside r0.1 r0.2.1 a ∧ ¬ Inside r1.1 r1.2.1 a ∧ ¬ Inside r2.1 r2.2.1 a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) a ha
    · exact ⟨fun h0 => pw 0 3 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 3 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 3 (by simp) (by simp) (by decide) a h0 ha⟩
    · exact ⟨fun h0 => pw 0 4 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 4 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 4 (by simp) (by simp) (by decide) a h0 ha⟩
    · exact ⟨fun h0 => pw 0 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 1 5 (by simp) (by simp) (by decide) a h0 ha,
        fun h0 => pw 2 5 (by simp) (by simp) (by decide) a h0 ha⟩
  have memE : ∀ s, ∀ r ∈ E.regions s, ∃ r' ∈ [r3, r4, r5], r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
    intro s r hr
    have : shape r ∈ (E.regions s).map shape := List.mem_map_of_mem hr
    rw [shapeE] at this
    obtain ⟨r', hr', e⟩ := List.mem_map.mp this
    simp only [shape, Prod.mk.injEq] at e
    exact ⟨r', hr', e.1.symm, e.2.symm⟩
  have sub' : ∀ r ∈ [r3, r4, r5], r ∈ [r0, r1, r2, r3, r4, r5] := fun r hr => sub.subset hr
  have ok : E.Ok := by
    refine ⟨dom.n_pos, dom.n_le, dom.m_lt, ?_, apartE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [E]; rw [← hPdef]
      exact ⟨by have := BitVec.le_toInt level; simpa using this, by have := @BitVec.toInt_lt 32 level; simpa using this⟩
    · intro a fa s r hr hin
      obtain ⟨r', hr', e1', e2'⟩ := memE s r hr
      rw [e1', e2'] at hin
      rcases fa with f | f | f | f | f
      · exact hstruct r' (sub' r' hr') a hin f
      · exact (away r' hr' a hin).1 (by show Inside r0.1 r0.2.1 a; rw [e0]; exact f)
      · exact (away r' hr' a hin).2.1 (by show Inside r1.1 r1.2.1 a; rw [e1]; exact f)
      · exact (away r' hr' a hin).2.2 (by show Inside r2.1 r2.2.1 a; rw [e2]; exact f)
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
    · dsimp only [E]; rw [hlv, ← hPdef, toNat_emod]
    · dsimp only [E]; rw [hm, hPm, toNat_of_nonneg m hc.1]
    · dsimp only [E]; rw [hn, hPn, toNat_of_nonneg n hc.2]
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
    · intro k hk
      dsimp only [E] at hk ⊢
      have := int_load hholds hpair (k := 2) (by simp) (i := k)
        (by show 4 * k + 4 ≤ r2.2.1; rw [e2]; omega) (hL _ (by simp))
      rw [← hPdef]
      exact this
    · intro k _
      dsimp only [E]; rw [← hPdef]
      exact intAt_range _ (regionBytes_lt r2) k
  have agree : ∀ k (hk : k < 3), ∀ a, Inside [r0, r1, r2, r3, r4, r5][k].1 [r0, r1, r2, r3, r4, r5][k].2.1 a →
      data.dmem[a]? = some ([r0, r1, r2, r3, r4, r5][k].2.2 (a - [r0, r1, r2, r3, r4, r5][k].1).toNat) :=
    fun k hk a ha => by rw [hholds a]; exact view_inside hpair (k := k) (by simp; omega) ha
  have img : E.Img st data.dmem := by
    intro a
    rw [hholds a, view_drop3 _ _ _ _ hpair (agree 0 (by decide)) (agree 1 (by decide)) (agree 2 (by decide)) a]
    apply view_congr
    simp only [Ctx.regions, AllSame, E]
    refine ⟨⟨rfl, e3, fun j hj => ?_⟩, ⟨rfl, e4, fun j hj => ?_⟩, ⟨rfl, e5, fun j hj => ?_⟩, trivial⟩
    · exact (ib_region r3 _ (by omega) (by rw [← hst])).symm
    · exact (wb_region r4 _ (by omega) (by rw [← hst])).symm
    · exact (ib_region r5 _ (by omega) (by rw [← hst])).symm
  have key := h E st st' r ra ok hrdi hret img hrun
  refine eventually_weaken _ _ _ _ ?_ key
  rintro u ⟨hpc, hrax, hrsp, hregs, hdf, himg⟩
  refine ⟨hpc, hrax, hrsp, hregs, hdf, ?_⟩
  have hW : written [r0, r1, r2, r3, r4, r5]
      (encode P st' (List.map regionBytes [r0, r1, r2, r3, r4, r5])) =
      [(r0.1, r0.2.1, fun j => UInt8.ofNat ((regionBytes r0).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((regionBytes r1).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((regionBytes r2).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((ints st'.workperm P.n).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((words st'.workset P.m).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((ints st'.bucket P.n).getD j 0))] := rfl
  rw [hW]
  intro a
  rw [himg a]
  have pW := pairwise_of_shape hpair (rs' := [(r0.1, r0.2.1, fun j => UInt8.ofNat ((regionBytes r0).getD j 0)),
      (r1.1, r1.2.1, fun j => UInt8.ofNat ((regionBytes r1).getD j 0)),
      (r2.1, r2.2.1, fun j => UInt8.ofNat ((regionBytes r2).getD j 0)),
      (r3.1, r3.2.1, fun j => UInt8.ofNat ((ints st'.workperm P.n).getD j 0)),
      (r4.1, r4.2.1, fun j => UInt8.ofNat ((words st'.workset P.m).getD j 0)),
      (r5.1, r5.2.1, fun j => UInt8.ofNat ((ints st'.bucket P.n).getD j 0))]) (by simp [shape])
  have ag : ∀ q : Region, q ∈ [r0, r1, r2] → ∀ a, Inside q.1 q.2.1 a →
      data.dmem[a]? = some (UInt8.ofNat ((regionBytes q).getD (a - q.1).toNat 0)) := by
    intro q hq a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [regionBytes_getD q ha, UInt8.ofNat_toNat]
    rcases hq with rfl | rfl | rfl
    · exact agree 0 (by decide) a ha
    · exact agree 1 (by decide) a ha
    · exact agree 2 (by decide) a ha
  rw [view_drop3 _ _ _ _ pW (ag r0 (by simp)) (ag r1 (by simp)) (ag r2 (by simp)) a]
  apply view_congr
  simp only [Ctx.regions, AllSame, E]
  refine ⟨⟨rfl, e3.symm, fun j hj => ?_⟩, ⟨rfl, e4.symm, fun j hj => ?_⟩, ⟨rfl, e5.symm, fun j hj => ?_⟩,
    trivial⟩
  · dsimp only at hj ⊢
    rw [ib, ints_getD _ _ _ hj]
  · dsimp only at hj ⊢
    rw [wb, words_getD _ _ _ hj]
  · dsimp only at hj ⊢
    rw [ib, ints_getD _ _ _ hj]

end NautyVerified.Hybrid.BcAsm
