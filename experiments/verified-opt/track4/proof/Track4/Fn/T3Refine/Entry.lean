import Track4.Fn.T3Refine.Segs
import Track4.Fn.T3Refine.Plumb

/-!
# `t3_refine`'s fast path: the memory at the first `push` (Tier B)

`en_mem` cuts `RefineContract`'s memory at the fast entry (`0x4098f8`, after the guard) into the
body's `Body (eP …) (eS …) fr` (`State.lean`): the parameters `eP` are a record literal (so
`(eP …).n` is `n` definitionally), naugraph.c's three work blocks keep their pointers and sizes
(`nb`), and their parts beyond `n`, `n + 2`, `M` cells, the other statics, the caller's part of
the reservation, the heap and the frame `R` are `Other` (`eOther`). The scratch arrays `count`,
`bucket`, `workperm` hold their bytes read as signed 32-bit values (`eS`), so their `I32` holds.
-/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt arrInt words Heap cell_of_owned owned_of_cell)
open Track4.NautyState (Region setF sepList NaugraphF naugraphR NaugraphAt DynBlock GraphAt ptr)
open Track4.RefineC (StackArgs SetAt RefineMem RefinePre initSt)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## Values of cells -/

theorem cell_mod {k : Nat} {a : BitVec 64} {x y : Int} (h : x % 2 ^ (8 * k) = y % 2 ^ (8 * k)) :
    cell k a x = cell k a y := by
  unfold cell
  rw [← Int.toBytes_emod k x, ← Int.toBytes_emod k y]
  simp only [Int.take, h]

/-- A 4-byte cell's value read as a signed 32-bit integer. -/
theorem cell4_sx (a : BitVec 64) (v : Int) : cell 4 a (BitVec.ofInt 32 v).toInt = cell 4 a v :=
  cell_mod (by rw [BitVec.toInt_ofInt]; exact Int.bmod_emod)

theorem cells4_sx (a : BitVec 64) (vs : Nat → Int) : ∀ n,
    CellsAt 4 a (fun i => (BitVec.ofInt 32 (vs i)).toInt) n = CellsAt 4 a vs n
  | 0 => rfl
  | n + 1 => by simp only [CellsAt]; rw [cells4_sx a vs n, cell4_sx]

theorem cell8_ofInt (a : BitVec 64) (v : Int) : cell 8 a (BitVec.ofInt 64 v).toInt = cell 8 a v :=
  cell_mod (by rw [BitVec.toInt_ofInt]; exact Int.bmod_emod)

theorem cells8_ofInt (a : BitVec 64) (vs : Nat → Int) : ∀ n,
    CellsAt 8 a (wd fun i => BitVec.ofInt 64 (vs i)) n = CellsAt 8 a vs n
  | 0 => rfl
  | n + 1 => by simp only [CellsAt]; rw [cells8_ofInt a vs n]; simp only [wd, cell8_ofInt]

theorem cell8_nat (a : BitVec 64) (v : Int) :
    cell 8 a ((BitVec.ofInt 64 v).toNat : Int) = cell 8 a v :=
  cell_mod (by rw [BitVec.toNat_ofInt]; omega)

theorem I32_sx (v : Int) : I32 (BitVec.ofInt 32 v).toInt := by
  have h1 := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 := BitVec.toInt_lt (x := BitVec.ofInt 32 v)
  exact ⟨by simpa using h1, by simpa using h2⟩

/-! ## The frame as owned bytes -/

/-- The slots `l` tile the offsets from `o`. -/
def frTiles : List SF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && frTiles l (o + 8)

theorem fr_cells_owned (r : BitVec 64) : ∀ (l : List SF) (o : Nat), l.Nodup → frTiles l o = true →
    8 * l.length ≤ 2 ^ 64 →
    ∀ m, Owned (8 * l.length) (r - 184#64 + BitVec.ofNat 64 o) m →
      ∃ b, (frameR r).cells l b m
  | [], o, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, hnd, ht, hs, m, h => by
    simp only [frTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.length_cons, Nat.mul_succ] at h hs
    rw [Nat.add_comm, Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := fr_cells_owned r l (o + 8) hnd.2 ht.2 (by omega) m2
      (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h2)
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · show cell 8 (r - 184#64 + BitVec.ofNat 64 f.off) (setF b f v f) m1
      rw [Track4.NautyState.setF_self, ht.1]; exact hv
    · have e := (frameR r).cells_congr (l := l) (b := setF b f v) (b' := b) fun g hg => by
        rw [Track4.NautyState.setF_ne]; rintro rfl; exact hnd.1 hg
      show (frameR r).cells l (setF b f v) m2
      rw [e]; exact hb

theorem fr_owned_cells (r : BitVec 64) : ∀ (l : List SF) (o : Nat), frTiles l o = true →
    8 * l.length ≤ 2 ^ 64 → ∀ b m, (frameR r).cells l b m →
      Owned (8 * l.length) (r - 184#64 + BitVec.ofNat 64 o) m
  | [], o, _, _, b, m, h => by
      show Owned 0 _ m
      rw [Owned.zero]; exact h
  | f :: l, o, ht, hs, b, m, h => by
    simp only [frTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.length_cons, Nat.mul_succ] at hs ⊢
    rw [Nat.add_comm, Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, owned_of_cell (v := b f) ?_, ?_⟩
    · have : cell 8 (r - 184#64 + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact this
    · have := fr_owned_cells r l (o + 8) ht.2 (by omega) b m2 h2
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem fr_tiles : frTiles SF.all 0 = true := by decide

theorem frame_of_owned {r : BitVec 64} {m : Mem 64} (h : Owned 184 (r - 184#64) m) :
    ∃ b, (frameR r).At b m :=
  fr_cells_owned r SF.all 0 SF.nodup_all fr_tiles (by decide) m
    (by show Owned 184 (r - 184#64 + 0#64) m; rw [BitVec.add_zero]; exact h)

theorem owned_of_frame {r : BitVec 64} {b : SF → Int} {m : Mem 64} (h : (frameR r).At b m) :
    Owned 184 (r - 184#64) m := by
  have := fr_owned_cells r SF.all 0 fr_tiles (by decide) b m h
  exact (BitVec.add_zero (r - 184#64)) ▸ this

/-! ## The reservation -/

/-- The caller's reservation, cut at `t3_refine`'s `192` bytes: the caller's part,
nextelement's return-address slot, the frame. -/
theorem reserve_split (r : BitVec 64) (d : Nat) (hd : 192 ≤ d) (hlt : d < 2 ^ 64) :
    Reserve d r = Owned (d - 192) (r - BitVec.ofNat 64 d) ⋆
      (Owned 8 (r - 192#64) ⋆ Owned 184 (r - 184#64)) := by
  have h1 := Owned.split (d - 192) 192 (r - BitVec.ofNat 64 d) (by omega)
  have h2 := Owned.split 8 184 (r - 192#64) (by omega)
  have ea : r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - 192) = r - 192#64 := by
    have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 192) + 192#64 := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [e]; generalize BitVec.ofNat 64 (d - 192) = x; bv_omega
  have eb : r - 192#64 + BitVec.ofNat 64 8 = r - 184#64 := by bv_omega
  rw [show d - 192 + 192 = d by omega, ea] at h1
  rw [show (8 + 184 : Nat) = 192 from rfl, eb] at h2
  rw [Reserve, h1, h2]

/-- An 8-byte memory size from a separating conjunct (the byte at `b` is not in `Owned n a`). -/
theorem owned_lt {n : Nat} {a b : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hbs : bs ≠ []) (h : m =⋆ Eq (bs.At b) ⋆ (Owned n a ⋆ F)) : n < 2 ^ 64 := by
  obtain ⟨m1, m2, -, hd, rfl, m3, m4, hu', -, ⟨cs, hl, rfl⟩, -⟩ := h
  apply Classical.byContradiction
  intro hn
  have h1 : b ∈ bs.At b := (mem_At_iff _ _ _).2 ⟨0, List.length_pos_iff.2 hbs, by simp⟩
  have h2 : b ∈ cs.At a := (mem_At_iff _ _ _).2 ⟨(b - a).toNat, by have := (b - a).isLt; omega,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
  have h3 : b ∈ m2 := by rw [← hu']; exact mem_union_iff.2 (Or.inl h2)
  have h4 : b ∈ (bs.At b).inter m2 := mem_inter_iff.2 ⟨h1, h3⟩
  rw [hd] at h4
  exact not_mem_empty h4

/-! ## naugraph.c's work blocks -/

/-- A block of at least `need` cells: the first `need` cells and the rest owned. -/
theorem dyn_split {k need : Nat} {cap p : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ DynBlock k cap p ⋆ F) (hn0 : 0 < need) (hc : (need : Int) ≤ cap) :
    ∃ vs, m =⋆ CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      (Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need) ⋆ F) := by
  obtain ⟨m1, m2, hu, hd, hb, h2⟩ := h
  have hbd := hb.bound (by omega)
  have ho := hb.owned
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)] at ho
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := ho
  obtain ⟨vs, h3⟩ := Track4.CellsAt.of_owned k _ need m3 (by
    have : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
    omega) h3
  refine ⟨vs, ?_⟩
  have h5 : m =⋆ (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) ⋆ F :=
    ⟨m1, m2, hu, hd, ⟨m3, m4, hu', hd', h3, h4⟩, h2⟩
  rw [sep_assoc] at h5
  exact h5

/-- The first `need` cells and the rest, back to the block. -/
theorem dyn_join {k need : Nat} {cap p : Int} {vs : Nat → Int} {m : Mem 64}
    (hc : (need : Int) ≤ cap) (h0 : 0 ≤ p) (hb : p + k * cap.toNat ≤ 2 ^ 47)
    (h : (CellsAt k (BitVec.ofInt 64 p) vs need ⋆
      Owned (k * (cap.toNat - need)) (cellAddr k (BitVec.ofInt 64 p) need)) m) :
    DynBlock k cap p m := by
  have hle : k * need ≤ k * cap.toNat := Nat.mul_le_mul_left _ (by omega)
  refine Track4.NautyState.DynBlock.intro (by omega) (Or.inr ⟨h0, hb⟩) ?_
  rw [show k * cap.toNat = k * need + k * (cap.toNat - need) by
    rw [← Nat.mul_add]; congr 1; omega, Owned.split _ _ _ (by
      rw [← Nat.mul_add]
      have : k * (need + (cap.toNat - need)) = k * cap.toNat := by congr 1; omega
      omega)]
  exact sep_mono (fun m' h => Track4.CellsAt.owned k _ vs need m' (by omega) h) (fun _ h => h) h

/-- naugraph.c's statics but the three block pointers. -/
def NgRest (nb : NaugraphF → Int) : Mem 64 → Prop :=
  cell 8 0x430390#64 (nb .dnworkSz) ⋆ (cell 8 0x430398#64 (nb .dnwork) ⋆
    (cell 8 0x4303a0#64 (nb .bucketSz) ⋆ (cell 8 0x4303b0#64 (nb .workpermSz) ⋆
      cell 8 0x4303c0#64 (nb .worksetSz))))

theorem ng_At (nb : NaugraphF → Int) : naugraphR.At nb =
    cell 8 0x430390#64 (nb .dnworkSz) ⋆ (cell 8 0x430398#64 (nb .dnwork) ⋆
    (cell 8 0x4303a0#64 (nb .bucketSz) ⋆ (cell 8 0x4303a8#64 (nb .bucket) ⋆
    (cell 8 0x4303b0#64 (nb .workpermSz) ⋆ (cell 8 0x4303b8#64 (nb .workperm) ⋆
    (cell 8 0x4303c0#64 (nb .worksetSz) ⋆ (cell 8 0x4303c8#64 (nb .workset) ⋆ emp))))))) := rfl

theorem ng_split (nb : NaugraphF → Int) : naugraphR.At nb = NgRest nb ⋆
    (cell 8 0x4303a8#64 (nb .bucket) ⋆ cell 8 0x4303b8#64 (nb .workperm) ⋆
      cell 8 0x4303c8#64 (nb .workset)) := by
  rw [ng_At, NgRest, sep_emp]; ac_rfl

/-- The pointers and sizes of the three blocks: nonempty, so not wrapping. -/
structure EnDF (nb : NaugraphF → Int) : Prop where
  b0 : 0 ≤ nb .bucket
  b1 : nb .bucket + 4 * (nb .bucketSz).toNat ≤ 2 ^ 47
  w0 : 0 ≤ nb .workperm
  w1 : nb .workperm + 4 * (nb .workpermSz).toNat ≤ 2 ^ 47
  s0 : 0 ≤ nb .workset
  s1 : nb .workset + 8 * (nb .worksetSz).toNat ≤ 2 ^ 47

/-- The three blocks' cells beyond `n`, `M`, `n + 2`. -/
def Tails (n M : Nat) (nb : NaugraphF → Int) : Mem 64 → Prop :=
  Owned (4 * ((nb .workpermSz).toNat - n)) (cellAddr 4 (BitVec.ofInt 64 (nb .workperm)) n) ⋆
    (Owned (8 * ((nb .worksetSz).toNat - M)) (cellAddr 8 (BitVec.ofInt 64 (nb .workset)) M) ⋆
    Owned (4 * ((nb .bucketSz).toNat - (n + 2))) (cellAddr 4 (BitVec.ofInt 64 (nb .bucket)) (n + 2)))

/-! ## The body's parameters and state at the entry -/

/-- `Other`: the caller's part of the reservation, the other statics, the blocks' tails, the
heap and the contract's frame. -/
def eOther (d n M : Nat) (r : BitVec 64) (nb : NaugraphF → Int) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned (d - 192) (r - BitVec.ofNat 64 d) ⋆ (NgRest nb ⋆ (Tails n M nb ⋆ (Heap ⋆ R)))

/-- The body's parameters (a record literal: `(eP …).n` is `n`). -/
def eP (d n M level : Nat) (r : BitVec 64) (ra : Int64) (g : BitVec 64) (gw : Nat → BitVec 64)
    (pl pp pnc pcnt pact pcode : BitVec 64) (nb : NaugraphF → Int) (vM vN : BitVec 64)
    (R : Mem 64 → Prop) : TP :=
  { n := n, M := M, level := level, r := r, ra := ra, g := g, gw := gw, pl := pl, pp := pp,
    pnc := pnc, pcnt := pcnt, pact := pact, pcode := pcode,
    pW := BitVec.ofInt 64 (nb .workperm), pS := BitVec.ofInt 64 (nb .workset),
    pB := BitVec.ofInt 64 (nb .bucket), vM := vM, vN := vN, Other := eOther d n M r nb R }

/-- The model state at the entry: HexGraphIso's `lab`, `ptn`, `numcells`, the active words
`aw`, the scratch arrays' bytes (`count`, `bucket`, `workperm` read as signed 32-bit). -/
def eS {n : Nat} (st : RefineSt n) (cnt bk wp ws : Nat → Int) (aw : Nat → BitVec 64) : St :=
  { lab := arrInt st.lab, ptn := arrInt st.ptn, count := fun i => (BitVec.ofInt 32 (cnt i)).toInt,
    bucket := fun i => (BitVec.ofInt 32 (bk i)).toInt,
    workperm := fun i => (BitVec.ofInt 32 (wp i)).toInt, active := aw,
    ws := fun i => BitVec.ofInt 64 (ws i), numcells := (st.numcells : Int), hint := 0,
    maxpos := 0, longcode := 0 }

theorem stackArgs_eq (r pact pcode : BitVec 64) (M n : Nat) : StackArgs r pact pcode M n =
    cell 8 (r + 8#64) (ptrI pact) ⋆ cell 8 (r + 16#64) (ptrI pcode) ⋆
      Track4.StackInt (r + 24#64) M ⋆ Track4.StackInt (r + 32#64) n := rfl

/-- **The memory at the fast entry** is the body's. -/
theorem en_mem (d : Nat) (hd : 192 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M level : Nat) (pl pp pnc pcnt pact pcode : BitVec 64)
    (st : RefineSt n) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) (r : BitVec 64)
    (m : Mem 64) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hM0 : 0 < M) (hM : M < 2 ^ 25)
    (h : m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ (StackArgs r pact pcode M n ⋆
      (RefineMem ctx g gw M pl pp pnc pcnt pact st dnSz dn ⋆ Owned 4 pcode ⋆ Heap ⋆ R))))
    (hg : GuardMem n M m) :
    d < 2 ^ 64 ∧ (∀ v < n, SetRep (fun w => gw (M * v + w)) M ctx.g[v]!) ∧
      ∃ (nb : NaugraphF → Int) (vM vN : BitVec 64) (cnt bk wp ws : Nat → Int)
        (aw : Nat → BitVec 64) (fr : SF → Int),
        nb .dnworkSz = dnSz ∧ nb .dnwork = dn ∧ GuardOk n M nb ∧ EnDF nb ∧
        vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧ vN.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
        SetRep aw M st.active ∧
        m =⋆ Body (eP d n M level r ra g gw pl pp pnc pcnt pact pcode nb vM vN R)
          (eS st cnt bk wp ws aw) fr := by
  have hlt : d < 2 ^ 64 := owned_lt (bs := Int.toBytes 8 ra.toBitVec.toInt)
    (by rw [← List.length_pos_iff, Int.toBytes_length]; omega) h
  rw [reserve_split r d hd hlt, stackArgs_eq] at h
  unfold RefineMem at h
  -- naugraph.c's statics and blocks
  refine pr_foc' (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨nb, hd1, hd2, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨ma, md3, -, -, ⟨mb, md2, -, -, ⟨mc, md1, -, -, -, hb1⟩, hb2⟩, hb3⟩ := h3'
  have h : m =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  have hok : GuardOk n M nb := guardOk_of_mem (F := _) (by ecancel) (dyn_cap hb2 (by decide))
    (dyn_cap hb1 (by decide)) (dyn_cap hb3 (by decide)) hg
  obtain ⟨okW, okB, okS⟩ := hok
  have hdf : EnDF nb := by
    have e1 := hb1.bound (by omega)
    have e2 := hb2.bound (by omega)
    have e3 := hb3.bound (by omega)
    exact ⟨e1.1, e1.2, e2.1, e2.2, e3.1, e3.2⟩
  clear hb1 hb2 hb3
  refine pr_foc' (C := DynBlock 4 (nb .workpermSz) (nb .workperm)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨wp, h⟩ := dyn_split h1 hn0 okW
  clear h1
  refine pr_foc' (C := DynBlock 4 (nb .bucketSz) (nb .bucket)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨bk, h⟩ := dyn_split (need := n + 2) h1 (by omega) (by omega)
  clear h1
  refine pr_foc' (C := DynBlock 8 (nb .worksetSz) (nb .workset)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨ws, h⟩ := dyn_split h1 hM0 okS
  clear h1
  rw [ng_split] at h
  -- the graph
  refine pr_foc' (C := GraphAt g M gw ctx.g) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨hrows, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 g (words gw) (M * n) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `active`
  refine pr_foc' (C := SetAt pact M st.active) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨aw, haw, h3⟩, h4⟩ := h1
  have h : m =⋆ CellsAt 8 pact (words aw) M ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `count`
  refine pr_foc' (C := Owned (4 * n) pcnt) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨cnt, h3⟩ := Track4.CellsAt.of_owned 4 pcnt n m1 (by omega) h3
  have h : m =⋆ CellsAt 4 pcnt cnt n ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- the frame
  refine pr_foc' (C := Owned 184 (r - 184#64)) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, h3, h4⟩ := h1
  obtain ⟨fr, h3⟩ := frame_of_owned h3
  have h : m =⋆ (frameR r).At fr ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  -- `m`, `n` on the stack
  refine pr_foc' (C := Track4.StackInt (r + 24#64) M) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨vM, hvM, h3⟩, h4⟩ := h1
  have h : m =⋆ cell 8 (r + 24#64) vM.toInt ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := Track4.StackInt (r + 32#64) n) (by ecancel) fun h1 => ?_
  clear h
  obtain ⟨m1, m2, hu, hdj, ⟨vN, hvN, h3⟩, h4⟩ := h1
  have h : m =⋆ cell 8 (r + 32#64) vN.toInt ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine ⟨hlt, hrows, nb, vM, vN, cnt, bk, wp, ws, aw, fr, hd1, hd2, ⟨okW, okB, okS⟩, hdf, hvM,
    hvN, haw, ?_⟩
  simp only [Body, items, itemsC, sepList, eP, eOther, eS, Tails, NgPtrs, ArgCells, sep_emp,
    cells4_sx, cells8_ofInt, cell8_nat]
  simp only [ptrI, wd, words] at h ⊢
  ecancel

end Track3.Refine
