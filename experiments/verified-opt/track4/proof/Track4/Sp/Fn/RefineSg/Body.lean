import Track4.Sp.Fn.RefineSg.Iface

/-!
# `refine_sg`: the frame and the body's memory

* The frame `frameS r` as owned bytes (`frameS_of_owned`, `owned_of_frameS`, `reserve912`).
* 4-byte stores and loads into the 8-byte slots (`s08`, `s10`, `s28`, `s38`, `s40`, `s48`):
  a 4-byte store at the base of an 8-byte cell gives the cell `lo32 x v` (low 4 bytes `v`'s,
  high 4 bytes `x`'s), a 4-byte load reads the low 4 bytes (`cell8_load4`, `cell8_store4`).
* `Body` focus, load and store lemmas for each of its 20 items (the dense
  `Fn/Refine/Base.lean` pattern).
* `owned_iff_cells`: `Owned (k n) a ↔ ∃ vs, CellsAt k a vs n`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch

/-! ## Owned bytes and cell arrays -/

theorem owned_iff_cells (k n : Nat) (a : BitVec 64) (h : k * n ≤ 2 ^ 64) (m : Mem 64) :
    Owned (k * n) a m ↔ ∃ vs, CellsAt k a vs n m :=
  ⟨CellsAt.of_owned k a n m h, fun ⟨vs, hv⟩ => CellsAt.owned k a vs n m h hv⟩

theorem cells_of_owned_sep {k n : Nat} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : k * n ≤ 2 ^ 64) (hm : m =⋆ Owned (k * n) a ⋆ R) : ∃ vs, m =⋆ CellsAt k a vs n ⋆ R := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm
  obtain ⟨vs, hv⟩ := CellsAt.of_owned k a n m1 h h1
  exact ⟨vs, m1, m2, hu, hd, hv, h2⟩

/-! ## 4-byte accesses to 8-byte cells -/

/-- The 8-byte value whose low 4 bytes are `v`'s and whose high 4 bytes are `x`'s: an 8-byte
cell holding `x` after a 4-byte store of `v` at its base. -/
def lo32 (x v : Int) : Int := Int.ofBytes (Int.toBytes 4 v ++ (Int.toBytes 8 x).drop 4)

theorem toBytes8_take4 (x : Int) : (Int.toBytes 8 x).take 4 = Int.toBytes 4 x := by
  simp only [Int.toBytes, List.take]

theorem toBytes8_lo32 (x v : Int) :
    Int.toBytes 8 (lo32 x v) = Int.toBytes 4 v ++ (Int.toBytes 8 x).drop 4 := by
  have hl : (Int.toBytes 4 v ++ (Int.toBytes 8 x).drop 4).length = 8 := by
    simp [Int.toBytes_length]
  have := Int.toBytes_ofBytes_all (Int.toBytes 4 v ++ (Int.toBytes 8 x).drop 4)
  rw [hl] at this
  exact this

theorem toBytes4_lo32 (x v : Int) : Int.toBytes 4 (lo32 x v) = Int.toBytes 4 v := by
  rw [← toBytes8_take4, toBytes8_lo32, List.take_append_of_le_length (by simp [Int.toBytes_length]),
    List.take_of_length_le (by simp [Int.toBytes_length])]

theorem drop4_lo32 (x v : Int) : (Int.toBytes 8 (lo32 x v)).drop 4 = (Int.toBytes 8 x).drop 4 := by
  rw [toBytes8_lo32, List.drop_append_of_le_length (by simp [Int.toBytes_length]),
    List.drop_of_length_le (by simp [Int.toBytes_length]), List.nil_append]

/-- An 8-byte cell as its low and high halves. -/
theorem cell8_split (a : BitVec 64) (x : Int) :
    cell 8 a x = Eq ((Int.toBytes 4 x).At a) ⋆ Eq (((Int.toBytes 8 x).drop 4).At (a + 4#64)) := by
  rw [cell]
  conv => lhs; rw [← List.take_append_drop 4 (Int.toBytes 8 x)]
  rw [eqAt_append _ _ _ (by simp [Int.toBytes_length]), toBytes8_take4, Int.toBytes_length]

theorem cell8_load4 {a : BitVec 64} {x : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell 8 a x ⋆ F) :
    m =⋆ Eq ((Int.toBytes 4 x).At a) ⋆ (Eq (((Int.toBytes 8 x).drop 4).At (a + 4#64)) ⋆ F) := by
  rw [cell8_split, sep_assoc] at h; exact h

theorem cell8_store4 {a : BitVec 64} {x : Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell 8 a x ⋆ F) (v : Int) :
    m.storeInt a 4 v =⋆ cell 8 a (lo32 x v) ⋆ F := by
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨cell8_load4 h, Int.toBytes_length _ _⟩ v
  rw [cell8_split, toBytes4_lo32, drop4_lo32, sep_assoc]
  exact hs

/-- A 4-byte store at the base of an 8-byte field of a region. -/
theorem region_store4 {α : Type} [DecidableEq α] (R : Region α) {b : α → Int}
    {F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R.At b ⋆ F) (f : α) (hw : R.width f = 8)
    (v : Int) : m.storeInt (R.addr f) 4 v =⋆ R.At (setF b f (lo32 (b f) v)) ⋆ F := by
  rw [R.focus b f, sep_assoc, hw] at h
  have := cell8_store4 h v
  rw [R.focus (setF b f (lo32 (b f) v)) f, setF_self, R.rest_update, sep_assoc, hw]
  exact this

/-- A 4-byte load from the base of an 8-byte field of a region. -/
theorem region_load4 {α : Type} [DecidableEq α] (R : Region α) {b : α → Int}
    {F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ R.At b ⋆ F) (f : α) (hw : R.width f = 8) :
    ∃ F', m =⋆ Eq ((Int.toBytes 4 (b f)).At (R.addr f)) ⋆ F' := by
  rw [R.focus b f, sep_assoc, hw] at h
  exact ⟨_, cell8_load4 h⟩

/-! ## The frame as owned bytes -/

/-- The fields `l` tile the offsets from `o`. -/
def offTilesS : List RSF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && offTilesS l (o + f.width)

theorem cellsS_owned (r : BitVec 64) : ∀ (l : List RSF) (o : Nat), l.Nodup →
    offTilesS l o = true → (l.map RSF.width).sum ≤ 2 ^ 64 →
    ∀ m, Owned (l.map RSF.width).sum (r - 184#64 + BitVec.ofNat 64 o) m →
      ∃ b, (frameS r).cells l b m
  | [], o, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, hnd, ht, hs, m, h => by
    simp only [offTilesS, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at h hs
    rw [Owned.split _ _ _ hs] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := cellsS_owned r l (o + f.width) hnd.2 ht.2 (by omega) m2
      (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h2)
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · show cell (RSF.width f) (r - 184#64 + BitVec.ofNat 64 f.off) (setF b f v f) m1
      rw [setF_self, ht.1]; exact hv
    · have e := (frameS r).cells_congr (l := l) (b := setF b f v) (b' := b) fun g hg => by
        rw [setF_ne]; rintro rfl; exact hnd.1 hg
      show (frameS r).cells l (setF b f v) m2
      rw [e]; exact hb

theorem owned_cellsS (r : BitVec 64) : ∀ (l : List RSF) (o : Nat), offTilesS l o = true →
    (l.map RSF.width).sum ≤ 2 ^ 64 → ∀ b m, (frameS r).cells l b m →
      Owned (l.map RSF.width).sum (r - 184#64 + BitVec.ofNat 64 o) m
  | [], o, _, _, b, m, h => by
      show Owned 0 _ m
      rw [Owned.zero]; exact h
  | f :: l, o, ht, hs, b, m, h => by
    simp only [offTilesS, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    rw [Owned.split _ _ _ hs]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, owned_of_cell (v := b f) ?_, ?_⟩
    · have : cell (RSF.width f) (r - 184#64 + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact this
    · have := owned_cellsS r l (o + f.width) ht.2 (by omega) b m2 h2
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

set_option maxRecDepth 10000 in
theorem allS_sum : (RSF.all.map RSF.width).sum = 184 := by decide
set_option maxRecDepth 10000 in
theorem allS_tiles : offTilesS RSF.all 0 = true := by decide

/-- The frame's `184` bytes, contents unknown, are the region with some values. -/
theorem frameS_of_owned {r : BitVec 64} {m : Mem 64} (h : Owned 184 (r - 184#64) m) :
    ∃ b, (frameS r).At b m :=
  cellsS_owned r RSF.all 0 RSF.nodup_all allS_tiles (by rw [allS_sum]; decide) m
    (by rw [allS_sum]; show Owned 184 (r - 184#64 + 0#64) m; rw [BitVec.add_zero]; exact h)

theorem owned_of_frameS {r : BitVec 64} {b : RSF → Int} {m : Mem 64} (h : (frameS r).At b m) :
    Owned 184 (r - 184#64) m := by
  have := owned_cellsS r RSF.all 0 allS_tiles (by rw [allS_sum]; decide) b m h
  rw [allS_sum] at this; exact (BitVec.add_zero (r - 184#64)) ▸ this

set_option maxRecDepth 10000 in
/-- `refine_sg`'s stack reservation: the callees' `728` bytes and the frame. -/
theorem reserve912 (r : BitVec 64) :
    Reserve 912 r = Owned 728 (r - 912#64) ⋆ Owned 184 (r - 184#64) := by
  rw [Reserve, show (912 : Nat) = 728 + 184 from rfl, Owned.split 728 184 _ (by omega)]
  congr 2; bv_omega

/-! ## Focusing an item of the body -/

theorem sgSepList_focus : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sgSepList_focus l i (by simpa using h), sep_comm_l]

/-- The rest of the body once item `i` is split out. -/
def rest (P : RP) (V : BV) (i : Nat) : Mem 64 → Prop := sepList ((items P V).eraseIdx i)

theorem items_length (P : RP) (V : BV) : (items P V).length = 20 := rfl

theorem body_focus (P : RP) (V : BV) (i : Nat) (h : i < 20) :
    Body P V = (items P V)[i]'(by rw [items_length]; omega) ⋆ rest P V i :=
  sgSepList_focus _ i _

/-! The rest of the body does not depend on the item split out. -/

theorem rest_fr (P : RP) (V : BV) (x : RSF → Int) : rest P { V with fr := x } 1 = rest P V 1 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_lab (P : RP) (V : BV) (x : Nat → Int) : rest P { V with lab := x } 4 = rest P V 4 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ptn (P : RP) (V : BV) (x : Nat → Int) : rest P { V with ptn := x } 5 = rest P V 5 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_nc (P : RP) (V : BV) (x : Int) : rest P { V with nc := x } 6 = rest P V 6 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_aw (P : RP) (V : BV) (x : Nat → BitVec 64) :
    rest P { V with aw := x } 7 = rest P V 7 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w1 (P : RP) (V : BV) (x : Nat → Int) : rest P { V with w1 := x } 8 = rest P V 8 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w2 (P : RP) (V : BV) (x : Nat → Int) : rest P { V with w2 := x } 9 = rest P V 9 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w3 (P : RP) (V : BV) (x : Nat → Int) :
    rest P { V with w3 := x } 10 = rest P V 10 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_w4 (P : RP) (V : BV) (x : Nat → Int) :
    rest P { V with w4 := x } 11 = rest P V 11 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_mk1 (P : RP) (V : BV) (x : Nat → Int) :
    rest P { V with mk1 := x } 12 = rest P V 12 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_mk2 (P : RP) (V : BV) (x : Nat → Int) :
    rest P { V with mk2 := x } 13 = rest P V 13 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_st1 (P : RP) (V : BV) (x : Int) : rest P { V with st1 := x } 14 = rest P V 14 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_st2 (P : RP) (V : BV) (x : Int) : rest P { V with st2 := x } 15 = rest P V 15 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

section Focus
variable {P : RP} {V : BV} {m : Mem 64}

theorem body_get (h : m =⋆ Body P V) (i : Nat) (hi : i < 20) :
    m =⋆ (items P V)[i]'(by rw [items_length]; omega) ⋆ rest P V i := by
  rw [body_focus P V i hi] at h; exact h

/-! ## Loads -/

theorem lab_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.lab i)).At (cellAddr 4 P.pl i)) ⋆ F :=
  CellsAt.load (body_get h 4 (by decide)) hi

theorem ptn_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.ptn i)).At (cellAddr 4 P.pp i)) ⋆ F :=
  CellsAt.load (body_get h 5 (by decide)) hi

theorem nc_load (h : m =⋆ Body P V) :
    m =⋆ Eq ((Int.toBytes 4 V.nc).At P.pnc) ⋆ rest P V 6 :=
  body_get h 6 (by decide)

theorem aw_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words V.aw i)).At (cellAddr 8 P.pact i)) ⋆ F :=
  CellsAt.load (body_get h 7 (by decide)) hi

theorem w1_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c1) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.w1 i)).At (cellAddr 4 P.p1 i)) ⋆ F :=
  CellsAt.load (body_get h 8 (by decide)) hi

theorem w2_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.w2 i)).At (cellAddr 4 P.p2 i)) ⋆ F :=
  CellsAt.load (body_get h 9 (by decide)) hi

theorem w3_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c3) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.w3 i)).At (cellAddr 4 P.p3 i)) ⋆ F :=
  CellsAt.load (body_get h 10 (by decide)) hi

theorem w4_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c4) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.w4 i)).At (cellAddr 4 P.p4 i)) ⋆ F :=
  CellsAt.load (body_get h 11 (by decide)) hi

theorem mk1_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.mc1) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (V.mk1 i)).At (cellAddr 2 P.pm1 i)) ⋆ F :=
  CellsAt.load (body_get h 12 (by decide)) hi

theorem mk2_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.mc2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (V.mk2 i)).At (cellAddr 2 P.pm2 i)) ⋆ F :=
  CellsAt.load (body_get h 13 (by decide)) hi

theorem st1_load (h : m =⋆ Body P V) :
    m =⋆ Eq ((Int.toBytes 2 V.st1).At vmark1ValA) ⋆ rest P V 14 :=
  body_get h 14 (by decide)

theorem st2_load (h : m =⋆ Body P V) :
    m =⋆ Eq ((Int.toBytes 2 V.st2).At vmark2ValA) ⋆ rest P V 15 :=
  body_get h 15 (by decide)

theorem b_load (h : m =⋆ Body P V) (f : NausparseF) :
    ∃ F, m =⋆ Eq ((Int.toBytes (nausparseR.width f) (P.b f)).At (nausparseR.addr f)) ⋆ F :=
  ⟨_, nausparseR.load (body_get h 16 (by decide)) f⟩

theorem fr_load (h : m =⋆ Body P V) (f : RSF) :
    ∃ F, m =⋆ Eq ((Int.toBytes f.width (V.fr f)).At (P.r - 184#64 + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, (frameS P.r).load (body_get h 1 (by decide)) f⟩

/-- A 4-byte load from an 8-byte frame slot. -/
theorem fr_load4 (h : m =⋆ Body P V) (f : RSF) (hw : f.width = 8) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.fr f)).At (P.r - 184#64 + BitVec.ofNat 64 f.off)) ⋆ F :=
  region_load4 (frameS P.r) (body_get h 1 (by decide)) f hw

/-! ## Stores -/

theorem lab_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pl i) 4 v =⋆ Body P { V with lab := upd V.lab i v } := by
  rw [body_focus _ _ 4 (by decide), rest_lab]; exact CellsAt.store (body_get h 4 (by decide)) hi v

theorem ptn_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pp i) 4 v =⋆ Body P { V with ptn := upd V.ptn i v } := by
  rw [body_focus _ _ 5 (by decide), rest_ptn]; exact CellsAt.store (body_get h 5 (by decide)) hi v

theorem nc_store (h : m =⋆ Body P V) (v : Int) :
    m.storeInt P.pnc 4 v =⋆ Body P { V with nc := v } := by
  rw [body_focus _ _ 6 (by decide), rest_nc]
  exact Mem.storeInt_sep _ 4 _ _ m ⟨body_get h 6 (by decide), Int.toBytes_length _ _⟩ v

theorem aw_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pact i) 8 x.toInt =⋆
      Body P { V with aw := fun w => if w = i then x else V.aw w } := by
  rw [body_focus _ _ 7 (by decide), rest_aw]
  have := CellsAt.store (body_get h 7 (by decide)) hi x.toInt
  rw [upd_words] at this; exact this

theorem w1_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c1) (v : Int) :
    m.storeInt (cellAddr 4 P.p1 i) 4 v =⋆ Body P { V with w1 := upd V.w1 i v } := by
  rw [body_focus _ _ 8 (by decide), rest_w1]; exact CellsAt.store (body_get h 8 (by decide)) hi v

theorem w2_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c2) (v : Int) :
    m.storeInt (cellAddr 4 P.p2 i) 4 v =⋆ Body P { V with w2 := upd V.w2 i v } := by
  rw [body_focus _ _ 9 (by decide), rest_w2]; exact CellsAt.store (body_get h 9 (by decide)) hi v

theorem w3_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c3) (v : Int) :
    m.storeInt (cellAddr 4 P.p3 i) 4 v =⋆ Body P { V with w3 := upd V.w3 i v } := by
  rw [body_focus _ _ 10 (by decide), rest_w3]
  exact CellsAt.store (body_get h 10 (by decide)) hi v

theorem w4_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.c4) (v : Int) :
    m.storeInt (cellAddr 4 P.p4 i) 4 v =⋆ Body P { V with w4 := upd V.w4 i v } := by
  rw [body_focus _ _ 11 (by decide), rest_w4]
  exact CellsAt.store (body_get h 11 (by decide)) hi v

theorem mk1_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.mc1) (v : Int) :
    m.storeInt (cellAddr 2 P.pm1 i) 2 v =⋆ Body P { V with mk1 := upd V.mk1 i v } := by
  rw [body_focus _ _ 12 (by decide), rest_mk1]
  exact CellsAt.store (body_get h 12 (by decide)) hi v

theorem mk2_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.mc2) (v : Int) :
    m.storeInt (cellAddr 2 P.pm2 i) 2 v =⋆ Body P { V with mk2 := upd V.mk2 i v } := by
  rw [body_focus _ _ 13 (by decide), rest_mk2]
  exact CellsAt.store (body_get h 13 (by decide)) hi v

theorem st1_store (h : m =⋆ Body P V) (v : Int) :
    m.storeInt vmark1ValA 2 v =⋆ Body P { V with st1 := v } := by
  rw [body_focus _ _ 14 (by decide), rest_st1]
  exact Mem.storeInt_sep _ 2 _ _ m ⟨body_get h 14 (by decide), Int.toBytes_length _ _⟩ v

theorem st2_store (h : m =⋆ Body P V) (v : Int) :
    m.storeInt vmark2ValA 2 v =⋆ Body P { V with st2 := v } := by
  rw [body_focus _ _ 15 (by decide), rest_st2]
  exact Mem.storeInt_sep _ 2 _ _ m ⟨body_get h 15 (by decide), Int.toBytes_length _ _⟩ v

theorem fr_store (h : m =⋆ Body P V) (f : RSF) (v : Int) :
    m.storeInt (P.r - 184#64 + BitVec.ofNat 64 f.off) f.width v =⋆
      Body P { V with fr := setF V.fr f v } := by
  rw [body_focus _ _ 1 (by decide), rest_fr]; exact (frameS P.r).store (body_get h 1 (by decide)) f v

/-- A 4-byte store into an 8-byte frame slot. -/
theorem fr_store4 (h : m =⋆ Body P V) (f : RSF) (hw : f.width = 8) (v : Int) :
    m.storeInt (P.r - 184#64 + BitVec.ofNat 64 f.off) 4 v =⋆
      Body P { V with fr := setF V.fr f (lo32 (V.fr f) v) } := by
  rw [body_focus _ _ 1 (by decide), rest_fr]
  exact region_store4 (frameS P.r) (body_get h 1 (by decide)) f hw v

end Focus

end Track4.Sp.Fn.RefineSg
