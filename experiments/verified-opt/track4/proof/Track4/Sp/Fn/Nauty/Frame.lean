import Track4.Sp.Lib.NautyTop
import Track4.Sp.Fn.Nauty.NautyFreedyn
import Track4.Sp.Fn.NausparseFreedyn
import Track4.Sp.Fn.Nauty.Avx
import Track4.Sp.Fn.Nauty.Small
import Track4.Sp.Fn.KStep

/-!
# `nauty()`'s stack frame

`nauty()` (chunk 25, `0x403df0`) pushes six registers and reserves `0x58` bytes, so from its entry
`rsp` `r` the body's `rsp` is `a = r - 136`. `frR a` lists the 136 bytes from `a` (`FrF`): the
locals gcc keeps at `a + off` (widths 4 or 8) and the six saved registers. Above them are the
return address (at `r = a + 136`) and the six stack arguments (`NautyArgs r …`).
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState
open Kraken.X64.Stack (Owned)
open Std.ExtHashMap

/-- The slots of `nauty()`'s frame, in address order (named by their offset from the body's
`rsp`): `l18` = `g`, `l24` = `worksize`, `l28` = `orbits`, `l30` = `ws`, `l38` = `m`,
`l3c` = `n`, `l4c` = the init hook's `initstatus`; `l08`/`l10` scratch across calls. -/
inductive FrF where
  | l00 | l08 | l10 | l18 | l20 | l24 | l28 | l30 | l38 | l3c | l40 | l48 | l4c | l50
  | sRbx | sRbp | sR12 | sR13 | sR14 | sR15
  | ret | aSb | aWs | aWsz | aM | aN | aPc
  deriving DecidableEq, Repr

namespace FrF

/-- The slot's offset from the body's `rsp`. -/
def off : FrF → Nat
  | .l00 => 0x00 | .l08 => 0x08 | .l10 => 0x10 | .l18 => 0x18 | .l20 => 0x20 | .l24 => 0x24
  | .l28 => 0x28 | .l30 => 0x30 | .l38 => 0x38 | .l3c => 0x3c | .l40 => 0x40 | .l48 => 0x48
  | .l4c => 0x4c | .l50 => 0x50
  | .sRbx => 0x58 | .sRbp => 0x60 | .sR12 => 0x68 | .sR13 => 0x70 | .sR14 => 0x78
  | .sR15 => 0x80
  | .ret => 0x88 | .aSb => 0x90 | .aWs => 0x98 | .aWsz => 0xa0 | .aM => 0xa8 | .aN => 0xb0
  | .aPc => 0xb8

/-- The slot's width in bytes. -/
def width : FrF → Nat
  | .l20 | .l24 | .l38 | .l3c | .l48 | .l4c => 4
  | _ => 8

/-- The body's 136 bytes: the locals and the saved registers. -/
def pre : List FrF :=
  [.l00, .l08, .l10, .l18, .l20, .l24, .l28, .l30, .l38, .l3c, .l40, .l48, .l4c, .l50,
   .sRbx, .sRbp, .sR12, .sR13, .sR14, .sR15]

/-- The return address and the stack arguments. -/
def post : List FrF := [.ret, .aSb, .aWs, .aWsz, .aM, .aN, .aPc]

/-- The slots in address order. -/
def all : List FrF := pre ++ post

theorem mem_all (f : FrF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

theorem width_le (f : FrF) : f.width ≤ 8 := by cases f <;> decide

end FrF

/-- The frame at the body's `rsp` `a`. -/
def frR (a : BitVec 64) : Region FrF where
  all := FrF.all
  width := FrF.width
  addr f := a + BitVec.ofNat 64 f.off
  nodup := FrF.nodup_all
  complete := FrF.mem_all

/-- The slots `l` tile the offsets from `o`. -/
def tilesNat : List FrF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && tilesNat l (o + f.width)

theorem tilesNat_pre : tilesNat FrF.pre 0 = true := by decide

theorem sum_width_le : ∀ (l : List FrF), (l.map FrF.width).sum ≤ 8 * l.length
  | [] => by simp
  | f :: l => by
    have := sum_width_le l
    have := FrF.width_le f
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Owned bytes are the slots `l`, with some values. -/
theorem cells_of_owned (a : BitVec 64) : ∀ (l : List FrF) (o : Nat), tilesNat l o = true →
    l.Nodup → 8 * l.length ≤ 2 ^ 32 → ∀ m, Owned (l.map FrF.width).sum (a + BitVec.ofNat 64 o) m →
      ∃ b, (frR a).cells l b m
  | [], _, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, ht, hnd, hl, m, h => by
    simp only [tilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at h
    have hs := sum_width_le l
    simp only [List.length_cons] at hl
    have hfw := FrF.width_le f
    rw [Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
    obtain ⟨b, hb⟩ := cells_of_owned a l (o + f.width) ht.2 (List.nodup_cons.1 hnd).2 (by omega) m2 h2
    have hnot : f ∉ l := (List.nodup_cons.1 hnd).1
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · simp only [frR, setF_self]; rw [ht.1]; exact hv
    · have e : (frR a).cells l (setF b f v) = (frR a).cells l b :=
        Region.cells_congr _ fun g hg => by rw [setF_ne]; rintro rfl; exact hnot hg
      show (frR a).cells l (setF b f v) m2
      rw [e]; exact hb

theorem owned_of_cells (a : BitVec 64) : ∀ (l : List FrF) (o : Nat), tilesNat l o = true →
    8 * l.length ≤ 2 ^ 32 → ∀ b m, (frR a).cells l b m →
      Owned (l.map FrF.width).sum (a + BitVec.ofNat 64 o) m
  | [], _, _, _, b, m, h => ⟨[], rfl, by
      simp only [Region.cells, List.map_nil, sepList] at h
      simpa [Std.ExtHashMap.emp, List.At, eq_comm] using h⟩
  | f :: l, o, ht, hl, b, m, h => by
    simp only [tilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons]
    have hs := sum_width_le l
    simp only [List.length_cons] at hl
    have hfw := FrF.width_le f
    rw [Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, ?_, ?_⟩
    · have : cell f.width (a + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact owned_of_cell this
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact owned_of_cells a l (o + f.width) ht.2 (by omega) b m2 h2

theorem cells_append (a : BitVec 64) (b : FrF → Int) : ∀ (l1 l2 : List FrF),
    (frR a).cells (l1 ++ l2) b = ((frR a).cells l1 b ⋆ (frR a).cells l2 b)
  | [], l2 => by simp only [List.nil_append, Region.cells, List.map_nil, sepList, emp_sep]
  | f :: l1, l2 => by
    have ih := cells_append a b l1 l2
    simp only [Region.cells, List.cons_append, List.map_cons, sepList] at ih ⊢
    rw [ih, sep_assoc]

theorem nodup_pre : FrF.pre.Nodup := by decide

/-- The body's 136 bytes, with unknown contents. -/
theorem pre_of_owned {a : BitVec 64} {m : Mem 64} (h : Owned 136 a m) :
    ∃ b, (frR a).cells FrF.pre b m :=
  cells_of_owned a FrF.pre 0 tilesNat_pre nodup_pre (by decide) m
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (List.map FrF.width FrF.pre).sum = 136 by decide]; exact h)

theorem owned_of_pre {a : BitVec 64} {b : FrF → Int} {m : Mem 64}
    (h : (frR a).cells FrF.pre b m) : Owned 136 a m := by
  have := owned_of_cells a FrF.pre 0 tilesNat_pre (by decide) b m h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (List.map FrF.width FrF.pre).sum = 136 by decide] at this
  exact this

/-- The return address and the arguments' slots. -/
theorem cells_post (a : BitVec 64) (b : FrF → Int) :
    (frR a).cells FrF.post b = (cell 8 (a + 0x88#64) (b .ret) ⋆ (cell 8 (a + 0x90#64) (b .aSb) ⋆
      (cell 8 (a + 0x98#64) (b .aWs) ⋆ (cell 8 (a + 0xa0#64) (b .aWsz) ⋆
      (cell 8 (a + 0xa8#64) (b .aM) ⋆ (cell 8 (a + 0xb0#64) (b .aN) ⋆
      cell 8 (a + 0xb8#64) (b .aPc))))))) := by
  simp only [Region.cells, FrF.post, List.map_cons, List.map_nil, sepList, sep_emp]
  rfl

theorem frame_load {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) :
    m =⋆ Eq ((Int.toBytes f.width (b f)).At (a + BitVec.ofNat 64 f.off)) ⋆
      ((frR a).rest b f ⋆ F) :=
  (frR a).load h f

theorem frame_store {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) (v : Int) :
    m.storeInt (a + BitVec.ofNat 64 f.off) f.width v =⋆ (frR a).At (setF b f v) ⋆ F :=
  (frR a).store h f v

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {x y : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At x) ⋆ F) (e : x = y) : m =⋆ Eq (bs.At y) ⋆ F := e ▸ h

/-- A store into slot `f` through an address equal to the slot's. -/
theorem slot_st {a : BitVec 64} {b : FrF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frR a).At b ⋆ F) (f : FrF) {x : BitVec 64} {k : Nat} {v : Int} {m' : Mem 64}
    (hm' : m.storeInt x k v = m') (hx : x = a + BitVec.ofNat 64 f.off) (hk : f.width = k) :
    m' =⋆ (frR a).At (setF b f v) ⋆ F := by
  subst hm' hx hk; exact frame_store h f v

/-- The entry's stack: the reservation of `d ≥ 136` bytes below the return address is the
callees' part and the frame. -/
theorem reserve_split (r : BitVec 64) (d : Nat) (hd : 136 ≤ d) (hd' : d < 2 ^ 32) :
    Kraken.Stack.Reserve d r = (Owned (d - 136) (r - BitVec.ofNat 64 d) ⋆ Owned 136 (r - 136)) := by
  unfold Kraken.Stack.Reserve
  have := Owned.split (d - 136) 136 (r - BitVec.ofNat 64 d) (by omega)
  rw [show d - 136 + 136 = d by omega] at this
  have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 136) + BitVec.ofNat 64 136 := by
    rw [← BitVec.ofNat_add, show d - 136 + 136 = d by omega]
  have e2 : r - BitVec.ofNat 64 d + BitVec.ofNat 64 (d - 136) = r - 136 := by
    rw [e]; generalize BitVec.ofNat 64 (d - 136) = x
    rw [show BitVec.ofNat 64 136 = 136#64 from rfl]; bv_omega
  rw [this, e2]

/-! ## Byte lemmas (copies of `Fn/Shortprune.lean`'s, which cannot be imported next to
`Fn/KStep.lean`: both declare a global `kspec` `loadAvx_sep`, so `kstep` finds two lemmas) -/

theorem nb_toBytes_add (b : Nat) : ∀ (a : Nat) (v : Int),
    Int.toBytes (a + b) v = Int.toBytes a v ++ Int.toBytes b (v / 256 ^ a)
  | 0, v => by simp [Int.toBytes]
  | a + 1, v => by
    rw [Nat.add_right_comm, Int.toBytes, Int.toBytes, nb_toBytes_add b a (v / 256),
      Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm 256]
    rfl

theorem nb_cellsAt_two (k : Nat) (b : BitVec 64) (f : Nat → Int) :
    CellsAt k b f 2 = cell k b (f 0) ⋆ cell k (b + BitVec.ofNat 64 k) (f 1) := by
  show (CellsAt k b f 0 ⋆ _) ⋆ _ = _
  rw [CellsAt, sep_comm emp, sep_emp, show cellAddr k b 0 = b by simp [cellAddr], cellAddr,
    Nat.mul_one]

/-- Cells `i` and `i + 1` of `8`-byte cells as one block of 16 bytes. -/
theorem nb_cellsAt_pair (a : BitVec 64) (vs : Nat → Int) {n i : Nat} (h : i + 2 ≤ n) :
    ∃ F, CellsAt 8 a vs n = Eq ((Int.toBytes 8 (vs i) ++ Int.toBytes 8 (vs (i + 1))).At
      (cellAddr 8 a i)) ⋆ F := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + (2 + r) := ⟨n - (i + 2), by omega⟩
  rw [CellsAt.append 8 a vs i (2 + r), CellsAt.append 8 (cellAddr 8 a i) _ 2 r, nb_cellsAt_two,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length]
  refine ⟨CellsAt 8 a vs i ⋆ CellsAt 8 (cellAddr 8 (cellAddr 8 a i) 2) (fun j => vs (i + (2 + j))) r, ?_⟩
  simp only [Nat.add_zero, cellAddr]
  ac_rfl

/-- A 16-byte load from two adjacent cells of an 8-byte array in a frame. -/
theorem nb_pair_load {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {F : Mem 64 → Prop} (h : m =⋆ CellsAt 8 a vs n ⋆ F) (hi : i + 2 ≤ n) :
    ∃ F', m =⋆ Eq ((Int.toBytes 8 (vs i) ++ Int.toBytes 8 (vs (i + 1))).At
      (cellAddr 8 a i)) ⋆ F' := by
  obtain ⟨G, hG⟩ := nb_cellsAt_pair a vs hi
  rw [hG, sep_assoc] at h; exact ⟨_, h⟩

/-! ## Two adjacent 8-byte fields of a region as one 16-byte block -/

/-- Fields `f`, `g` (`g` 8 bytes after `f`, both 8 wide) as one 16-byte block. -/
theorem pair_focus {α : Type} [DecidableEq α] (R : Region α) (b : α → Int) {f g : α}
    (hfg : f ≠ g) (hwf : R.width f = 8) (hwg : R.width g = 8)
    (ha : R.addr g = R.addr f + 8#64) :
    R.At b = Eq ((Int.toBytes 8 (b f) ++ Int.toBytes 8 (b g)).At (R.addr f)) ⋆
      R.cells ((R.all.erase f).erase g) b := by
  rw [R.focus b f]
  unfold Region.rest
  rw [R.cells_focus b (List.mem_erase_of_ne (Ne.symm hfg) |>.2 (R.complete g))
    (R.nodup.erase f), ← sep_assoc,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length])]
  simp only [cell, hwf, hwg, ha, Int.toBytes_length]

/-- The 16-byte block of fields `f`, `g`, for a load. -/
theorem pair_load {α : Type} [DecidableEq α] (R : Region α) {b : α → Int} {F : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ R.At b ⋆ F) {f g : α}
    (hfg : f ≠ g) (hwf : R.width f = 8) (hwg : R.width g = 8)
    (ha : R.addr g = R.addr f + 8#64) :
    m =⋆ Eq ((Int.toBytes 8 (b f) ++ Int.toBytes 8 (b g)).At (R.addr f)) ⋆
      (R.cells ((R.all.erase f).erase g) b ⋆ F) := by
  rw [pair_focus R b hfg hwf hwg ha, sep_assoc] at h; exact h

/-- Storing a 16-byte value whose bytes are those of `x` then `y` into fields `f`, `g`. -/
theorem pair_store {α : Type} [DecidableEq α] (R : Region α) {b : α → Int} {F : Mem 64 → Prop}
    {m : Mem 64} (h : m =⋆ R.At b ⋆ F) {f g : α}
    (hfg : f ≠ g) (hwf : R.width f = 8) (hwg : R.width g = 8)
    (ha : R.addr g = R.addr f + 8#64) (w x y : Int)
    (hv : Int.toBytes 16 w = Int.toBytes 8 x ++ Int.toBytes 8 y) :
    m.storeInt (R.addr f) 16 w =⋆ R.At (setF (setF b f x) g y) ⋆ F := by
  have h1 := pair_load R h hfg hwf hwg ha
  have hs := Mem.storeInt_sep _ 16 _ _ m ⟨h1, by simp [Int.toBytes_length]⟩ w
  rw [hv] at hs
  rw [pair_focus R _ hfg hwf hwg ha, sep_assoc]
  have e : R.cells ((R.all.erase f).erase g) (setF (setF b f x) g y) =
      R.cells ((R.all.erase f).erase g) b := by
    apply Region.cells_congr
    intro k hk
    have hkg : k ≠ g := fun e => (R.nodup.erase f).not_mem_erase (e ▸ hk)
    have hkf : k ≠ f := fun e => R.nodup.not_mem_erase (e ▸ List.mem_of_mem_erase hk)
    rw [setF_ne _ _ hkg, setF_ne _ _ hkf]
  rw [e]; simp only [setF_self, setF_ne _ _ hfg]
  exact hs

end Track4.Sp.Fn.NautyBody

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

/-- **The entry's stack as the frame region**: the return address, the reservation's top 136
bytes and the six stack arguments are the slots of `frR (sp - 136)`. -/
theorem entry_frame {m : Mem 64} {ra : Int64} {sp sb ws pc : BitVec 64} {M n d : Nat}
    {Y : Mem 64 → Prop} (hd : 136 ≤ d) (hd' : d < 2 ^ 32)
    (h : m =⋆ RetCell ra sp ⋆ (Kraken.Stack.Reserve d sp ⋆ (NautyArgs sp sb ws pc M n ⋆ Y))) :
    ∃ fv : FrF → Int, (m =⋆ (frR (sp - 136)).At fv ⋆ (Owned (d - 136) (sp - BitVec.ofNat 64 d) ⋆ Y)) ∧
      fv .ret = ra.toBitVec.toInt ∧ fv .aSb = ptr sb ∧ fv .aWs = ptr ws ∧
      (BitVec.ofInt 64 (fv .aWsz)).setWidth 32 = BitVec.ofInt 32 ((2 * wsPairs * M : Nat) : Int) ∧
      (BitVec.ofInt 64 (fv .aM)).setWidth 32 = BitVec.ofInt 32 (M : Int) ∧
      (BitVec.ofInt 64 (fv .aN)).setWidth 32 = BitVec.ofInt 32 (n : Int) ∧
      fv .aPc = ptr pc := by
  rw [reserve_split sp d hd hd'] at h
  have e : (RetCell ra sp ⋆ ((Owned (d - 136) (sp - BitVec.ofNat 64 d) ⋆ Owned 136 (sp - 136)) ⋆
      (NautyArgs sp sb ws pc M n ⋆ Y))) =
      ((Owned 136 (sp - 136) ⋆ (RetCell ra sp ⋆ NautyArgs sp sb ws pc M n)) ⋆
        (Owned (d - 136) (sp - BitVec.ofNat 64 d) ⋆ Y)) := by ac_rfl
  rw [e] at h
  obtain ⟨mA, mB, hu, hdj, hA, hB⟩ := h
  obtain ⟨mo, mr, u1, d1, ho, mr1, mr2, u2, d2, hret, mx1, mx2, u3, d3, hsb, my1, my2, u4, d4,
    hws, mz1, mz2, u5, d5, ⟨v3, hv3, h3⟩, mw1, mw2, u6, d6, ⟨v4, hv4, h4⟩, mq1, mq2, u7, d7,
    ⟨v5, hv5, h5⟩, hpc⟩ := hA
  obtain ⟨b, hb⟩ := pre_of_owned ho
  let fv : FrF → Int := fun f => match f with
    | .ret => ra.toBitVec.toInt | .aSb => ptr sb | .aWs => ptr ws | .aWsz => v3.toInt
    | .aM => v4.toInt | .aN => v5.toInt | .aPc => ptr pc | f => b f
  have hpre : (frR (sp - 136)).cells FrF.pre fv = (frR (sp - 136)).cells FrF.pre b :=
    Region.cells_congr _ fun f hf => by
      simp only [FrF.pre, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨fv, ⟨mA, mB, hu, hdj, ?_, hB⟩, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · show (frR (sp - 136)).cells (FrF.pre ++ FrF.post) fv mA
    rw [cells_append, hpre, cells_post,
      show sp - 136 + 0x88#64 = sp by bv_omega, show sp - 136 + 0x90#64 = sp + 8 by bv_omega,
      show sp - 136 + 0x98#64 = sp + 16 by bv_omega, show sp - 136 + 0xa0#64 = sp + 24 by bv_omega,
      show sp - 136 + 0xa8#64 = sp + 32 by bv_omega, show sp - 136 + 0xb0#64 = sp + 40 by bv_omega,
      show sp - 136 + 0xb8#64 = sp + 48 by bv_omega]
    exact ⟨mo, mr, u1, d1, hb, mr1, mr2, u2, d2, hret, mx1, mx2, u3, d3, hsb, my1, my2, u4, d4,
      hws, mz1, mz2, u5, d5, h3, mw1, mw2, u6, d6, h4, mq1, mq2, u7, d7, h5, hpc⟩
  · show (BitVec.ofInt 64 v3.toInt).setWidth 32 = _; rw [BitVec.ofInt_toInt]; exact hv3
  · show (BitVec.ofInt 64 v4.toInt).setWidth 32 = _; rw [BitVec.ofInt_toInt]; exact hv4
  · show (BitVec.ofInt 64 v5.toInt).setWidth 32 = _; rw [BitVec.ofInt_toInt]; exact hv5

end Track4.Sp.Fn.NautyBody
