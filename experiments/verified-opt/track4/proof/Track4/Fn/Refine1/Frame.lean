import Track4.Fn.Refine1.Prog
import Track4.Lib.Refine
import Track4.Fn.KStep

/-!
# `refine1`'s stack frame

`refine1` pushes six registers and reserves 168 bytes: from the entry `rsp` `r`, the frame is the
216 bytes from `a = r - 216` (the `rsp` of the body). `frameR a` lists its slots (`FrameF`): the
locals gcc keeps there (offsets from `a`, widths 4 or 8) and the six saved registers. Above it
are the return address (at `r = a + 216`) and the stack arguments `active` (`a + 0xe0`), `code`
(`a + 0xe8`), `m` (`a + 0xf0`), `n` (`a + 0xf8`).

Slot values are `Int`s as `cell` stores them; the invariants state them as
`BitVec.ofInt w (b f) = …`, the form a load of the slot yields.
-/

namespace Track4.Fn.Refine1

open Track4.NautyState
open Kraken.X64.Stack (Owned)
open Std.ExtHashMap

/-- The slots of `refine1`'s frame, in address order. -/
inductive FrameF where
  | u0 | c8 | cell1 | ws0 | g | endp | cell1x | code | ptn | off4 | lab | level | cell2 | cell1y
  | hint | sv13 | wperm | cnt | labc | off4p | maxpos | diff | nc | lab8 | uA0
  | sRbx | sRbp | sR12 | sR13 | sR14 | sR15
  deriving DecidableEq, Repr

namespace FrameF

/-- The slot's offset from the body's `rsp`. -/
def off : FrameF → Nat
  | .u0 => 0x00 | .c8 => 0x08 | .cell1 => 0x0c | .ws0 => 0x10 | .g => 0x18 | .endp => 0x20
  | .cell1x => 0x28 | .code => 0x30 | .ptn => 0x38 | .off4 => 0x40 | .lab => 0x48
  | .level => 0x50 | .cell2 => 0x54 | .cell1y => 0x58 | .hint => 0x60 | .sv13 => 0x64
  | .wperm => 0x68 | .cnt => 0x70 | .labc => 0x78 | .off4p => 0x80 | .maxpos => 0x88
  | .diff => 0x8c | .nc => 0x90 | .lab8 => 0x98 | .uA0 => 0xa0
  | .sRbx => 0xa8 | .sRbp => 0xb0 | .sR12 => 0xb8 | .sR13 => 0xc0 | .sR14 => 0xc8
  | .sR15 => 0xd0

/-- The slot's width in bytes. -/
def width : FrameF → Nat
  | .c8 | .cell1 | .level | .cell2 | .hint | .sv13 | .maxpos | .diff => 4
  | _ => 8

/-- The slots in address order. -/
def all : List FrameF :=
  [.u0, .c8, .cell1, .ws0, .g, .endp, .cell1x, .code, .ptn, .off4, .lab, .level, .cell2, .cell1y,
   .hint, .sv13, .wperm, .cnt, .labc, .off4p, .maxpos, .diff, .nc, .lab8, .uA0,
   .sRbx, .sRbp, .sR12, .sR13, .sR14, .sR15]

theorem mem_all (f : FrameF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end FrameF

/-- The frame at the body's `rsp` `a`. -/
def frameR (a : BitVec 64) : Region FrameF where
  all := FrameF.all
  width := FrameF.width
  addr f := a + BitVec.ofNat 64 f.off
  nodup := FrameF.nodup_all
  complete := FrameF.mem_all

theorem frameR_size (a : BitVec 64) : (frameR a).size = 216 := by
  show (FrameF.all.map FrameF.width).sum = 216
  decide

/-- The slots `l` tile the offsets from `o`. -/
def tilesNat : List FrameF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && tilesNat l (o + f.width)

theorem tilesNat_all : tilesNat FrameF.all 0 = true := by decide

theorem sum_width_le : ∀ (l : List FrameF), (l.map FrameF.width).sum ≤ 8 * l.length
  | [] => by simp
  | f :: l => by
    have := sum_width_le l
    have : f.width ≤ 8 := by cases f <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Owned bytes are the slots `l`, with some values. -/
theorem cells_of_owned (a : BitVec 64) : ∀ (l : List FrameF) (o : Nat), tilesNat l o = true →
    l.Nodup → 8 * l.length ≤ 2 ^ 32 → ∀ m, Owned (l.map FrameF.width).sum (a + BitVec.ofNat 64 o) m →
      ∃ b, (frameR a).cells l b m
  | [], _, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, ht, hnd, hl, m, h => by
    simp only [tilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at h
    have hs := sum_width_le l
    simp only [List.length_cons] at hl
    have hfw : f.width ≤ 8 := by cases f <;> decide
    rw [Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
    obtain ⟨b, hb⟩ := cells_of_owned a l (o + f.width) ht.2 (List.nodup_cons.1 hnd).2 (by omega) m2 h2
    have hnot : f ∉ l := (List.nodup_cons.1 hnd).1
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · simp only [frameR, setF_self]; rw [ht.1]; exact hv
    · have e : (frameR a).cells l (setF b f v) = (frameR a).cells l b :=
        Region.cells_congr _ fun g hg => by rw [setF_ne]; rintro rfl; exact hnot hg
      show (frameR a).cells l (setF b f v) m2
      rw [e]; exact hb

theorem owned_of_cells (a : BitVec 64) : ∀ (l : List FrameF) (o : Nat), tilesNat l o = true →
    8 * l.length ≤ 2 ^ 32 → ∀ b m, (frameR a).cells l b m →
      Owned (l.map FrameF.width).sum (a + BitVec.ofNat 64 o) m
  | [], _, _, _, b, m, h => ⟨[], rfl, by
      simp only [Region.cells, List.map_nil, sepList] at h
      simpa [Std.ExtHashMap.emp, List.At, eq_comm] using h⟩
  | f :: l, o, ht, hl, b, m, h => by
    simp only [tilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons]
    have hs := sum_width_le l
    simp only [List.length_cons] at hl
    have hfw : f.width ≤ 8 := by cases f <;> decide
    rw [Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, ?_, ?_⟩
    · have : cell f.width (a + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact owned_of_cell this
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact owned_of_cells a l (o + f.width) ht.2 (by omega) b m2 h2

/-- The frame's 216 bytes, with unknown contents. -/
theorem frame_of_owned {a : BitVec 64} {m : Mem 64} (h : Owned 216 a m) : ∃ b, (frameR a).At b m :=
  cells_of_owned a FrameF.all 0 tilesNat_all FrameF.nodup_all (by decide) m
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (List.map FrameF.width FrameF.all).sum = 216 by decide]; exact h)

theorem owned_of_frame {a : BitVec 64} {b : FrameF → Int} {m : Mem 64} (h : (frameR a).At b m) :
    Owned 216 a m := by
  have := owned_of_cells a FrameF.all 0 tilesNat_all (by decide) b m h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (List.map FrameF.width FrameF.all).sum = 216 by decide] at this
  exact this

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {x y : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At x) ⋆ F) (e : x = y) : m =⋆ Eq (bs.At y) ⋆ F := e ▸ h

end Track4.Fn.Refine1
