import Track4.Lib.Refine

/-!
# `refine`'s stack frame

`refine` pushes six registers and reserves `0xc8` bytes: from the entry `rsp` `r` (the return
address), its frame is the `0xf8` bytes from `r - 0xf8`, which `rsp` points at in the body. The
frame is a `Region` (`frameR r`) of 30 slots (the offsets from `rsp` gcc uses, 4 or 8 bytes) and
the six saved registers. Below it, the `0x20` bytes the callees use (`memset`, `nextelement`:
return address only; `nauty_zalloc`: return address and 24 bytes), so `refine` reserves
`0x118 = 280` bytes.
-/

namespace Track4.Fn.RefineP

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF sepList)

/-- The slots of `refine`'s frame, by their offset from the body's `rsp`. -/
inductive RF where
  | s00 | s08 | s10 | s18 | s1c | s20 | s24 | s28 | s30 | s38 | s40 | s48 | s50 | s58 | s5c
  | s60 | s68 | s70 | s74 | s78 | s80 | s88 | s90 | s98 | s9c | sa0 | sa8 | sb0 | sb8 | sc0
  | rbx | rbp | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

namespace RF

/-- The slot's offset from the body's `rsp`. -/
def off : RF → Nat
  | s00 => 0x00 | s08 => 0x08 | s10 => 0x10 | s18 => 0x18 | s1c => 0x1c | s20 => 0x20
  | s24 => 0x24 | s28 => 0x28 | s30 => 0x30 | s38 => 0x38 | s40 => 0x40 | s48 => 0x48
  | s50 => 0x50 | s58 => 0x58 | s5c => 0x5c | s60 => 0x60 | s68 => 0x68 | s70 => 0x70
  | s74 => 0x74 | s78 => 0x78 | s80 => 0x80 | s88 => 0x88 | s90 => 0x90 | s98 => 0x98
  | s9c => 0x9c | sa0 => 0xa0 | sa8 => 0xa8 | sb0 => 0xb0 | sb8 => 0xb8 | sc0 => 0xc0
  | rbx => 0xc8 | rbp => 0xd0 | r12 => 0xd8 | r13 => 0xe0 | r14 => 0xe8 | r15 => 0xf0

/-- The slot's width. -/
def width : RF → Nat
  | s18 | s1c | s20 | s24 | s58 | s5c | s70 | s74 | s98 | s9c => 4
  | _ => 8

/-- The slots in address order. -/
def all : List RF :=
  [s00, s08, s10, s18, s1c, s20, s24, s28, s30, s38, s40, s48, s50, s58, s5c, s60, s68, s70,
   s74, s78, s80, s88, s90, s98, s9c, sa0, sa8, sb0, sb8, sc0, rbx, rbp, r12, r13, r14, r15]

theorem mem_all (f : RF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end RF

/-- The frame below the entry `rsp` `r`: slot `f` at `r - 0xf8 + f.off`. -/
def frameR (r : BitVec 64) : Region RF where
  all := RF.all
  width := RF.width
  addr f := r - 248#64 + BitVec.ofNat 64 f.off
  nodup := RF.nodup_all
  complete := RF.mem_all

/-! ## The frame as owned bytes -/

/-- The fields `l` tile the offsets from `o`. -/
def offTiles : List RF → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && offTiles l (o + f.width)

theorem cells_owned (r : BitVec 64) : ∀ (l : List RF) (o : Nat), l.Nodup → offTiles l o = true →
    (l.map RF.width).sum ≤ 2 ^ 64 →
    ∀ m, Owned (l.map RF.width).sum (r - 248#64 + BitVec.ofNat 64 o) m →
      ∃ b, (frameR r).cells l b m
  | [], o, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, hnd, ht, hs, m, h => by
    simp only [offTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at h hs
    rw [Owned.split _ _ _ hs] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := cells_owned r l (o + f.width) hnd.2 ht.2 (by omega) m2
      (by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h2)
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · show cell (RF.width f) (r - 248#64 + BitVec.ofNat 64 f.off) (setF b f v f) m1
      rw [Track4.NautyState.setF_self, ht.1]; exact hv
    · have e := (frameR r).cells_congr (l := l) (b := setF b f v) (b' := b) fun g hg => by
        rw [Track4.NautyState.setF_ne]; rintro rfl; exact hnd.1 hg
      show (frameR r).cells l (setF b f v) m2
      rw [e]; exact hb

theorem owned_cells (r : BitVec 64) : ∀ (l : List RF) (o : Nat), offTiles l o = true →
    (l.map RF.width).sum ≤ 2 ^ 64 → ∀ b m, (frameR r).cells l b m →
      Owned (l.map RF.width).sum (r - 248#64 + BitVec.ofNat 64 o) m
  | [], o, _, _, b, m, h => by
      show Owned 0 _ m
      rw [Owned.zero]; exact h
  | f :: l, o, ht, hs, b, m, h => by
    simp only [offTiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    rw [Owned.split _ _ _ hs]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, owned_of_cell (v := b f) ?_, ?_⟩
    · have : cell (RF.width f) (r - 248#64 + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact this
    · have := owned_cells r l (o + f.width) ht.2 (by omega) b m2 h2
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem all_sum : (RF.all.map RF.width).sum = 248 := by decide
theorem all_tiles : offTiles RF.all 0 = true := by decide

/-- The frame's `248` bytes, contents unknown, are the region with some values. -/
theorem frame_of_owned {r : BitVec 64} {m : Mem 64} (h : Owned 248 (r - 248#64) m) :
    ∃ b, (frameR r).At b m := by
  have := cells_owned r RF.all 0 RF.nodup_all all_tiles (by rw [all_sum]; decide) m
    (by rw [all_sum]; show Owned 248 (r - 248#64 + 0#64) m; rw [BitVec.add_zero]; exact h)
  exact this

theorem owned_of_frame {r : BitVec 64} {b : RF → Int} {m : Mem 64} (h : (frameR r).At b m) :
    Owned 248 (r - 248#64) m := by
  have := owned_cells r RF.all 0 all_tiles (by rw [all_sum]; decide) b m h
  rw [all_sum] at this; exact (BitVec.add_zero (r - 248#64)) ▸ this

/-- `refine`'s stack reservation: the callees' `32` bytes and the frame. -/
theorem reserve280 (r : BitVec 64) :
    Reserve 280 r = Owned 32 (r - 280#64) ⋆ Owned 248 (r - 248#64) := by
  rw [Reserve, show (280 : Nat) = 32 + 248 from rfl, Owned.split 32 248 _ (by omega)]
  congr 2; bv_omega

end Track4.Fn.RefineP
