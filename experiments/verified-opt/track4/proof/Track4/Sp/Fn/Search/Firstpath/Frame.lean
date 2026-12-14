import Track4.Sp.Fn.Search.Spec
import Track4.Sp.Fn.Doref.Frame

/-!
# `firstpathnode0`'s stack frame

`firstpathnode0` (chunk 20, `0x403000`) pushes six registers and reserves 88 bytes: from the
entry `rsp` `r` (the return-address cell), the frame is the 136 bytes from `a = r - 136` (the
`rsp` of the body). `frameR a` lists its slots (`FP`), offsets from `a` and widths as gcc uses
them (found by following `rsp` through every path of the function):

| slot | off | w | contents |
|---|---|---|---|
| `u00` | `0x00` | 8 | unused |
| `v08` | `0x08` | 8 | `2 * level` (leaf path, 8 bytes) or `tv1` (internal path, low 4 bytes) |
| `labS` | `0x10` | 8 | `lab` (the loop keeps `r13` for `tv`) |
| `u18` | `0x18` | 4 | unused |
| `lvl1` | `0x1c` | 4 | `level + 1` |
| `tcThis` | `0x20` | 8 | `tcnode_this` |
| `s28`, `s30` | `0x28`, `0x30` | 8 | `fixedpts` word address and bit (across the child call) |
| `kill` | `0x38` | 4 | `nauty_kill_request`'s copy, then `childcount` |
| `nc` | `0x3c` | 4 | `numcells` (`doref`'s `&numcells`) |
| `tcsz` | `0x40` | 4 | `tcellsize` (`maketargetcell`'s `&tcellsize`) |
| `tc` | `0x44` | 4 | `tc` (`maketargetcell`'s `&tc`) |
| `qinv` | `0x48` | 4 | `qinvar` (`doref`'s `&qinvar`) |
| `rcode` | `0x4c` | 4 | `refcode` (`doref`'s `&code`) |
| `u50` | `0x50` | 8 | unused |
| `sRbx` … `sR15` | `0x58` … `0x80` | 8 | the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` |

Slot values are `Int`s as `cell` stores them.

* `reserve_split`: the caller's reservation of `D ≥ 136` bytes is the frame's 136 bytes and the
  `D - 136` below them.
* `Body E b X s`: `s.dmem` is the frame (slots `b`), the stack below it, the return address and
  `X`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse

/-- The slots of `firstpathnode0`'s frame, in address order. -/
inductive FP where
  | u00 | v08 | labS | u18 | lvl1 | tcThis | s28 | s30 | kill | nc | tcsz | tc | qinv | rcode
  | u50 | sRbx | sRbp | sR12 | sR13 | sR14 | sR15
  deriving DecidableEq, Repr

namespace FP

/-- The slot's offset from the body's `rsp`. -/
def off : FP → Nat
  | .u00 => 0x00 | .v08 => 0x08 | .labS => 0x10 | .u18 => 0x18 | .lvl1 => 0x1c
  | .tcThis => 0x20 | .s28 => 0x28 | .s30 => 0x30 | .kill => 0x38 | .nc => 0x3c
  | .tcsz => 0x40 | .tc => 0x44 | .qinv => 0x48 | .rcode => 0x4c | .u50 => 0x50
  | .sRbx => 0x58 | .sRbp => 0x60 | .sR12 => 0x68 | .sR13 => 0x70 | .sR14 => 0x78
  | .sR15 => 0x80

/-- The slot's width in bytes. -/
def width : FP → Nat
  | .u18 | .lvl1 | .kill | .nc | .tcsz | .tc | .qinv | .rcode => 4
  | _ => 8

/-- The slots in address order. -/
def all : List FP :=
  [.u00, .v08, .labS, .u18, .lvl1, .tcThis, .s28, .s30, .kill, .nc, .tcsz, .tc, .qinv, .rcode,
   .u50, .sRbx, .sRbp, .sR12, .sR13, .sR14, .sR15]

theorem mem_all (f : FP) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end FP

/-- The frame at the body's `rsp` `a`. -/
def frameR (a : BitVec 64) : Region FP where
  all := FP.all
  width := FP.width
  addr f := a + BitVec.ofNat 64 f.off
  nodup := FP.nodup_all
  complete := FP.mem_all

theorem frameR_size (a : BitVec 64) : (frameR a).size = 136 := by
  show (FP.all.map FP.width).sum = 136
  decide

/-- The slots `l` tile the offsets from `o`. -/
def tilesNat : List FP → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && tilesNat l (o + f.width)

theorem tilesNat_all : tilesNat FP.all 0 = true := by decide

theorem sum_width_le : ∀ (l : List FP), (l.map FP.width).sum ≤ 8 * l.length
  | [] => by simp
  | f :: l => by
    have := sum_width_le l
    have : f.width ≤ 8 := by cases f <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Owned bytes are the slots `l`, with some values. -/
theorem cells_of_owned (a : BitVec 64) : ∀ (l : List FP) (o : Nat), tilesNat l o = true →
    l.Nodup → 8 * l.length ≤ 2 ^ 32 → ∀ m,
      Owned (l.map FP.width).sum (a + BitVec.ofNat 64 o) m →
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
    obtain ⟨b, hb⟩ :=
      cells_of_owned a l (o + f.width) ht.2 (List.nodup_cons.1 hnd).2 (by omega) m2 h2
    have hnot : f ∉ l := (List.nodup_cons.1 hnd).1
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · simp only [frameR, setF_self]; rw [ht.1]; exact hv
    · have e : (frameR a).cells l (setF b f v) = (frameR a).cells l b :=
        Region.cells_congr _ fun g hg => by rw [setF_ne]; rintro rfl; exact hnot hg
      show (frameR a).cells l (setF b f v) m2
      rw [e]; exact hb

theorem owned_of_cells (a : BitVec 64) : ∀ (l : List FP) (o : Nat), tilesNat l o = true →
    8 * l.length ≤ 2 ^ 32 → ∀ b m, (frameR a).cells l b m →
      Owned (l.map FP.width).sum (a + BitVec.ofNat 64 o) m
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

/-- The frame's 136 bytes, with unknown contents. -/
theorem frame_of_owned {a : BitVec 64} {m : Mem 64} (h : Owned 136 a m) :
    ∃ b, (frameR a).At b m :=
  cells_of_owned a FP.all 0 tilesNat_all FP.nodup_all (by decide) m
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (List.map FP.width FP.all).sum = 136 by decide]; exact h)

theorem owned_of_frame {a : BitVec 64} {b : FP → Int} {m : Mem 64} (h : (frameR a).At b m) :
    Owned 136 a m := by
  have := owned_of_cells a FP.all 0 tilesNat_all (by decide) b m h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (List.map FP.width FP.all).sum = 136 by decide] at this
  exact this

theorem frame_load {a : BitVec 64} {b : FP → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FP) :
    m =⋆ Eq ((Int.toBytes f.width (b f)).At (a + BitVec.ofNat 64 f.off)) ⋆
      ((frameR a).rest b f ⋆ F) :=
  (frameR a).load h f

theorem frame_store {a : BitVec 64} {b : FP → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (f : FP) (v : Int) :
    m.storeInt (a + BitVec.ofNat 64 f.off) f.width v =⋆ (frameR a).At (setF b f v) ⋆ F :=
  (frameR a).store h f v

/-- The caller's reservation of `D ≥ 136` bytes below `r`: the `D - 136` bytes below the frame,
then the frame's 136. -/
theorem reserve_split {D : Nat} (r : BitVec 64) (hD : 136 ≤ D) (hD' : D < 2 ^ 64) :
    Reserve D r = Owned (D - 136) (r - BitVec.ofNat 64 D) ⋆ Owned 136 (r - 136#64) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 136 := ⟨D - 136, by omega⟩
  rw [Reserve, Owned.split _ _ _ (by omega), show k + 136 - 136 = k by omega]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What stays fixed in `firstpathnode0`'s body: the entry state `t` (its `rsp` `r` and the
registers to restore), the return address, the stack reserved by the caller (`D`), and the
memory `X` beside the frame. -/
structure Env where
  t : MachineData
  ra : Int64
  D : Nat

namespace Env
variable (E : Env)

/-- The entry `rsp` (the return address cell). -/
abbrev r : BitVec 64 := E.t.regs.rsp.toBitVec
/-- The body's `rsp`. -/
abbrev a : BitVec 64 := E.t.regs.rsp.toBitVec - 136#64

end Env

/-- The stack outside the frame: the `D - 136` bytes below it and the return address. -/
def Outer (E : Env) : Mem 64 → Prop :=
  Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ RetCell E.ra E.r

/-- The whole memory: the frame with slots `b`, the stack outside it, and `X`. -/
def Body (E : Env) (b : FP → Int) (X : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)

/-- The saved-register slots hold the entry registers. -/
structure Saved (E : Env) (b : FP → Int) : Prop where
  rbx : b .sRbx = E.t.regs.rbx.toBitVec.toInt
  rbp : b .sRbp = E.t.regs.rbp.toBitVec.toInt
  r12 : b .sR12 = E.t.regs.r12.toBitVec.toInt
  r13 : b .sR13 = E.t.regs.r13.toBitVec.toInt
  r14 : b .sR14 = E.t.regs.r14.toBitVec.toInt
  r15 : b .sR15 = E.t.regs.r15.toBitVec.toInt

theorem Saved.set {E : Env} {b : FP → Int} (h : Saved E b) {f : FP} (v : Int)
    (hf : f ≠ .sRbx ∧ f ≠ .sRbp ∧ f ≠ .sR12 ∧ f ≠ .sR13 ∧ f ≠ .sR14 ∧ f ≠ .sR15) :
    Saved E (setF b f v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  exact ⟨by rw [setF_ne _ _ (Ne.symm h1)]; exact h.rbx,
    by rw [setF_ne _ _ (Ne.symm h2)]; exact h.rbp,
    by rw [setF_ne _ _ (Ne.symm h3)]; exact h.r12, by rw [setF_ne _ _ (Ne.symm h4)]; exact h.r13,
    by rw [setF_ne _ _ (Ne.symm h5)]; exact h.r14, by rw [setF_ne _ _ (Ne.symm h6)]; exact h.r15⟩

end Track4.Sp.Search.Firstpath
