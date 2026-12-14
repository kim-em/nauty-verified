import Track4.Sp.Fn.Search.Firstpath.Stack

/-!
# `othernode0`'s stack frame

`othernode0` (chunk 19, `0x402250`) pushes the same six registers and reserves the same 88
bytes as `firstpathnode0` (so `Firstpath.Env`, `Outer`, `Low`, `reserve_split`, `outer_cut` and
`low_reserve` apply unchanged), but uses its slots differently. From the body's `rsp`
`a = r - 136` (found by following `rsp` through every path of the function in `sparse.dis`):

| slot | off | w | contents |
|---|---|---|---|
| `u00` | `0x00` | 8 | unused |
| `v08` | `0x08` | 8 | `2 * (level + 1)` (dead), `refcode` / `tv1` / `numorbits` (low 4 bytes), the hint index |
| `s10` | `0x10` | 8 | `refcode` (low 4 bytes, hinted path) or the `fixedpts` bit (across the child call) |
| `s18` | `0x18` | 8 | the `fixedpts` word offset (across the child call) |
| `tcThis` | `0x20` | 8 | `tcnode_this` (saved across the children) |
| `ret` | `0x28` | 4 | `level - 1`, then the return value |
| `nc` | `0x2c` | 4 | `numcells` (`doref`'s `&numcells`) |
| `u30`, `u38` | `0x30`, `0x38` | 8, 4 | unused |
| `code` | `0x3c` | 4 | `refcode` (`doref`'s `&code`) |
| `tcsz` | `0x40` | 4 | `tcellsize` (`maketargetcell`'s `&tcellsize`) |
| `tc` | `0x44` | 4 | `tc` (`maketargetcell`'s `&cellpos`) |
| `qinv` | `0x48` | 4 | `qinvar` (`doref`'s `&qinvar`) |
| `sr` | `0x4c` | 4 | `sr` (`testcanlab`'s `&samerows`) |
| `u50` | `0x50` | 8 | unused |
| `sRbx` … `sR15` | `0x58` … `0x80` | 8 | the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` |

* `OBody E b X s`: `s.dmem` is the frame (slots `b`), the stack below it, the return address
  and `X`; `OSaved E b`: the saved-register slots hold the entry registers.
* `obody_of_call`, `obody_call` (the callee's view of the stack at a call after `k` bytes of
  pushes), `obody_load`, `obody_store`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse
open Track4.Sp.Search.Firstpath (Env Outer Low reserve_split outer_cut low_reserve)

/-- The slots of `othernode0`'s frame, in address order. -/
inductive OP where
  | u00 | v08 | s10 | s18 | tcThis | ret | nc | u30 | u38 | code | tcsz | tc | qinv | sr
  | u50 | sRbx | sRbp | sR12 | sR13 | sR14 | sR15
  deriving DecidableEq, Repr

namespace OP

/-- The slot's offset from the body's `rsp`. -/
def off : OP → Nat
  | .u00 => 0x00 | .v08 => 0x08 | .s10 => 0x10 | .s18 => 0x18 | .tcThis => 0x20
  | .ret => 0x28 | .nc => 0x2c | .u30 => 0x30 | .u38 => 0x38 | .code => 0x3c
  | .tcsz => 0x40 | .tc => 0x44 | .qinv => 0x48 | .sr => 0x4c | .u50 => 0x50
  | .sRbx => 0x58 | .sRbp => 0x60 | .sR12 => 0x68 | .sR13 => 0x70 | .sR14 => 0x78
  | .sR15 => 0x80

/-- The slot's width in bytes. -/
def width : OP → Nat
  | .ret | .nc | .u38 | .code | .tcsz | .tc | .qinv | .sr => 4
  | _ => 8

/-- The slots in address order. -/
def all : List OP :=
  [.u00, .v08, .s10, .s18, .tcThis, .ret, .nc, .u30, .u38, .code, .tcsz, .tc, .qinv, .sr,
   .u50, .sRbx, .sRbp, .sR12, .sR13, .sR14, .sR15]

theorem mem_all (f : OP) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end OP

/-- The frame at the body's `rsp` `a`. -/
def oframeR (a : BitVec 64) : Region OP where
  all := OP.all
  width := OP.width
  addr f := a + BitVec.ofNat 64 f.off
  nodup := OP.nodup_all
  complete := OP.mem_all

theorem oframeR_size (a : BitVec 64) : (oframeR a).size = 136 := by
  show (OP.all.map OP.width).sum = 136
  decide

/-- The slots `l` tile the offsets from `o`. -/
def otilesNat : List OP → Nat → Bool
  | [], _ => true
  | f :: l, o => f.off == o && otilesNat l (o + f.width)

theorem otilesNat_all : otilesNat OP.all 0 = true := by decide

theorem osum_width_le : ∀ (l : List OP), (l.map OP.width).sum ≤ 8 * l.length
  | [] => by simp
  | f :: l => by
    have := osum_width_le l
    have : f.width ≤ 8 := by cases f <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Owned bytes are the slots `l`, with some values. -/
theorem ocells_of_owned (a : BitVec 64) : ∀ (l : List OP) (o : Nat), otilesNat l o = true →
    l.Nodup → 8 * l.length ≤ 2 ^ 32 → ∀ m,
      Owned (l.map OP.width).sum (a + BitVec.ofNat 64 o) m →
      ∃ b, (oframeR a).cells l b m
  | [], _, _, _, _, m, h => ⟨fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | f :: l, o, ht, hnd, hl, m, h => by
    simp only [otilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at h
    have hs := osum_width_le l
    simp only [List.length_cons] at hl
    have hfw : f.width ≤ 8 := by cases f <;> decide
    rw [Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨v, hv⟩ := cell_of_owned h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2
    obtain ⟨b, hb⟩ :=
      ocells_of_owned a l (o + f.width) ht.2 (List.nodup_cons.1 hnd).2 (by omega) m2 h2
    have hnot : f ∉ l := (List.nodup_cons.1 hnd).1
    refine ⟨setF b f v, m1, m2, hu, hd, ?_, ?_⟩
    · simp only [oframeR, setF_self]; rw [ht.1]; exact hv
    · have e : (oframeR a).cells l (setF b f v) = (oframeR a).cells l b :=
        Region.cells_congr _ fun g hg => by rw [setF_ne]; rintro rfl; exact hnot hg
      show (oframeR a).cells l (setF b f v) m2
      rw [e]; exact hb

theorem oowned_of_cells (a : BitVec 64) : ∀ (l : List OP) (o : Nat), otilesNat l o = true →
    8 * l.length ≤ 2 ^ 32 → ∀ b m, (oframeR a).cells l b m →
      Owned (l.map OP.width).sum (a + BitVec.ofNat 64 o) m
  | [], _, _, _, b, m, h => ⟨[], rfl, by
      simp only [Region.cells, List.map_nil, sepList] at h
      simpa [Std.ExtHashMap.emp, List.At, eq_comm] using h⟩
  | f :: l, o, ht, hl, b, m, h => by
    simp only [otilesNat, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons]
    have hs := osum_width_le l
    simp only [List.length_cons] at hl
    have hfw : f.width ≤ 8 := by cases f <;> decide
    rw [Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    refine ⟨m1, m2, hu, hd, ?_, ?_⟩
    · have : cell f.width (a + BitVec.ofNat 64 f.off) (b f) m1 := h1
      rw [ht.1] at this; exact owned_of_cell this
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact oowned_of_cells a l (o + f.width) ht.2 (by omega) b m2 h2

/-- The frame's 136 bytes, with unknown contents. -/
theorem oframe_of_owned {a : BitVec 64} {m : Mem 64} (h : Owned 136 a m) :
    ∃ b, (oframeR a).At b m :=
  ocells_of_owned a OP.all 0 otilesNat_all OP.nodup_all (by decide) m
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show (List.map OP.width OP.all).sum = 136 by decide]; exact h)

theorem oowned_of_frame {a : BitVec 64} {b : OP → Int} {m : Mem 64} (h : (oframeR a).At b m) :
    Owned 136 a m := by
  have := oowned_of_cells a OP.all 0 otilesNat_all (by decide) b m h
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show (List.map OP.width OP.all).sum = 136 by decide] at this
  exact this

theorem oframe_load {a : BitVec 64} {b : OP → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (oframeR a).At b ⋆ F) (f : OP) :
    m =⋆ Eq ((Int.toBytes f.width (b f)).At (a + BitVec.ofNat 64 f.off)) ⋆
      ((oframeR a).rest b f ⋆ F) :=
  (oframeR a).load h f

theorem oframe_store {a : BitVec 64} {b : OP → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (oframeR a).At b ⋆ F) (f : OP) (v : Int) :
    m.storeInt (a + BitVec.ofNat 64 f.off) f.width v =⋆ (oframeR a).At (setF b f v) ⋆ F :=
  (oframeR a).store h f v

/-- The whole memory: the frame with slots `b`, the stack outside it, and `X`. -/
def OBody (E : Env) (b : OP → Int) (X : Mem 64 → Prop) (s : MachineData) : Prop :=
  s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ X)

/-- The saved-register slots hold the entry registers. -/
structure OSaved (E : Env) (b : OP → Int) : Prop where
  rbx : b .sRbx = E.t.regs.rbx.toBitVec.toInt
  rbp : b .sRbp = E.t.regs.rbp.toBitVec.toInt
  r12 : b .sR12 = E.t.regs.r12.toBitVec.toInt
  r13 : b .sR13 = E.t.regs.r13.toBitVec.toInt
  r14 : b .sR14 = E.t.regs.r14.toBitVec.toInt
  r15 : b .sR15 = E.t.regs.r15.toBitVec.toInt

theorem OSaved.set {E : Env} {b : OP → Int} (h : OSaved E b) {f : OP} (v : Int)
    (hf : f ≠ .sRbx ∧ f ≠ .sRbp ∧ f ≠ .sR12 ∧ f ≠ .sR13 ∧ f ≠ .sR14 ∧ f ≠ .sR15) :
    OSaved E (setF b f v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  exact ⟨by rw [setF_ne _ _ (Ne.symm h1)]; exact h.rbx,
    by rw [setF_ne _ _ (Ne.symm h2)]; exact h.rbp,
    by rw [setF_ne _ _ (Ne.symm h3)]; exact h.r12, by rw [setF_ne _ _ (Ne.symm h4)]; exact h.r13,
    by rw [setF_ne _ _ (Ne.symm h5)]; exact h.r14, by rw [setF_ne _ _ (Ne.symm h6)]; exact h.r15⟩

theorem obody_of_call {E : Env} {X : Mem 64 → Prop} (hD : 136 ≤ E.D) (hD' : E.D < 2 ^ 64)
    (h : E.t.dmem =⋆ RetCell E.ra E.r ⋆ (Reserve E.D E.r ⋆ X)) : ∃ b, OBody E b X E.t := by
  rw [reserve_split _ hD hD'] at h
  have e : (RetCell E.ra E.r ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆
      Owned 136 (E.r - 136#64)) ⋆ X)) =
      (Owned 136 E.a ⋆ ((Owned (E.D - 136) (E.r - BitVec.ofNat 64 E.D) ⋆ RetCell E.ra E.r) ⋆ X)) :=
    by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨b, hb⟩ := oframe_of_owned h1
  exact ⟨b, m1, m2, hu, hd, hb, h2⟩

theorem obody_load {E : Env} {b : OP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : OBody E b X s) (f : OP) :
    ∃ F, s.dmem =⋆ Eq ((Int.toBytes f.width (b f)).At (E.a + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, oframe_load h f⟩

theorem obody_store {E : Env} {b : OP → Int} {X : Mem 64 → Prop} {s : MachineData}
    (h : OBody E b X s) (f : OP) (v : Int) :
    s.dmem.storeInt (E.a + BitVec.ofNat 64 f.off) f.width v =⋆
      (oframeR E.a).At (setF b f v) ⋆ (Outer E ⋆ X) :=
  oframe_store h f v

/-- **The callee's view of the body's stack** (a call after `k` bytes of pushes, the callee
reserving `d`). -/
theorem obody_call (E : Env) (k d : Nat) (h : 144 + k + d ≤ E.D) (hD : E.D < 2 ^ 64)
    (b : OP → Int) (X : Mem 64 → Prop) :
    ((oframeR E.a).At b ⋆ (Outer E ⋆ X)) =
      (Owned 8 (E.a - BitVec.ofNat 64 (k + 8)) ⋆ (Reserve d (E.a - BitVec.ofNat 64 (k + 8)) ⋆
        (Owned k (E.a - BitVec.ofNat 64 k) ⋆ ((oframeR E.a).At b ⋆ (Low E k d ⋆ X))))) := by
  rw [Outer, outer_cut E k d h hD, low_reserve E k d h hD, Low]
  ac_rfl

end Track4.Sp.Search.Othernode
