import Track4.Lib.SparseDispatch
import Track4.Sp.Fn.Calloc
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `init_sg`

`init_sg(gin, &g, hin, &canong, lab, ptn, active, options, &initstatus, m, n)` (nausparse.c,
chunk 49, `0x409420`), with `options->getcanon = 1`:
`SG_ALLOC(*sh, sg->nv, sg->nde); sh->nv = sg->nv; sh->nde = sg->nde; *status = 0;`.
`SG_ALLOC` is three `DYNALLOC1`s (`v`, `d`, `e`); `canong` starts as `SgInitAt` (`SG_INIT`'s
zeros, except `nde` at +0 and `nv`/pad at +16, which `init_sg` writes and never reads), so every
length is 0: `v` and `d` are allocated (`n > 0`), `e` only when `nde > 0`, and no
`free` runs.

Unreached branches, each discharged inside the proof from the precondition:
* `getcanon == 0` (index 6, `jz L4094a9`): `cell 4 popt 1`.
* the three `free`s (indices 55, 18, 32: `test len; jnz`): the lengths are 0 (`SgInitAt`).
* `alloc_error` (indices 62, 25, 39: `test rax; jz L409522`): `nauty_zalloc` returns `p > 0`.
* `dlen ≥ nv` (index 16, `jnc`): `dlen = 0 < n`.

Frame: `push %rbp; push %rbx; sub $8, %rsp` (24 bytes); the `call`s push at `rsp₀ - 32` and
`nauty_zalloc` uses 24 more (`initSgD = 56`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn

open Track4.Sparse

namespace InitSg

theorem sep_ac {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

open Track4.SparseDispatch (SgAt SgLoc SgBounds SgInitAt CanonSgAt CanonRowsI InitArgs HeapS NM
  initSgD baseRows)
open Track4.NautyState (ptr)

/-! ## Memory pieces -/

theorem zeros_add (a b : Nat) (p : BitVec 64) (h : a + b ≤ 2 ^ 64) :
    Track4.Zeros (a + b) p = (Track4.Zeros a p ⋆ Track4.Zeros b (p + BitVec.ofNat 64 a)) := by
  unfold Track4.Zeros
  rw [← List.replicate_append_replicate, Track4.eqAt_append _ _ _ (by simpa using h),
    List.length_replicate]

theorem zeros_cell (k : Nat) (p : BitVec 64) : Track4.Zeros k p = cell k p 0 := by
  unfold Track4.Zeros cell; rw [Track4.toBytes_zero]

/-- `canong`'s initial fields: `nde = a`, field 2 (`nv` and the pad) `= b`, the rest 0. -/
abbrev f0 (a b : Int) : Nat → Int := upd (upd (fun _ => 0) 0 a) 2 b

theorem owned8_cell {a : BitVec 64} {m : Mem 64} (h : Owned 8 a m) : ∃ v, cell 8 a v m := by
  obtain ⟨vs, hv⟩ := CellsAt.of_owned 8 a 1 m (by decide) h
  exact ⟨vs 0, by simpa [CellsAt, cellAddr, emp_sep] using hv⟩

theorem init_cells (c : BitVec 64) (a b : Int) :
    CellsAt 8 c (f0 a b) 10 =
      (cell 8 c a ⋆ (Track4.Zeros 8 (c + 8) ⋆ (cell 8 (c + 16) b ⋆ Track4.Zeros 56 (c + 24)))) := by
  rw [show (10 : Nat) = 3 + 7 from rfl, CellsAt.append,
    CellsAt.congr (n := 7) (vs := fun x => f0 a b (3 + x)) (ws := fun _ => 0)
      (fun i _ => by simp only [f0, upd]; rw [if_neg (by omega), if_neg (by omega)]),
    ← CellsAt.zeros 8 7 _ (by decide), zeros_cell]
  simp only [CellsAt, emp_sep, f0, upd]
  rw [show cellAddr 8 c 0 = c by unfold cellAddr; bv_omega,
    show cellAddr 8 c 1 = c + 8 by unfold cellAddr; bv_omega,
    show cellAddr 8 c 2 = c + 16 by unfold cellAddr; bv_omega,
    show cellAddr 8 c 3 = c + 24 by unfold cellAddr; bv_omega]
  simp only [show (8 * 7 : Nat) = 56 from rfl, if_true, if_false, show (1 : Nat) ≠ 2 by decide,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 2 by decide]
  ac_rfl

/-- `SgInitAt` is `canong`'s ten cells, `nde` and field 2 unknown. -/
theorem init_ex (c : BitVec 64) {X : Mem 64 → Prop} {m : Mem 64} (h : (SgInitAt c ⋆ X) m) :
    ∃ a b : Int, (CellsAt 8 c (f0 a b) 10 ⋆ X) m := by
  obtain ⟨m1, m2, hu, hd, ⟨x1, x2, hu1, hd1, h1, ⟨y1, y2, hu2, hd2, hz, ⟨z1, z2, hu3, hd3, h3, hz2⟩⟩⟩,
    hx⟩ := h
  obtain ⟨a, ha⟩ := owned8_cell h1
  obtain ⟨b, hb⟩ := owned8_cell h3
  refine ⟨a, b, m1, m2, hu, hd, ?_, hx⟩
  rw [init_cells]
  exact ⟨x1, x2, hu1, hd1, ha, ⟨y1, y2, hu2, hd2, hz, ⟨z1, z2, hu3, hd3, hb, hz2⟩⟩⟩

/-- `SgAt`'s memory part. -/
def SgC {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  cell 8 sg (G.neighbors.size : Int) ⋆ cell 8 (sg + 8) (ptr L.v) ⋆ cell 4 (sg + 16) n ⋆
      Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆ cell 8 (sg + 32) (ptr L.e) ⋆
      cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => (g.degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => (g.neighbor j : Int)) G.neighbors.size

theorem sgAt_open {n : Nat} {sg : BitVec 64} {L : SgLoc} {G : Hex.SparseGraph n}
    {X : Mem 64 → Prop} {m : Mem 64} (h : (SgAt sg L G ⋆ X) m) :
    SgBounds sg L n G.neighbors.size ∧ (SgC sg L G ⋆ X) m := by
  obtain ⟨a, b, hu, hd, ⟨hb, ha⟩, hx⟩ := h
  exact ⟨hb, a, b, hu, hd, ha, hx⟩

theorem sgAt_close {n : Nat} {sg : BitVec 64} {L : SgLoc} {G : Hex.SparseGraph n}
    {X : Mem 64 → Prop} {m : Mem 64} (hb : SgBounds sg L n G.neighbors.size)
    (h : (SgC sg L G ⋆ X) m) : (SgAt sg L G ⋆ X) m := by
  obtain ⟨a, b, hu, hd, ha, hx⟩ := h
  exact ⟨a, b, hu, hd, ⟨hb, ha⟩, hx⟩

/-- A saved register's stack cell. -/
abbrev Sv (v : UInt64) (a : BitVec 64) : Mem 64 → Prop := Eq ((Int.toBytes 8 v.toBitVec.toInt).At a)

/-- The frame after the prologue: return address, saved `rbp`, `rbx`, the padding word, the
`call`'s slot, `nauty_zalloc`'s 24 bytes, and `W`. -/
abbrev Fr (t : MachineData) (ra : Int64) (W : Mem 64 → Prop) : Mem 64 → Prop :=
  RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
    (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ W)))))

/-- `r12`–`r15` are unchanged. -/
abbrev Hi (t s : MachineData) : Prop :=
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15

/-- In the body (entry state `t`): `rbp = sg`, `rbx = canong`. -/
structure At (t : MachineData) (ra : Int64) (sg c : BitVec 64) (W : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24
  df : s.df = false
  hi : Hi t s
  mem : s.dmem =⋆ Fr t ra W
  rbp : s.regs.rbp.toBitVec = sg
  rbx : s.regs.rbx.toBitVec = c

/-- At `nauty_zalloc`'s entry, the return address `r` pushed at `rsp₀ - 32`. -/
structure CallSt (t : MachineData) (ra : Int64) (sg c : BitVec 64) (W : Mem 64 → Prop)
    (r : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 32
  df : s.df = false
  hi : Hi t s
  mem : s.dmem =⋆ RetCell r (t.regs.rsp.toBitVec - 32) ⋆
    (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ W)))))
  rbp : s.regs.rbp.toBitVec = sg
  rbx : s.regs.rbx.toBitVec = c

theorem osplit (i j : Nat) (a b : BitVec 64) (hb : a + BitVec.ofNat 64 i = b)
    (h : i + j ≤ 2 ^ 64) : Owned (i + j) a = (Owned i a ⋆ Owned j b) := by
  rw [Owned.split i j a h, hb]

theorem owned56 (r : BitVec 64) :
    Owned 56 (r - 56) = (Owned 24 (r - 56) ⋆ (Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆
      (Owned 8 (r - 16) ⋆ Owned 8 (r - 8))))) := by
  rw [osplit 24 32 (r - 56) (r - 32) (by bv_omega) (by decide),
    osplit 8 24 (r - 32) (r - 24) (by bv_omega) (by decide),
    osplit 8 16 (r - 24) (r - 16) (by bv_omega) (by decide),
    osplit 8 8 (r - 16) (r - 8) (by bv_omega) (by decide)]

theorem entry_split (r : BitVec 64) (ra : Int64) (Q : Mem 64 → Prop) :
    (RetCell ra r ⋆ (Reserve 56 r ⋆ Q)) = (Owned 8 (r - 8) ⋆ (Owned 8 (r - 16) ⋆
      (RetCell ra r ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 32) ⋆ (Owned 24 (r - 56) ⋆ Q)))))) := by
  unfold Reserve
  rw [show r - BitVec.ofNat 64 56 = r - 56 from rfl, owned56]
  ac_rfl

theorem ofInt_ptr (p : BitVec 64) : BitVec.ofInt 64 (ptr p) = p := by
  simp [ptr]

theorem sext32 {j : Nat} (hj : j < 2 ^ 31) :
    (BitVec.ofInt 32 (j : Int)).signExtend 64 = BitVec.ofNat 64 j := by
  rw [BitVec.ofInt_natCast, BitVec.signExtend_eq_setWidth_of_msb_false
    (by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]; omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ja_pos (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 64) :
    (!((BitVec.ofNat 64 n).unsigned != (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat).unsigned - (0#64).unsigned) &&
      !(BitVec.ofNat 64 n == BitVec.zero 64)) = true := by
  have hz : (BitVec.ofNat 64 n == BitVec.zero 64) = false := by
    rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this; simp at this; omega
  rw [hz]
  simp [BitVec.unsigned, Nat.mod_eq_of_lt h]

theorem st_cell {m m' : Mem 64} {a a' : BitVec 64} {k : Nat} {v : Int} {bs : List UInt8}
    {F : Mem 64 → Prop} (hd : Mem.storeInt m a' k v = m') (h : m =⋆ Eq (bs.At a) ⋆ F)
    (hb : bs.length = k) (ha : a' = a) : m' =⋆ Eq ((Int.toBytes k v).At a) ⋆ F := by
  subst ha; rw [← hd]; exact Mem.storeInt_sep _ k bs F m ⟨h, hb⟩ v

theorem toInt_ofNat64 {n : Nat} (h : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]

theorem shl_n (k n : Nat) (h : 2 ^ k * n < 2 ^ 64) :
    (BitVec.ofNat 64 n <<< k).toNat = 2 ^ k * n := by
  have h1 : n ≤ 2 ^ k * n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos k)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mul_comm n, Nat.mod_eq_of_lt h]

theorem ne_zero64 {p : Nat} (h0 : 0 < p) (h : p < 2 ^ 64) :
    (BitVec.ofNat 64 p == BitVec.zero 64) = false := by
  rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this; simp at this; omega

theorem jnc_neg (n : Nat) (h0 : 0 < n) (h : n < 2 ^ 64) :
    (!((0#64 - BitVec.ofNat 64 n).unsigned !=
      (0#64).unsigned - (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat).unsigned)) =
      false := by
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  simp only [Bool.not_eq_false', bne_iff_ne, ne_eq]
  omega

theorem jbe0 (k : Nat) (h : k < 2 ^ 64) :
    ((BitVec.ofNat 64 k).unsigned !=
        (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 k).toNat).toNat).unsigned - (0#64).unsigned ||
      BitVec.ofNat 64 k == BitVec.zero 64) = decide (k = 0) := by
  simp only [BitVec.unsigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  by_cases hk : k = 0
  · subst hk; rfl
  · rw [ne_zero64 (by omega) h]; simp [hk]

theorem val32 {n : Nat} (h : n < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))).toNat).toNat).toInt
      = n := by
  rw [BitVec.ofInt_natCast]
  simp only [BitVec.ofNat_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    if_pos (by omega)]
  omega

theorem pull1 {m : Mem 64} {t : MachineData} {ra : Int64} {A X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra (A ⋆ X)) : m =⋆ A ⋆ Fr t ra X := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem pull2 {m : Mem 64} {t : MachineData} {ra : Int64} {A B X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra (A ⋆ (B ⋆ X))) : m =⋆ B ⋆ Fr t ra (A ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem pull3 {m : Mem 64} {t : MachineData} {ra : Int64} {A B C X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ X)))) : m =⋆ C ⋆ Fr t ra (A ⋆ (B ⋆ X)) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem pull4 {m : Mem 64} {t : MachineData} {ra : Int64} {A B C D X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ (D ⋆ X))))) : m =⋆ D ⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ X))) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem push1 {m : Mem 64} {t : MachineData} {ra : Int64} {A X : Mem 64 → Prop}
    (h : m =⋆ A ⋆ Fr t ra X) : m =⋆ Fr t ra (A ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem push2 {m : Mem 64} {t : MachineData} {ra : Int64} {A B X : Mem 64 → Prop}
    (h : m =⋆ B ⋆ Fr t ra (A ⋆ X)) : m =⋆ Fr t ra (A ⋆ (B ⋆ X)) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem push3 {m : Mem 64} {t : MachineData} {ra : Int64} {A B C X : Mem 64 → Prop}
    (h : m =⋆ C ⋆ Fr t ra (A ⋆ (B ⋆ X))) : m =⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ X))) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem push4 {m : Mem 64} {t : MachineData} {ra : Int64} {A B C D X : Mem 64 → Prop}
    (h : m =⋆ D ⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ X)))) : m =⋆ Fr t ra (A ⋆ (B ⋆ (C ⋆ (D ⋆ X)))) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

/-- `InitArgs` with `options` in front. -/
theorem initArgs_opt (r pact popt pst : BitVec 64) (M n : Nat) (X : Mem 64 → Prop) :
    (InitArgs r pact popt pst M n ⋆ X) = (cell 8 (r + 16) (ptr popt) ⋆
      ((cell 8 (r + 8) (ptr pact) ⋆ cell 8 (r + 24) (ptr pst) ⋆
        StackInt (r + 32) M ⋆ StackInt (r + 40) n) ⋆ X)) := by
  simp only [InitArgs]; ac_rfl

theorem pullF {m : Mem 64} {t : MachineData} {ra : Int64} {C F X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra ((C ⋆ F) ⋆ X)) : m =⋆ C ⋆ Fr t ra (F ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem pushF {m : Mem 64} {t : MachineData} {ra : Int64} {C F X : Mem 64 → Prop}
    (h : m =⋆ C ⋆ Fr t ra (F ⋆ X)) : m =⋆ Fr t ra ((C ⋆ F) ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

/-- Field `i` of `canong` (as ten 8-byte cells `f`): its cell in front, and a store puts it back. -/
theorem fld {m : Mem 64} {t : MachineData} {ra : Int64} {c : BitVec 64} {f : Nat → Int}
    {X : Mem 64 → Prop} (i : Nat) (hi : i < 10) (h : m =⋆ Fr t ra (CellsAt 8 c f 10 ⋆ X)) :
    ∃ F : Mem 64 → Prop, (m =⋆ Eq ((Int.toBytes 8 (f i)).At (cellAddr 8 c i)) ⋆ Fr t ra (F ⋆ X)) ∧
      ∀ (v : Int) (m' : Mem 64), (m' =⋆ Eq ((Int.toBytes 8 v).At (cellAddr 8 c i)) ⋆ Fr t ra (F ⋆ X)) →
        m' =⋆ Fr t ra (CellsAt 8 c (upd f i v) 10 ⋆ X) := by
  obtain ⟨F, hF⟩ := CellsAt.focus 8 c f 10 i hi
  refine ⟨F, ?_, fun v m' h' => ?_⟩
  · have e := hF (f i)
    rw [upd_self] at e
    rw [e] at h
    exact pullF h
  · rw [hF v]; exact pushF h'

/-- The body's frame after the prologue: `canong`'s fields `f`, `sg->nde`, `sg->nv`, the heap. -/
abbrev W1 {n : Nat} (c sg : BitVec 64) (f : Nat → Int) (nde : Nat) (Z : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 c f 10 ⋆ (cell 8 sg (nde : Int) ⋆ (cell 4 (sg + 16) (n : Int) ⋆ (Heap ⋆ Z)))

/-- The push of a `call`'s return address `r` from `At`'s frame. -/
theorem push_mem {t : MachineData} {ra : Int64} {W : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Fr t ra W) (r : Int64) :
    ∃ bs : List UInt8, bs.length = 8 ∧ (m =⋆ Eq (bs.At (t.regs.rsp.toBitVec - 32)) ⋆
      (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
          (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ W)))))) ∧
      (m.storeInt (t.regs.rsp.toBitVec - 32) 8 r.toBitVec.toInt =⋆
        RetCell r (t.regs.rsp.toBitVec - 32) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
            (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ W)))))) := by
  have h' : m =⋆ Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ W))))) :=
    sep_ac (by simp only [Fr]; ac_rfl) h
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim h'
  exact ⟨bs, hbs, hm1, Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ r.toBitVec.toInt⟩

theorem cell8_zero (a : BitVec 64) : cell 8 a 0 = (cell 4 a 0 ⋆ cell 4 (a + 4) 0) := by
  unfold cell
  rw [Track4.toBytes_zero, Track4.toBytes_zero, show List.replicate 8 (0 : UInt8) =
    List.replicate 4 0 ++ List.replicate 4 0 from rfl, Track4.eqAt_append _ _ _ (by simp),
    List.length_replicate]
  rfl

theorem owned8_split (a : BitVec 64) {v : Int} {m : Mem 64} (h : cell 8 a v m) :
    (Owned 4 a ⋆ Owned 4 (a + 4)) m := by
  rw [show (Owned 4 a ⋆ Owned 4 (a + 4)) = Owned (4 + 4) a by
    rw [Owned.split 4 4 a (by decide)]; rfl]
  exact ⟨_, Int.toBytes_length _ _, h⟩

/-- `canong`'s ten cells in `CanonSgAt`'s layout, field 2 (`nv` and the pad) forgotten. -/
theorem fields_own (c : BitVec 64) (f : Nat → Int) (m : Mem 64) (h : CellsAt 8 c f 10 m) :
    (cell 8 c (f 0) ⋆ (cell 8 (c + 8) (f 1) ⋆ (Owned 4 (c + 16) ⋆
      (Owned 4 (c + 20) ⋆ (cell 8 (c + 24) (f 3) ⋆ (cell 8 (c + 32) (f 4) ⋆ (cell 8 (c + 40) (f 5) ⋆
        CellsAt 8 (c + 48) (fun i => f (6 + i)) 4))))))) m := by
  have e : CellsAt 8 c f 10 = (cell 8 (c + 16) (f 2) ⋆ (cell 8 c (f 0) ⋆ (cell 8 (c + 8) (f 1) ⋆
      (cell 8 (c + 24) (f 3) ⋆ (cell 8 (c + 32) (f 4) ⋆ (cell 8 (c + 40) (f 5) ⋆
        CellsAt 8 (c + 48) (fun i => f (6 + i)) 4)))))) := by
    simp only [CellsAt, emp_sep]
    rw [show cellAddr 8 c 2 = c + 16 by unfold cellAddr; bv_omega,
      show cellAddr 8 c 0 = c by unfold cellAddr; bv_omega,
      show cellAddr 8 c 1 = c + 8 by unfold cellAddr; bv_omega,
      show cellAddr 8 c 3 = c + 24 by unfold cellAddr; bv_omega,
      show cellAddr 8 c 4 = c + 32 by unfold cellAddr; bv_omega,
      show cellAddr 8 c 5 = c + 40 by unfold cellAddr; bv_omega,
      show cellAddr 8 (c + 48) 0 = cellAddr 8 c 6 by unfold cellAddr; bv_omega,
      show cellAddr 8 (c + 48) 1 = cellAddr 8 c 7 by unfold cellAddr; bv_omega,
      show cellAddr 8 (c + 48) 2 = cellAddr 8 c 8 by unfold cellAddr; bv_omega,
      show cellAddr 8 (c + 48) 3 = cellAddr 8 c 9 by unfold cellAddr; bv_omega]
    ac_rfl
  rw [e] at h
  have h2 : ((Owned 4 (c + 16) ⋆ Owned 4 (c + 16 + 4)) ⋆ _) m :=
    sep_mono (fun _ h => owned8_split (c + 16) h) (fun _ h => h) h
  rw [show c + 16 + 4 = c + 20 by bv_omega] at h2
  exact sep_ac (by ac_rfl) h2

/-- `fields_own` under the frame. -/
theorem fr_fields {m : Mem 64} {t : MachineData} {ra : Int64} {c : BitVec 64} {f : Nat → Int}
    {X : Mem 64 → Prop} (h : m =⋆ Fr t ra (CellsAt 8 c f 10 ⋆ X)) :
    m =⋆ Fr t ra ((cell 8 c (f 0) ⋆ (cell 8 (c + 8) (f 1) ⋆ (Owned 4 (c + 16) ⋆
      (Owned 4 (c + 20) ⋆ (cell 8 (c + 24) (f 3) ⋆ (cell 8 (c + 32) (f 4) ⋆ (cell 8 (c + 40) (f 5) ⋆
        CellsAt 8 (c + 48) (fun i => f (6 + i)) 4))))))) ⋆ X) := by
  simp only [Fr] at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
        sep_mono (fields_own c f) (fun _ h => h) h) h) h) h) h) h) h

theorem pullS {m : Mem 64} {t : MachineData} {ra : Int64} {A B C D X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra ((A ⋆ (B ⋆ (C ⋆ D))) ⋆ X)) : m =⋆ C ⋆ Fr t ra ((A ⋆ (B ⋆ D)) ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

theorem pushS {m : Mem 64} {t : MachineData} {ra : Int64} {A B C D X : Mem 64 → Prop}
    (h : m =⋆ C ⋆ Fr t ra ((A ⋆ (B ⋆ D)) ⋆ X)) : m =⋆ Fr t ra ((A ⋆ (B ⋆ (C ⋆ D))) ⋆ X) := by
  exact sep_ac (by simp only [Fr]; ac_rfl) h

/-- The final frame's `InitArgs` slot `&initstatus` and the status cell, in front. -/
theorem pullP {m : Mem 64} {t : MachineData} {ra : Int64} {S B C D : Mem 64 → Prop}
    {pact popt pst : BitVec 64} {M n : Nat} {Z : Mem 64 → Prop}
    (h : m =⋆ Fr t ra (S ⋆ (B ⋆ (C ⋆ (D ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (Owned 4 pst ⋆ Z))))))) :
    m =⋆ cell 8 (t.regs.rsp.toBitVec + 24) (ptr pst) ⋆ (Owned 4 pst ⋆
      ((cell 8 (t.regs.rsp.toBitVec + 8) (ptr pact) ⋆ cell 8 (t.regs.rsp.toBitVec + 16) (ptr popt) ⋆
        StackInt (t.regs.rsp.toBitVec + 32) M ⋆ StackInt (t.regs.rsp.toBitVec + 40) n) ⋆
      Fr t ra (S ⋆ (B ⋆ (C ⋆ (D ⋆ Z)))))) := by
  exact sep_ac (by simp only [Fr, InitArgs]; ac_rfl) h

theorem pushP {m : Mem 64} {t : MachineData} {ra : Int64} {S B C D : Mem 64 → Prop}
    {pact popt pst : BitVec 64} {M n : Nat} {Z : Mem 64 → Prop} {v : Int}
    (h : m =⋆ cell 4 pst v ⋆ (cell 8 (t.regs.rsp.toBitVec + 24) (ptr pst) ⋆
      ((cell 8 (t.regs.rsp.toBitVec + 8) (ptr pact) ⋆ cell 8 (t.regs.rsp.toBitVec + 16) (ptr popt) ⋆
        StackInt (t.regs.rsp.toBitVec + 32) M ⋆ StackInt (t.regs.rsp.toBitVec + 40) n) ⋆
      Fr t ra (S ⋆ (B ⋆ (C ⋆ (D ⋆ Z))))))) :
    m =⋆ Fr t ra (S ⋆ (B ⋆ (C ⋆ (D ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (cell 4 pst v ⋆ Z)))))) := by
  exact sep_ac (by simp only [Fr, InitArgs]; ac_rfl) h

set_option maxHeartbeats 4000000 in
/-- The epilogue's view of the frame: the saved registers and the return address in front, and
the frame released. -/
theorem ret_frame {m : Mem 64} {t : MachineData} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ Fr t ra X) :
    (m =⋆ Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆
          (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ X)))))) ∧
    (m =⋆ Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆
          (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ X)))))) ∧
    (m =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆
          (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ X)))))) ∧
    (m =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 56 t.regs.rsp.toBitVec ⋆ X)) := by
  have o : ∀ (v : Int) (a : BitVec 64) (mm : Mem 64), Eq ((Int.toBytes 8 v).At a) mm → Owned 8 a mm :=
    fun v a mm hx => ⟨_, Int.toBytes_length _ _, hx⟩
  have h' : m =⋆ Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 24) ⋆
        (Owned 8 (t.regs.rsp.toBitVec - 32) ⋆ (Owned 24 (t.regs.rsp.toBitVec - 56) ⋆ X))))) :=
    sep_ac (by simp only [Fr]; ac_rfl) h
  refine ⟨sep_ac (by ac_rfl) h', sep_ac (by ac_rfl) h', sep_ac (by ac_rfl) h', ?_⟩
  have h'' := sep_mono (o _ _) (fun _ hy => sep_mono (o _ _) (fun _ hz => hz) hy) h'
  rw [← entry_split] at h''
  exact sep_mono (o _ _) (fun _ hz => hz) h''

section
attribute [local instance] chunk049_layout
set_option maxRecDepth 8192

noncomputable abbrev A (k : Nat) : Int64 := chunk049.toExecutable.addrOf k

set_option maxHeartbeats 4000000 in
/-- The prologue to `L4094c0` (`ja` taken: `vlen = 0 < nv = n`). -/
theorem pro {n : Nat} (t : MachineData) (ra : Int64) (sg c popt pact pst : BitVec 64) (M : Nat)
    (Y : Mem 64 → Prop)
    (hcall : SysV.Call 56 (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (cell 4 (sg + 16) n ⋆ (cell 8 (c + 48) 0 ⋆ (cell 4 popt 1 ⋆ Y)))) ra t)
    (hrdi : t.regs.rdi.toBitVec = sg) (hrdx : t.regs.rdx.toBitVec = c) (hn : 0 < n)
    (hn' : n < 2 ^ 30) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => st.pc = A 53 ∧ At t ra sg c (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (cell 4 (sg + 16) n ⋆ (cell 8 (c + 48) 0 ⋆ (cell 4 popt 1 ⋆ Y)))) st.data ∧
        st.data.regs.rax.toBitVec = 0 ∧ st.data.regs.rdi.toBitVec = BitVec.ofNat 64 n)
      ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hm⟩ := hcall
  rw [entry_split] at hm
  obtain ⟨bs, hbs, hm1⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm1 (by simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = t.regs.rsp.toBitVec - 8 := by
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq] <;> bv_omega
  clear_value a1; subst ha1
  have h1 := Mem.storeInt_sep _ 8 bs _ _ ⟨hm1, hbs⟩ t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at h1 ⊢
  rw [sep_comm_l] at h1
  obtain ⟨bs2, hbs2, hm2⟩ := Owned.elim h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm2 (by simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq] <;> bv_omega)
  case h_len => exact hbs2
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = t.regs.rsp.toBitVec - 16 := by
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_eq] <;> bv_omega
  clear_value a2; subst ha2
  have h2 := Mem.storeInt_sep _ 8 bs2 _ _ ⟨hm2, hbs2⟩ t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at h2 ⊢
  have hA : dm2 =⋆ Fr t ra (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (cell 4 (sg + 16) n ⋆ (cell 8 (c + 48) 0 ⋆ (cell 4 popt 1 ⋆ Y)))) := by
    exact sep_ac (by simp only [Fr, Sv, RetCell]; ac_rfl) h2
  sym =>
  kstep 1
  tactic =>
  rename_i vr _
  have hvr : vr = t.regs.rsp.toBitVec - 24 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> bv_omega
  clear_value vr; subst hvr
  sym =>
  kstep 1
  case h_mem => tactic =>
    have hl := pull1 (by rw [initArgs_opt] at hA; exact hA)
    unfold cell at hl
    refine sep_at_eq hl ?_
    kaddr; rw [show Int64.toInt 40 = 40 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ptr]
  sym =>
  kstep 1
  case h_mem => tactic =>
    have hl := pull4 hA
    unfold cell at hl
    refine sep_at_eq hl ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 1#32 := by
    first
    | (simp (config := { zetaDelta := true }) only [BitVec.and_self]; done)
    | (simp (config := { zetaDelta := true }); done)
    | (simp (config := { zetaDelta := true }) only; decide)
  clear_value vt; subst hvt
  simp only [show ((1#32) == BitVec.zero 32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hl1 := pull2 hA
  unfold cell at hl1
  have hl2 : dm2 =⋆ cell 8 (c + 48) 0 ⋆ _ := pull3 hA
  unfold cell at hl2
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl2 ?_
    kaddr; rw [hrdx, show Int64.toInt 48 = 48 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl1 ?_
    kaddr; rw [hrdi, show Int64.toInt 16 = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, sext32 (by omega)]
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i vv _
  have hvv : vv = BitVec.ofNat 64 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_zero]
  clear_value vv; subst hvv
  rw [ite_eq_left (ja_pos n hn (by omega))]
  exact .done _ ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, sep_ac (by simp only [Fr, Sv, RetCell]) hA,
    hrdi, hrdx⟩, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- `L4094c0` to the first `call nauty_zalloc` (`v`, `8 n` bytes): `vlen = 0`, so no `free`. -/
theorem s53 {n : Nat} (t : MachineData) (ra : Int64) (sg c : BitVec 64) (f : Nat → Int)
    (nde : Nat) (Z : Mem 64 → Prop) (s : MachineData)
    (ha : At t ra sg c (W1 (n := n) c sg f nde Z) s) (hrax : s.regs.rax.toBitVec = 0)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 n) (hn' : n < 2 ^ 30) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => st.pc = A 60 + (-29794 : Int64) ∧
        CallSt t ra sg c (W1 (n := n) c sg (upd f 6 n) nde Z) (A 60) st.data ∧
        st.data.regs.rdi.toNat = 8 * n)
      ⟨s, A 53⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm, hrbp, hrbx⟩ := ha
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
    rfl
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  obtain ⟨F, hl, hput⟩ := fld 6 (by decide) hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    kaddr; rw [hrbx, show Int64.toInt 48 = 48 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hput _ _ (st_cell hd hl (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 48 = 48 by decide]; simp [cellAddr]))
  rw [hrdi, toInt_ofNat64 (by omega)] at hm1
  clear hd hl hput
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((3 : Nat) == 1) = false from rfl, show (3 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  have hm2 := push_mem hm1 (A 60)
  obtain ⟨bs, hbs, hm3, hst⟩ := hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm3 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r'
  have hr' : r' = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega
  clear_value r'; subst hr'
  exact .done _ ⟨rfl, ⟨rfl, hdf, hhi, hst, hrbp, hrbx⟩, by rw [hrdi]; exact shl_n 3 n (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- Back from the `v` allocation to the `d` allocation's `call` (`dlen = 0 < n`, no `free`). -/
theorem s60 {n : Nat} (t : MachineData) (ra : Int64) (sg c : BitVec 64) (f : Nat → Int)
    (nde : Nat) (Z : Mem 64 → Prop) (s : MachineData) (p : Nat)
    (ha : At t ra sg c (W1 (n := n) c sg f nde Z) s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hf7 : f 7 = 0) (hn0 : 0 < n) (hn' : n < 2 ^ 30) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => st.pc = A 23 + (-29683 : Int64) ∧
        CallSt t ra sg c (W1 (n := n) c sg (upd (upd f 1 p) 7 n) nde Z) (A 23) st.data ∧
        st.data.regs.rdi.toNat = 4 * n)
      ⟨s, A 60⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm, hrbp, hrbx⟩ := ha
  obtain ⟨F, hl, hput⟩ := fld 1 (by decide) hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    kaddr; rw [hrbx, show Int64.toInt 8 = 8 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hput _ _ (st_cell hd hl (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 8 = 8 by decide]; simp [cellAddr]))
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  clear hd hl hput
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  rw [show (BitVec.ofNat 64 p == BitVec.zero 64) = false from ne_zero64 hp0 (by omega)]
  sym =>
  kstep 1
  tactic =>
  try simp only [Bool.false_eq_true, ↓reduceIte]
  have hl2 := pull3 hm1
  unfold cell at hl2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl2 ?_
    kaddr; rw [hrbp, show Int64.toInt 16 = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl, sext32 (by omega)]
  obtain ⟨F7, hl7, hput7⟩ := fld 7 (by decide) hm1
  have h7 : upd f 1 (p : Int) 7 = 0 := by simp [upd, hf7]
  rw [h7] at hl7
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq hl7 ?_
    kaddr; rw [hrbx, show Int64.toInt 56 = 56 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  tactic =>
  rename_i vv _
  have hvv : vv = 0#64 - BitVec.ofNat 64 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value vv; subst hvv
  sym =>
  kstep 1
  tactic =>
  rw [jnc_neg n hn0 (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl7 ?_
    kaddr; rw [hrbx, show Int64.toInt 56 = 56 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := hput7 _ _ (st_cell hd hl7 (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 56 = 56 by decide]; simp [cellAddr]))
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm2
  rw [toInt_ofNat64 (by omega)] at hm2
  clear hd hl7 hput7
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((2 : Nat) == 1) = false from rfl, show (2 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  obtain ⟨bs, hbs, hm3, hst⟩ := push_mem hm2 (A 23)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm3 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r'
  have hr' : r' = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega
  clear_value r'; subst hr'
  refine .done _ ⟨rfl, ⟨rfl, hdf, hhi, hst, hrbp, hrbx⟩, ?_⟩
  show (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat <<< 2).toNat = 4 * n
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact shl_n 2 n (by omega)

set_option maxHeartbeats 4000000 in
/-- Back from the `d` allocation: to `L4094a0` when `nde = 0`, else to the `e` allocation's
`call` (`elen = 0 < nde`, no `free`). -/
theorem s23 {n : Nat} (t : MachineData) (ra : Int64) (sg c : BitVec 64) (f : Nat → Int)
    (nde : Nat) (Z : Mem 64 → Prop) (s : MachineData) (p : Nat)
    (ha : At t ra sg c (W1 (n := n) c sg f nde Z) s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p < 2 ^ 47) (hf8 : f 8 = 0) (hnde : 4 * nde ≤ 2 ^ 40) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => (st.pc = A 41 ∧ nde = 0 ∧ At t ra sg c (W1 (n := n) c sg (upd f 3 p) nde Z) st.data ∧
          st.data.regs.rdi.toBitVec = BitVec.ofNat 64 nde) ∨
        (st.pc = A 37 + (-29727 : Int64) ∧
          CallSt t ra sg c (W1 (n := n) c sg (upd (upd f 3 p) 8 nde) nde Z) (A 37) st.data ∧
          st.data.regs.rdi.toNat = 4 * nde))
      ⟨s, A 23⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm, hrbp, hrbx⟩ := ha
  obtain ⟨F, hl, hput⟩ := fld 3 (by decide) hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    kaddr; rw [hrbx, show Int64.toInt 24 = 24 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hput _ _ (st_cell hd hl (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 24 = 24 by decide]; simp [cellAddr]))
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  clear hd hl hput
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  rw [show (BitVec.ofNat 64 p == BitVec.zero 64) = false from ne_zero64 hp0 (by omega)]
  sym =>
  kstep 1
  tactic =>
  try simp only [Bool.false_eq_true, ↓reduceIte]
  have hl2 := pull2 hm1
  unfold cell at hl2
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl2 ?_
    kaddr; rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  obtain ⟨F8, hl8, hput8⟩ := fld 8 (by decide) hm1
  have h8 : upd f 3 (p : Int) 8 = 0 := by simp [upd, hf8]
  rw [h8] at hl8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl8 ?_
    kaddr; rw [hrbx, show Int64.toInt 64 = 64 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  tactic =>
  rename_i vv _
  have hvv : vv = BitVec.ofNat 64 nde := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.sub_zero]
  clear_value vv; subst hvv
  sym =>
  kstep 1
  tactic =>
  rw [jbe0 nde (by omega)]
  by_cases hz : nde = 0
  · subst hz
    simp only [decide_true, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, by trivial, ⟨hrsp, hdf, hhi, hm1, hrbp, hrbx⟩, rfl⟩)
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl8 ?_
    kaddr; rw [hrbx, show Int64.toInt 64 = 64 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := hput8 _ _ (st_cell hd hl8 (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 64 = 64 by decide]; simp [cellAddr]))
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm2
  rw [toInt_ofNat64 (by omega)] at hm2
  clear hd hl8 hput8
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((2 : Nat) == 1) = false from rfl, show (2 : Nat) < 64 from by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  obtain ⟨bs, hbs, hm3, hst⟩ := push_mem hm2 (A 37)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hm3 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r'
  have hr' : r' = t.regs.rsp.toBitVec - 32 := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsp]
    bv_omega
  clear_value r'; subst hr'
  refine .done _ (.inr ⟨rfl, ⟨rfl, hdf, hhi, hst, hrbp, hrbx⟩, ?_⟩)
  show (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 nde).toNat).toNat <<< 2).toNat = 4 * nde
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact shl_n 2 nde (by omega)

set_option maxHeartbeats 4000000 in
/-- Back from the `e` allocation to `L4094a0`. -/
theorem s37 {n : Nat} (t : MachineData) (ra : Int64) (sg c : BitVec 64) (f : Nat → Int)
    (nde : Nat) (Z : Mem 64 → Prop) (s : MachineData) (p : Nat)
    (ha : At t ra sg c (W1 (n := n) c sg f nde Z) s) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p)
    (hp0 : 0 < p) (hp : p ≤ 2 ^ 47) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => st.pc = A 41 ∧ At t ra sg c (W1 (n := n) c sg (upd f 4 p) nde Z) st.data ∧
          st.data.regs.rdi.toBitVec = BitVec.ofNat 64 nde)
      ⟨s, A 37⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm, hrbp, hrbx⟩ := ha
  obtain ⟨F, hl, hput⟩ := fld 4 (by decide) hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    kaddr; rw [hrbx, show Int64.toInt 32 = 32 by decide]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hput _ _ (st_cell hd hl (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx, show Int64.toInt 32 = 32 by decide]; simp [cellAddr]))
  rw [hrax, toInt_ofNat64 (by omega)] at hm1
  clear hd hl hput
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, hrax]
  clear_value vt; subst hvt
  rw [show (BitVec.ofNat 64 p == BitVec.zero 64) = false from ne_zero64 hp0 (by omega)]
  sym =>
  kstep 1
  tactic =>
  try simp only [Bool.false_eq_true, ↓reduceIte]
  have hl2 := pull2 hm1
  unfold cell at hl2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl2 ?_
    kaddr; rw [hrbp]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  exact .done _ ⟨rfl, ⟨hrsp, hdf, hhi, hm1, hrbp, hrbx⟩, rfl⟩

/-- `canong` as `init_sg` leaves it (fields `f`, `nv = n`). -/
abbrev SF (c : BitVec 64) (f : Nat → Int) (n : Nat) : Mem 64 → Prop :=
  cell 8 c (f 0) ⋆ (cell 8 (c + 8) (f 1) ⋆ (cell 4 (c + 16) n ⋆ (Owned 4 (c + 20) ⋆
    (cell 8 (c + 24) (f 3) ⋆ (cell 8 (c + 32) (f 4) ⋆ (cell 8 (c + 40) (f 5) ⋆
      CellsAt 8 (c + 48) (fun i => f (6 + i)) 4))))))

set_option maxHeartbeats 4000000 in
/-- `L4094a0` to the `ret`: `sh->nde = sg->nde; sh->nv = sg->nv; *status = 0;`. -/
theorem fin {n : Nat} (t : MachineData) (ra : Int64) (sg c : BitVec 64) (f : Nat → Int)
    (nde : Nat) (pact popt pst : BitVec 64) (M : Nat) (Z : Mem 64 → Prop) (s : MachineData)
    (ha : At t ra sg c (W1 (n := n) c sg f nde (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (Owned 4 pst ⋆ Z))) s) (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 nde)
    (hn' : n < 2 ^ 30) (hnde : nde < 2 ^ 40) :
    Eventually (step1 chunk049.toExecutable)
      (fun st => st.pc = ra ∧ SysV.Ret 56 (SF c (upd f 0 nde) n ⋆ (cell 8 sg (nde : Int) ⋆
        (cell 4 (sg + 16) (n : Int) ⋆ (Heap ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
          (cell 4 pst 0 ⋆ Z)))))) ra t st.data)
      ⟨s, A 41⟩ := by
  obtain ⟨hrsp, hdf, hhi, hm, hrbp, hrbx⟩ := ha
  have hl := pull3 hm
  unfold cell at hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    kaddr; rw [hrbp, show Int64.toInt 16 = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨F, hl0, hput⟩ := fld 0 (by decide) hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl0 ?_
    kaddr; rw [hrbx]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := hput _ _ (st_cell hd hl0 (Int.toBytes_length _ _)
    (by kaddr; rw [hrbx]; simp [cellAddr]))
  rw [hrdi, toInt_ofNat64 (by omega)] at hm1
  replace hm1 := fr_fields hm1
  clear hd hl0 hput
  have hl2' := pullS hm1
  obtain ⟨bs2, hbs2, hl2⟩ := Owned.elim hl2'
  clear hl2'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl2 ?_
    kaddr; rw [hrbx, show Int64.toInt 16 = 16 by decide]; bv_omega
  case h_len => exact hbs2
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt dm1 _ 4 _ = dm2
  have hm2 := pushS (st_cell hd hl2 hbs2
    (by kaddr; rw [hrbx, show Int64.toInt 16 = 16 by decide]; bv_omega))
  clear hd hl2
  rw [val32 (by omega)] at hm2
  have hl3 := pullP hm2
  unfold cell at hl3
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hl3 ?_
    kaddr; rw [hrsp, show Int64.toInt 48 = 48 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ofInt_ptr]
  have hl4 := hl3
  rw [sep_comm_l] at hl4
  obtain ⟨bs, hbs, hl5⟩ := Owned.elim hl4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl5 ?_
    kaddr
  case h_len => exact hbs
  kstep 0
  tactic =>
  generalize hd : Mem.storeInt dm2 _ 4 _ = dm3
  have hm3 := pushP (v := _) (st_cell hd hl5 hbs (by kaddr))
  clear hd hl5 hl4 hl3
  obtain ⟨hp1, hp2, hp3, hp4⟩ := ret_frame hm3
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hp1 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp2 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hp3 ?_
    kaddr; rw [hrsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  refine .done _ ⟨by simp, ?_, hdf, ⟨?_, ?_, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩, hp4⟩
  · simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrsp]; bv_omega
  · rfl
  · rfl

end

/-! ## Assembly: the zalloc calls, the chain, the contract -/

section spec
attribute [local instance] chunk049_layout
set_option maxRecDepth 8192

theorem heap_eq : Track4.Sp.Heap = HeapS := rfl

theorem zalloc_entry :
    sparseNautyZalloc = (letI := chunk017_layout; chunk017.toExecutable.addrOf 0) := by
  unfold sparseNautyZalloc; rw [chunk017_addrOf' 0 (by decide)]

theorem tgt60 : A 60 + (-29794 : Int64) = sparseNautyZalloc := by rw [zalloc_entry]; decide
theorem tgt23 : A 23 + (-29683 : Int64) = sparseNautyZalloc := by rw [zalloc_entry]; decide
theorem tgt37 : A 37 + (-29727 : Int64) = sparseNautyZalloc := by rw [zalloc_entry]; decide
theorem entry : Int64.ofInt Track4.SparseDispatch.initSgA = A 0 := by decide

/-- A chunk-049 segment, lifted to the process. -/
theorem seg {Q : MachineState → Prop} {P : Proc → Prop} {s : MachineData} {k : Nat} {os : OS}
    (h : Eventually (step1 chunk049.toExecutable) Q ⟨s, A k⟩)
    (hQ : ∀ m', Q m' → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A k⟩, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk049_eventually' h) hQ

theorem at_congr {t : MachineData} {ra : Int64} {sg c : BitVec 64} {W W' : Mem 64 → Prop}
    {s : MachineData} (e : W = W') (h : At t ra sg c W s) : At t ra sg c W' s := e ▸ h

theorem res24 (r : BitVec 64) : Reserve 24 (r - 32) = Owned 24 (r - 56) := by
  unfold Reserve; rw [show r - 32 - BitVec.ofNat 64 24 = r - 56 by bv_omega]

/-- `nauty_zalloc(k * cnt)` from a `call` in the body: back at `ret` in `At`, with `cnt` zero
cells of `k` bytes at `p > 0` inserted into the frame. -/
theorem call_zalloc {n : Nat} {t : MachineData} {ra : Int64} {sg c : BitVec 64} {f : Nat → Int}
    {nde : Nat} {Q O Zr : Mem 64 → Prop} {ret : Int64} {P : Proc → Prop} (os : OS)
    (d : MachineData) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (k cnt : Nat)
    (hc : CallSt t ra sg c (W1 (n := n) c sg f nde (Q ⋆ (O ⋆ Zr))) ret d)
    (hrdi : d.regs.rdi.toNat = k * cnt) (hkc : k * cnt ≤ 2 ^ 40)
    (hk : ∀ s' (p : Nat), At t ra sg c (W1 (n := n) c sg f nde
        (Q ⋆ (O ⋆ (CellsAt k (BitVec.ofNat 64 p) (fun _ => 0) cnt ⋆ Zr)))) s' →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 p → 0 < p → p + k * cnt ≤ 2 ^ 47 →
      Eventually (Proc.step sparseImage) P ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨d, sparseNautyZalloc⟩, os, none⟩ := by
  have hcall : SysV.Call 24 (Heap ⋆ (CellsAt 8 c f 10 ⋆ (cell 8 sg (nde : Int) ⋆
      (cell 4 (sg + 16) (n : Int) ⋆ ((Q ⋆ (O ⋆ Zr)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
        (Sv t.regs.rbp (t.regs.rsp.toBitVec - 8) ⋆ (Sv t.regs.rbx (t.regs.rsp.toBitVec - 16) ⋆
          Owned 8 (t.regs.rsp.toBitVec - 24))))))))) ret d := by
    refine ⟨?_, hc.df, ?_⟩
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hc.rsp]; bv_omega
    · rw [hc.rsp, res24]
      exact sep_ac (by simp only [W1]; ac_rfl) hc.mem
  refine ProcSpec.call (sparse_nauty_zalloc_cells k cnt _ ret) ⟨hcall, hrdi, hkc⟩
    fun os' s' ⟨hos, p, hp, _, hp0, hpk, hret⟩ => ?_
  subst hos
  obtain ⟨hrsp, hdf, hsv, hm⟩ := hret
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsv
  rw [hc.rsp, res24] at hm
  refine hk s' p ⟨?_, hdf, ⟨e3.trans hc.hi.1, e4.trans hc.hi.2.1, e5.trans hc.hi.2.2.1,
    e6.trans hc.hi.2.2.2⟩, sep_ac (by simp only [Fr, W1]; ac_rfl) hm,
    by rw [e2]; exact hc.rbp, by rw [e1]; exact hc.rbx⟩ hp hp0 hpk
  rw [hrsp, hc.rsp]; bv_omega

/-- `SgC` without `nde` and `nv`. -/
def SgR {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  cell 8 (sg + 8) (ptr L.v) ⋆ Owned 4 (sg + 20) ⋆ cell 8 (sg + 24) (ptr L.d) ⋆
      cell 8 (sg + 32) (ptr L.e) ⋆ cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48) ⋆
      CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n ⋆
      CellsAt 4 L.d (fun i => (g.degree i : Int)) n ⋆
      CellsAt 4 L.e (fun j => (g.neighbor j : Int)) G.neighbors.size

theorem sgC_split {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) :
    SgC sg L G = (cell 8 sg (G.neighbors.size : Int) ⋆ (cell 4 (sg + 16) (n : Int) ⋆
      SgR sg L G)) := by
  simp only [SgC, SgR]; ac_rfl

theorem own_of_cell {v : Int} {a : BitVec 64} {m : Mem 64} (h : cell 4 a v m) : Owned 4 a m :=
  ⟨_, Int.toBytes_length _ _, h⟩

theorem own_sep {v : Int} {a : BitVec 64} {B : Mem 64 → Prop} {m : Mem 64}
    (h : (cell 4 a v ⋆ B) m) : (Owned 4 a ⋆ B) m :=
  sep_mono (fun _ h => own_of_cell h) (fun _ h => h) h

theorem ptr_ofNat {p : Nat} (h : p < 2 ^ 64) : ptr (BitVec.ofNat 64 p) = (p : Int) := by
  simp only [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem blank_size {n : Nat} (G : Hex.SparseGraph n) :
    (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)).neighbors.size = G.neighbors.size := by
  simp [Hex.GraphIso.Nauty.Sparse.Graph.blank, Hex.GraphIso.Nauty.Sparse.Graph.ofGraph]

theorem blank_osize {n : Nat} (G : Hex.SparseGraph n) :
    (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)).offsets.size = n + 1 := by
  simp [Hex.GraphIso.Nauty.Sparse.Graph.blank]

/-- The blank store from `init_sg`'s cells. -/
theorem canon_of {n : Nat} (G : Hex.SparseGraph n) (c : BitVec 64) (f : Nat → Int)
    (pv pd pe : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 30) (hnde : 4 * G.neighbors.size ≤ 2 ^ 40)
    (hc : c.toNat + 80 ≤ 2 ^ 47) (hv : pv + 8 * n ≤ 2 ^ 47) (hd : pd + 4 * n ≤ 2 ^ 47)
    (he : pe + 4 * G.neighbors.size ≤ 2 ^ 47)
    (h1 : f 1 = pv) (h3 : f 3 = pd) (h4 : f 4 = pe) (h5 : f 5 = 0) {m : Mem 64}
    (h : (SF c f n ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
        CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) G.neighbors.size))) m) :
    CanonSgAt c ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩
      (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 m := by
  refine ⟨f 0, n, fun i => f (6 + i), fun _ => 0, fun _ => 0, fun _ => 0,
    ⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _),
      fun i h => absurd h (Nat.not_lt_zero _), fun j h => by simp [baseRows] at h,
      by simp [baseRows], fun i h => absurd h (Nat.not_lt_zero _), fun j h => by simp [baseRows] at h⟩,
    blank_osize G, ⟨hn0, hn, by rw [blank_size]; exact hnde, hc, ?_, ?_, ?_⟩, ?_⟩
  · simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hv
  · simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hd
  · simp only [BitVec.toNat_ofNat, blank_size]; rw [Nat.mod_eq_of_lt (by omega)]; exact he
  · rw [blank_size, ptr_ofNat (by omega), ptr_ofNat (by omega), ptr_ofNat (by omega)]
    unfold SF at h
    rw [h1, h3, h4, h5] at h
    have h0 : (Owned 4 (c + 20) ⋆ (cell 8 c (f 0) ⋆ (cell 8 (c + 8) (pv : Int) ⋆
        (cell 4 (c + 16) (n : Int) ⋆ (cell 8 (c + 24) (pd : Int) ⋆ (cell 8 (c + 32) (pe : Int) ⋆
          (cell 8 (c + 40) 0 ⋆ (CellsAt 8 (c + 48) (fun i => f (6 + i)) 4 ⋆
            (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
              (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
                CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) G.neighbors.size)))))))))) m :=
      sep_ac (by ac_rfl) h
    exact sep_ac (by ac_rfl) h0

/-- The end: `fin`'s `SysV.Ret` gives the contract's. -/
theorem finish {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (c pact popt pst : BitVec 64) (M : Nat) (R : Mem 64 → Prop) (ra : Int64) (t s : MachineData)
    (f : Nat → Int) (pv pd pe : Nat) (hb : SgBounds sg L n G.neighbors.size)
    (hc : c.toNat + 80 ≤ 2 ^ 47) (hv : pv + 8 * n ≤ 2 ^ 47) (hd : pd + 4 * n ≤ 2 ^ 47)
    (he : pe + 4 * G.neighbors.size ≤ 2 ^ 47)
    (h1 : f 1 = pv) (h3 : f 3 = pd) (h4 : f 4 = pe) (h5 : f 5 = 0)
    (hret : SysV.Ret 56 (SF c f n ⋆ (cell 8 sg (G.neighbors.size : Int) ⋆
        (cell 4 (sg + 16) (n : Int) ⋆ (Heap ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
          (cell 4 pst 0 ⋆ (CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) G.neighbors.size ⋆
            (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
              (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
                (cell 4 popt 1 ⋆ (SgR sg L G ⋆ R))))))))))) ra t s) :
    ∃ cl : SgLoc,
      SysV.Ret initSgD (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (SgAt sg L G ⋆ (CanonSgAt c cl (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 ⋆
          (cell 4 popt 1 ⋆ (cell 4 pst 0 ⋆ (HeapS ⋆ R)))))) ra t s := by
  refine ⟨⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩, hret.1, hret.2.1,
    hret.2.2.1, ?_⟩
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun m hX => ?_) h) hret.2.2.2
  have hX' : ((SF c f n ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
        CellsAt 4 (BitVec.ofNat 64 pe) (fun _ => 0) G.neighbors.size))) ⋆
      (SgC sg L G ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (cell 4 popt 1 ⋆ (cell 4 pst 0 ⋆ (HeapS ⋆ R)))))) m :=
    sep_ac (by rw [sgC_split, ← heap_eq]; ac_rfl) hX
  have hX'' : (CanonSgAt c ⟨BitVec.ofNat 64 pv, BitVec.ofNat 64 pd, BitVec.ofNat 64 pe⟩
      (Hex.GraphIso.Nauty.Sparse.Graph.blank (.ofGraph G)) 0 ⋆
      (SgAt sg L G ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (cell 4 popt 1 ⋆ (cell 4 pst 0 ⋆ (HeapS ⋆ R)))))) m :=
    sep_mono (fun _ h => canon_of G c f pv pd pe hb.n0 hb.nlt hb.ndeLt hc hv hd he
      h1 h3 h4 h5 h) (fun _ h => sgAt_close hb h) hX'
  exact sep_ac (by ac_rfl) hX''

set_option maxHeartbeats 4000000 in
/-- **`init_sg`** (`0x409420`) meets its dispatch contract `InitSgC`. -/
theorem sparse_init_sg_spec {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (pgo c pco pl pp pact popt pst : BitVec 64) (M : Nat) (R : Mem 64 → Prop) (ra : Int64) :
    Track4.SparseDispatch.InitSgC (Int64.ofInt Track4.SparseDispatch.initSgA) G sg L pgo c pco pl
      pp pact popt pst M R ra := by
  rintro os t ⟨hcall, hrdi, -, hrdx, -, -, -, hc80, hnm⟩
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hn0 := hnm.n0
  have hn30 : n < 2 ^ 30 := hnm.nlt
  have hm1 : t.dmem =⋆ SgAt sg L G ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 56 t.regs.rsp.toBitVec ⋆ (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
        (SgInitAt c ⋆ (cell 4 popt 1 ⋆ (Owned 4 pst ⋆ (HeapS ⋆ R))))))) :=
    sep_ac (by ac_rfl) hm
  obtain ⟨hb, hm2⟩ := sgAt_open hm1
  obtain ⟨a, b, hm3⟩ := init_ex c (sep_ac (by ac_rfl) hm2 : t.dmem =⋆ SgInitAt c ⋆ (SgC sg L G ⋆
    (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 56 t.regs.rsp.toBitVec ⋆
      (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆ (cell 4 popt 1 ⋆ (Owned 4 pst ⋆
        (HeapS ⋆ R))))))))
  obtain ⟨StR, hStR⟩ := CellsAt.extract (k := 8) (a := c) (vs := f0 a b) (n := 10) (i := 6)
    (by decide)
  rw [show cellAddr 8 c 6 = c + 48 by unfold cellAddr; bv_omega,
    show f0 a b 6 = 0 by simp [f0, upd]] at hStR
  have hpre : SysV.Call 56 (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆
      (cell 4 (sg + 16) (n : Int) ⋆ (cell 8 (c + 48) 0 ⋆ (cell 4 popt 1 ⋆
        (StR ⋆ (cell 8 sg (G.neighbors.size : Int) ⋆ (Heap ⋆ (Owned 4 pst ⋆
          (SgR sg L G ⋆ R))))))))) ra t := by
    refine ⟨hal, hdf, ?_⟩
    rw [hStR, sgC_split, ← heap_eq] at hm3
    exact sep_ac (by ac_rfl) hm3
  have hnde := hb.ndeLt
  rw [entry]
  refine seg (pro t ra sg c popt pact pst M _ hpre hrdi hrdx hn0 hn30) ?_
  rintro ⟨s1, pc⟩ ⟨hpc, ha1, hrax1, hrdi1⟩
  simp only at hpc; subst hpc
  have ha1' := at_congr (W' := W1 (n := n) c sg (f0 a b) G.neighbors.size
    (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆ (Owned 4 pst ⋆
      (cell 4 popt 1 ⋆ (SgR sg L G ⋆ R))))) (by simp only [W1]; rw [hStR]; ac_rfl) ha1
  refine seg (s53 t ra sg c _ _ _ s1 ha1' hrax1 hrdi1 hn30) ?_
  rintro ⟨d1, pc⟩ ⟨hpc, hc1, hrdi1⟩
  simp only at hpc; subst hpc
  rw [tgt60]
  refine call_zalloc os d1 hal 8 n hc1 hrdi1 (by omega) fun s2 pv ha2 hrax2 hpv0 hpv => ?_
  refine seg (s60 t ra sg c _ _ _ s2 pv ha2 hrax2 hpv0 (by omega) (by simp [f0, upd]) hn0 hn30) ?_
  rintro ⟨d2, pc⟩ ⟨hpc, hc2, hrdi2⟩
  simp only at hpc; subst hpc
  rw [tgt23]
  refine call_zalloc os d2 hal 4 n hc2 hrdi2 (by omega) fun s3 pd ha3 hrax3 hpd0 hpd => ?_
  refine seg (s23 t ra sg c _ _ _ s3 pd ha3 hrax3 hpd0 (by omega) (by simp [f0, upd]) hnde) ?_
  rintro ⟨s4, pc⟩ (⟨hpc, hz, ha4, hrdi4⟩ | ⟨hpc, hc4, hrdi4⟩) <;> simp only at hpc <;> subst hpc
  · have hE : CellsAt 4 (BitVec.ofNat 64 0) (fun _ => (0 : Int)) G.neighbors.size = emp := by
      rw [hz]; rfl
    have ha4' := at_congr (W' := W1 (n := n) c sg _ G.neighbors.size
      (InitArgs t.regs.rsp.toBitVec pact popt pst M n ⋆ (Owned 4 pst ⋆
        (CellsAt 4 (BitVec.ofNat 64 0) (fun _ => (0 : Int)) G.neighbors.size ⋆
        (CellsAt 4 (BitVec.ofNat 64 pd) (fun _ => 0) n ⋆
          (CellsAt 8 (BitVec.ofNat 64 pv) (fun _ => 0) n ⋆
            (cell 4 popt 1 ⋆ (SgR sg L G ⋆ R)))))))) (by rw [hE, emp_sep]) ha4
    refine seg (fin t ra sg c _ _ pact popt pst M _ s4 ha4' hrdi4 hn30 (by omega))
      fun st ⟨hpc, hret⟩ => .done _ ⟨rfl, hpc, rfl, ?_⟩
    exact finish G sg L c pact popt pst M R ra t st.data _ pv pd 0 hb hc80 hpv hpd (by omega)
      (by simp [f0, upd]) (by simp [f0, upd]) (by simp [f0, upd]) (by simp [f0, upd]) hret
  · rw [tgt37]
    refine call_zalloc os s4 hal 4 _ hc4 hrdi4 (by omega) fun s5 pe ha5 hrax5 hpe0 hpe => ?_
    refine seg (s37 t ra sg c _ _ _ s5 pe ha5 hrax5 hpe0 (by omega)) ?_
    rintro ⟨s6, pc⟩ ⟨hpc, ha6, hrdi6⟩
    simp only at hpc; subst hpc
    refine seg (fin t ra sg c _ _ pact popt pst M _ s6 ha6 hrdi6 hn30 (by omega))
      fun st ⟨hpc, hret⟩ => .done _ ⟨rfl, hpc, rfl, ?_⟩
    exact finish G sg L c pact popt pst M R ra t st.data _ pv pd pe hb hc80 hpv hpd hpe
      (by simp [f0, upd]) (by simp [f0, upd]) (by simp [f0, upd]) (by simp [f0, upd]) hret

end spec

end InitSg

end Track4.Sp.Fn
