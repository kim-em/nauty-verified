import Track4.Fn.Refine.Frame
import Track4.Fn.KStep

/-!
# `refine`'s memory in its body

From `L407df6` (after the three `DYNALLOC1`s) to the epilogue, `refine`'s memory is `Body P V`:

* the parameters `P : RP` (fixed for the run): the entry `rsp` `r`, the return address, the
  argument pointers, the three work arrays' addresses `pW` (`workperm`), `pS` (`workset`),
  `pB` (`bucket`), naugraph.c's statics `nb`, and `Other`, everything else (the heap, the
  caller's frame, the unused tails of the work blocks, abandoned blocks);
* the values `V : BV`: the frame's slots and the contents of every array `refine` writes.

`Body` is the callees' 32 bytes below the frame, the frame, the return address, `*code` (owned,
written only at the end), and `Data P V`, the arrays and the fixed parts, right-nested in a
fixed order. The `*_load` and `*_store` lemmas focus one component in the form `kstep`
consumes.
-/

namespace Track4.Fn.RefineP

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)

/-- The fixed parameters of a `refine` run in its body. -/
structure RP where
  n : Nat
  M : Nat
  level : Nat
  r : BitVec 64
  ra : Int64
  g : BitVec 64
  gw : Nat → BitVec 64
  pl : BitVec 64
  pp : BitVec 64
  pnc : BitVec 64
  pcnt : BitVec 64
  pact : BitVec 64
  pcode : BitVec 64
  pW : BitVec 64
  pS : BitVec 64
  pB : BitVec 64
  nb : NaugraphF → Int
  Other : Mem 64 → Prop

/-- The values `refine` changes: the frame's slots and the arrays. -/
structure BV where
  fr : RF → Int
  lab : Nat → Int
  ptn : Nat → Int
  nc : Int
  cnt : Nat → Int
  aw : Nat → BitVec 64
  ws : Nat → BitVec 64
  wp : Nat → Int
  bk : Nat → Int

/-- The components of the body's memory, in order (indices in the comments). -/
def items (P : RP) (V : BV) : List (Mem 64 → Prop) :=
  [Owned 32 (P.r - 280#64),                     -- 0: the callees' stack
   (frameR P.r).At V.fr,                         -- 1: the frame
   RetCell P.ra P.r,                             -- 2: the return address
   Owned 4 P.pcode,                              -- 3: `*code`
   CellsAt 4 P.pl V.lab P.n,                     -- 4: `lab`
   CellsAt 4 P.pp V.ptn P.n,                     -- 5: `ptn`
   cell 4 P.pnc V.nc,                            -- 6: `*numcells`
   CellsAt 4 P.pcnt V.cnt P.n,                   -- 7: `count`
   CellsAt 8 P.pact (words V.aw) P.M,            -- 8: `active`
   CellsAt 8 P.pS (words V.ws) P.M,              -- 9: `workset`
   CellsAt 4 P.pW V.wp P.n,                      -- 10: `workperm`
   CellsAt 4 P.pB V.bk (P.n + 2),                -- 11: `bucket`
   CellsAt 8 P.g (words P.gw) (P.M * P.n),       -- 12: the graph
   naugraphR.At P.nb,                            -- 13: naugraph.c's statics
   StackArgs P.r P.pact P.pcode P.M P.n,         -- 14: the stack arguments
   P.Other]                                      -- 15: everything else

/-- `refine`'s memory in its body. -/
def Body (P : RP) (V : BV) : Mem 64 → Prop := sepList (items P V)

/-! ## Focusing a component -/

theorem sepList_focus : ∀ (l : List (Mem 64 → Prop)) (i : Nat) (h : i < l.length),
    sepList l = l[i] ⋆ sepList (l.eraseIdx i)
  | [], i, h => absurd h (Nat.not_lt_zero _)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, h => by
    show (p ⋆ sepList l) = l[i]'(by simp at h; omega) ⋆ (p ⋆ sepList (l.eraseIdx i))
    rw [sepList_focus l i (by simpa using h), sep_comm_l]

/-- The rest of the body once component `i` is split out. -/
def rest (P : RP) (V : BV) (i : Nat) : Mem 64 → Prop := sepList ((items P V).eraseIdx i)

theorem body_focus (P : RP) (V : BV) (i : Nat) (h : i < 16) :
    Body P V = (items P V)[i]'(by simp [items]; omega) ⋆ rest P V i :=
  sepList_focus _ i _

/-! The rest of the body does not depend on the component split out. -/

theorem rest_fr (P : RP) (V : BV) (x : RF → Int) : rest P { V with fr := x } 1 = rest P V 1 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_lab (P : RP) (V : BV) (x : Nat → Int) : rest P { V with lab := x } 4 = rest P V 4 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ptn (P : RP) (V : BV) (x : Nat → Int) : rest P { V with ptn := x } 5 = rest P V 5 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_nc (P : RP) (V : BV) (x : Int) : rest P { V with nc := x } 6 = rest P V 6 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_cnt (P : RP) (V : BV) (x : Nat → Int) : rest P { V with cnt := x } 7 = rest P V 7 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_aw (P : RP) (V : BV) (x : Nat → BitVec 64) :
    rest P { V with aw := x } 8 = rest P V 8 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_ws (P : RP) (V : BV) (x : Nat → BitVec 64) :
    rest P { V with ws := x } 9 = rest P V 9 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_wp (P : RP) (V : BV) (x : Nat → Int) : rest P { V with wp := x } 10 = rest P V 10 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
theorem rest_bk (P : RP) (V : BV) (x : Nat → Int) : rest P { V with bk := x } 11 = rest P V 11 := by
  simp only [rest, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

section Focus
variable {P : RP} {V : BV} {m : Mem 64}

theorem body_get (h : m =⋆ Body P V) (i : Nat) (hi : i < 16) :
    m =⋆ (items P V)[i]'(by simp [items]; omega) ⋆ rest P V i := by
  rw [body_focus P V i hi] at h; exact h

/-- Load from an `int` array component. -/
theorem lab_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.lab i)).At (cellAddr 4 P.pl i)) ⋆ F :=
  CellsAt.load (body_get h 4 (by decide)) hi

theorem ptn_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.ptn i)).At (cellAddr 4 P.pp i)) ⋆ F :=
  CellsAt.load (body_get h 5 (by decide)) hi

theorem nc_load (h : m =⋆ Body P V) :
    m =⋆ Eq ((Int.toBytes 4 V.nc).At P.pnc) ⋆ rest P V 6 :=
  body_get h 6 (by decide)

theorem cnt_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.cnt i)).At (cellAddr 4 P.pcnt i)) ⋆ F :=
  CellsAt.load (body_get h 7 (by decide)) hi

theorem aw_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words V.aw i)).At (cellAddr 8 P.pact i)) ⋆ F :=
  CellsAt.load (body_get h 8 (by decide)) hi

theorem ws_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words V.ws i)).At (cellAddr 8 P.pS i)) ⋆ F :=
  CellsAt.load (body_get h 9 (by decide)) hi

theorem wp_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.wp i)).At (cellAddr 4 P.pW i)) ⋆ F :=
  CellsAt.load (body_get h 10 (by decide)) hi

theorem bk_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (V.bk i)).At (cellAddr 4 P.pB i)) ⋆ F :=
  CellsAt.load (body_get h 11 (by decide)) hi

theorem g_load (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M * P.n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words P.gw i)).At (cellAddr 8 P.g i)) ⋆ F :=
  CellsAt.load (body_get h 12 (by decide)) hi

theorem nb_load (h : m =⋆ Body P V) (f : NaugraphF) :
    ∃ F, m =⋆ Eq ((Int.toBytes (naugraphR.width f) (P.nb f)).At (naugraphR.addr f)) ⋆ F :=
  ⟨_, naugraphR.load (body_get h 13 (by decide)) f⟩

theorem fr_load (h : m =⋆ Body P V) (f : RF) :
    ∃ F, m =⋆ Eq ((Int.toBytes f.width (V.fr f)).At (P.r - 248#64 + BitVec.ofNat 64 f.off)) ⋆ F :=
  ⟨_, (frameR P.r).load (body_get h 1 (by decide)) f⟩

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

theorem cnt_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pcnt i) 4 v =⋆ Body P { V with cnt := upd V.cnt i v } := by
  rw [body_focus _ _ 7 (by decide), rest_cnt]; exact CellsAt.store (body_get h 7 (by decide)) hi v

theorem aw_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pact i) 8 x.toInt =⋆
      Body P { V with aw := fun w => if w = i then x else V.aw w } := by
  rw [body_focus _ _ 8 (by decide), rest_aw]
  have := CellsAt.store (body_get h 8 (by decide)) hi x.toInt
  rw [upd_words] at this; exact this

theorem ws_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.M) (x : BitVec 64) :
    m.storeInt (cellAddr 8 P.pS i) 8 x.toInt =⋆
      Body P { V with ws := fun w => if w = i then x else V.ws w } := by
  rw [body_focus _ _ 9 (by decide), rest_ws]
  have := CellsAt.store (body_get h 9 (by decide)) hi x.toInt
  rw [upd_words] at this; exact this

theorem wp_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n) (v : Int) :
    m.storeInt (cellAddr 4 P.pW i) 4 v =⋆ Body P { V with wp := upd V.wp i v } := by
  rw [body_focus _ _ 10 (by decide), rest_wp]; exact CellsAt.store (body_get h 10 (by decide)) hi v

theorem bk_store (h : m =⋆ Body P V) {i : Nat} (hi : i < P.n + 2) (v : Int) :
    m.storeInt (cellAddr 4 P.pB i) 4 v =⋆ Body P { V with bk := upd V.bk i v } := by
  rw [body_focus _ _ 11 (by decide), rest_bk]; exact CellsAt.store (body_get h 11 (by decide)) hi v

theorem fr_store (h : m =⋆ Body P V) (f : RF) (v : Int) :
    m.storeInt (P.r - 248#64 + BitVec.ofNat 64 f.off) f.width v =⋆
      Body P { V with fr := setF V.fr f v } := by
  rw [body_focus _ _ 1 (by decide), rest_fr]; exact (frameR P.r).store (body_get h 1 (by decide)) f v

end Focus

end Track4.Fn.RefineP
