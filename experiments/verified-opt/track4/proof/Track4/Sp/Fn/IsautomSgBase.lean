import Track4.Lib.SparseDispatch
import Track4.Fn.KStep
import Track4.Sp.Lib.IO
import HexGraphIso.Nauty.Sparse.Autom
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# `isautom_sg`: the frame, the memory and the model facts

`isautom_sg(g, perm, digraph = 0, m, n)` (nausparse.c, chunk 53 of the sparse ELF, `0x409a80`).
gcc keeps the mark stamp `vmark1_val` in `%dx` for the whole loop and writes it back only on exit
(and only once a row was marked, flag `%sil`). Its frame: six pushes and `sub $0x48`, i.e. 15
eight-byte cells from `r - 120` (`r` the entry `rsp`): cell 1 (`0x8(%rsp)`) and 2 (`0x10(%rsp)`)
spill the `vmark1_sz`/`2 * vmark1_sz` or `d`/`e`, cells 3..7 the registers around `memset`, cells
9..14 the saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`. Below: the callee's return-address
cell at `r - 128` and `nauty_zalloc`'s 24 bytes.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch

/-! ## The frame -/

/-- The 15 frame cells below the entry `rsp` `r`, the return address, the rest `X`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 120) vs 15 ⋆ (RetCell ra r ⋆ X)

/-- The body's memory: the callee's 24 bytes, its return-address cell, the frame. -/
def BodyMem (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ Fr r vs ra X)

/-- At a call: the return address `x` in the callee's cell. -/
def CallMem (r : BitVec 64) (x : Int64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 24 (r - 152) ⋆ (RetCell x (r - 128) ⋆ Fr r vs ra X)

theorem reserve152 (r : BitVec 64) :
    Reserve 152 r = Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ Owned 120 (r - 120)) := by
  rw [Reserve, show (152 : Nat) = 24 + (8 + 120) from rfl, Owned.split 24 _ _ (by omega),
    Owned.split 8 _ _ (by omega),
    show r - BitVec.ofNat 64 (24 + (8 + 120)) = r - 152 from rfl,
    show r - 152 + 24#64 = r - 128 by bv_omega, show r - 128 + 8#64 = r - 120 by bv_omega]

/-- The caller's view at the entry, as the body's memory with unknown frame contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 152 r ⋆ X)) : ∃ vs, m =⋆ BodyMem r vs ra X := by
  rw [reserve152] at h
  have e : (RetCell ra r ⋆ ((Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ Owned 120 (r - 120))) ⋆
      X)) = (Owned 120 (r - 120) ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆
      (RetCell ra r ⋆ X)))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 120) 15 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : BodyMem r vs ra X = (CellsAt 8 (r - 120) vs 15 ⋆ (Owned 24 (r - 152) ⋆
      (Owned 8 (r - 128) ⋆ (RetCell ra r ⋆ X)))) := by unfold BodyMem Fr; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- Back to the caller's view. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ Owned 8 r ⋆ (Reserve 152 r ⋆ X) := by
  rw [reserve152]
  unfold BodyMem Fr at h
  have h' : m =⋆ Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ (Owned 120 (r - 120) ⋆
      (Owned 8 r ⋆ X))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 15 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h
  have e : (Owned 8 r ⋆ ((Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ Owned 120 (r - 120))) ⋆ X)) =
      (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ (Owned 120 (r - 120) ⋆ (Owned 8 r ⋆ X)))) := by
    ac_rfl
  rw [e]; exact h'

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem sep_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

theorem storeInt_congr {m : Mem 64} {a a' : BitVec 64} (k : Nat) (v : Int) (h : a = a') :
    m.storeInt a k v = m.storeInt a' k v := h ▸ rfl

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 120) i)) ⋆ F := by
  unfold BodyMem Fr at h
  have h' : m =⋆ CellsAt 8 (r - 120) vs 15 ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆
      (RetCell ra r ⋆ X))) := by ecancel
  exact CellsAt.load h' hi

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 120) i) (v : Int) :
    m.storeInt a 8 v =⋆ BodyMem r (upd vs i v) ra X := by
  subst ha
  unfold BodyMem Fr at h ⊢
  have h' : m =⋆ CellsAt 8 (r - 120) vs 15 ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆
      (RetCell ra r ⋆ X))) := by ecancel
  exact sep_conv (by ac_rfl) (CellsAt.store h' hi v)

/-- The return address above the frame. -/
theorem ret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : ∃ F, m =⋆ RetCell ra r ⋆ F :=
  ⟨_, by unfold BodyMem Fr at h; ecancel⟩

/-- The callee's return-address cell. -/
theorem cret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ Owned 8 (r - 128) ⋆ (Owned 24 (r - 152) ⋆ Fr r vs ra X) := by
  unfold BodyMem at h; rw [sep_comm_l] at h; exact h

/-- Something in the rest. -/
theorem rest_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q)) :
    m =⋆ P ⋆ (Owned 24 (r - 152) ⋆ (Owned 8 (r - 128) ⋆ (CellsAt 8 (r - 120) vs 15 ⋆
      (RetCell ra r ⋆ Q)))) := by
  unfold BodyMem Fr at h; exact sep_conv (by ac_rfl) h

theorem rest_store {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P P' Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q))
    (hs : ∀ G, (m =⋆ P ⋆ G) → m' =⋆ P' ⋆ G) : m' =⋆ BodyMem r vs ra (P' ⋆ Q) := by
  unfold BodyMem Fr
  exact sep_conv (by ac_rfl) (hs _ (rest_load h))

/-- The call's push of the return address `x` into the callee's cell. -/
theorem call_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) (x : Int64) :
    m.storeInt (r - 128) 8 x.toBitVec.toInt =⋆ CallMem r x vs ra X := by
  obtain ⟨bs, hbs, hm⟩ := Owned.elim (cret_load h)
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨hm, hbs⟩ x.toBitVec.toInt
  unfold CallMem; rw [sep_comm_l]; exact hs

/-- Back from a call: the callee's cell is owned again. -/
theorem callmem_body {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {ra : Int64}
    {X : Mem 64 → Prop} (h : m =⋆ CallMem r x vs ra X) : m =⋆ BodyMem r vs ra X := by
  unfold CallMem at h; unfold BodyMem
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩)
    (fun _ h => h) h) h

/-! ## The memory -/

/-- The struct cells of `SgAt`. -/
def SgS {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  cell 8 sg (G.neighbors.size : Int) ⋆ (cell 8 (sg + 8) (ptr L.v) ⋆ (cell 4 (sg + 16) n ⋆
    (Owned 4 (sg + 20) ⋆ (cell 8 (sg + 24) (ptr L.d) ⋆ (cell 8 (sg + 32) (ptr L.e) ⋆
    (cell 8 (sg + 40) 0 ⋆ Owned 32 (sg + 48)))))))

/-- `v`, `d`, `e`. -/
abbrev VC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 8 L.v (fun i => (G.offsets[i]! : Int)) n
abbrev DC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 4 L.d (fun i => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)) n
abbrev EC {n : Nat} (L : SgLoc) (G : Hex.SparseGraph n) : Mem 64 → Prop :=
  CellsAt 4 L.e (fun j => ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int))
    G.neighbors.size

/-- `SgAt` is its bounds and its cells. -/
theorem sgAt_eq {n : Nat} (sg : BitVec 64) (L : SgLoc) (G : Hex.SparseGraph n) (m : Mem 64) :
    SgAt sg L G m ↔ SgBounds sg L n G.neighbors.size ∧ (SgS sg L G ⋆ (VC L G ⋆ (DC L G ⋆ EC L G))) m := by
  unfold SgAt
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, sep_conv (by simp only [SgS, VC, DC, EC]; ac_rfl) h2⟩

/-- The other statics of nausparse.c. -/
def Oth (b : NausparseF → Int) : Mem 64 → Prop :=
  MarksAt vmark2ValA (b .vmark2Sz) (b .vmark2) ⋆ (DynBlock 4 (b .work1Sz) (b .work1) ⋆
    (DynBlock 4 (b .work2Sz) (b .work2) ⋆ (HitsAt (b .work3Sz) (b .work3) ⋆
    DynBlock16 4 (b .work4Sz) (b .work4))))

/-- The rest of the body's memory: the graph's arrays, `perm`, the marks `MK`, the stamp `ST`,
nausparse.c's statics `b`, the graph's struct, and `Z`. -/
def IsoX {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (pp : BitVec 64)
    (perm : Array Nat) (b : NausparseF → Int) (MK ST Z : Mem 64 → Prop) : Mem 64 → Prop :=
  VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ (MK ⋆ (ST ⋆
    (nausparseR.At b ⋆ (SgS sg L G ⋆ Z)))))))

section Loads
variable {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {pp : BitVec 64} {perm : Array Nat}
  {b : NausparseF → Int} {MK ST Z : Mem 64 → Prop}

theorem body_pick {X Y : Mem 64 → Prop} (A : Mem 64 → Prop) (h : m =⋆ BodyMem r vs ra X) (e : X = A ⋆ Y) :
    ∃ F, m =⋆ A ⋆ F := ⟨_, rest_load (e ▸ h)⟩

theorem v_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.offsets[i]! : Int)).At (cellAddr 8 L.v i)) ⋆ F := by
  unfold IsoX at h
  have h1 := rest_load h
  have := CellsAt.load h1 hi
  exact this

theorem d_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)).At
      (cellAddr 4 L.d i)) ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ (DC L G) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem e_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) {j : Nat}
    (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)).At
      (cellAddr 4 L.e j)) ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ (EC L G) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hj
  exact this

theorem p_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt perm i)).At (cellAddr 4 pp i)) ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ (CellsAt 4 pp (arrInt perm) n) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem mk_pick (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) : ∃ F, m =⋆ MK ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ MK _] at h
  exact ⟨_, rest_load h⟩

theorem st_pick (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) : ∃ F, m =⋆ ST ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ ST _] at h
  exact ⟨_, rest_load h⟩

theorem ns_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) (f : NausparseF) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (b f)).At (nausparseR.addr f)) ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ (nausparseR.At b) _] at h
  have hF := rest_load h
  exact ⟨_, nausparseR.load hF f⟩

theorem sg_pick (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) :
    ∃ F, m =⋆ SgS sg L G ⋆ F := by
  unfold IsoX at h; simp only [sep_comm_l _ (SgS sg L G) _] at h
  exact ⟨_, rest_load h⟩

/-- The struct's `v`, `d`, `e` fields. -/
theorem sgv_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.v)).At (sg + 8)) ⋆ F := by
  unfold IsoX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 8) (ptr L.v)) _] at h
  exact ⟨_, rest_load h⟩

theorem sgd_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.d)).At (sg + 24)) ⋆ F := by
  unfold IsoX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 24) (ptr L.d)) _] at h
  exact ⟨_, rest_load h⟩

theorem sge_load (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.e)).At (sg + 32)) ⋆ F := by
  unfold IsoX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 32) (ptr L.e)) _] at h
  exact ⟨_, rest_load h⟩

/-- A store into the marks or the stamp. -/
theorem mkst_store {m' : Mem 64} {MK' ST' : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z))
    (hs : ∀ F, (m =⋆ (MK ⋆ ST) ⋆ F) → m' =⋆ (MK' ⋆ ST') ⋆ F) :
    m' =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK' ST' Z) := by
  have e : ∀ MK ST, IsoX G sg L pp perm b MK ST Z = (MK ⋆ ST) ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ (nausparseR.At b ⋆ (SgS sg L G ⋆ Z)))))) := by
    intro MK ST; unfold IsoX; ac_rfl
  rw [e] at h ⊢
  exact rest_store h hs

/-- A store into the stamp cell. -/
theorem st_store {a : BitVec 64} {v : Int} (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK (cell 2 a v) Z))
    (w : Int) : m.storeInt a 2 w =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK (cell 2 a w) Z) := by
  refine mkst_store h fun F hF => ?_
  have h1 : m =⋆ cell 2 a v ⋆ (MK ⋆ F) := sep_conv (by ac_rfl) hF
  have h2 := Mem.storeInt_sep _ 2 _ _ m ⟨h1, Int.toBytes_length _ _⟩ w
  exact sep_conv (by unfold cell; ac_rfl) h2

/-- A store into a mark. -/
theorem mk_store {p : BitVec 64} {mk : Nat → Int} {cap i : Nat}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p mk cap) ST Z)) (hi : i < cap)
    (w : Int) : m.storeInt (cellAddr 2 p i) 2 w =⋆
      BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p (upd mk i w) cap) ST Z) := by
  refine mkst_store h fun F hF => ?_
  have h1 : m =⋆ CellsAt 2 p mk cap ⋆ (ST ⋆ F) := sep_conv (by ac_rfl) hF
  exact sep_conv (by ac_rfl) (CellsAt.store h1 hi w)

/-- A mark. -/
theorem mk_load {p : BitVec 64} {mk : Nat → Int} {cap i : Nat}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b (CellsAt 2 p mk cap) ST Z)) (hi : i < cap) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (mk i)).At (cellAddr 2 p i)) ⋆ F := by
  obtain ⟨F, hF⟩ := mk_pick h
  have := CellsAt.load hF hi
  exact this

/-- The stamp. -/
theorem st_load {a : BitVec 64} {v : Int}
    (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK (cell 2 a v) Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 v).At a) ⋆ F := st_pick h

/-- A store into nausparse.c's statics. -/
theorem ns_store (h : m =⋆ BodyMem r vs ra (IsoX G sg L pp perm b MK ST Z)) (f : NausparseF)
    (v : Int) :
    m.storeInt (nausparseR.addr f) 8 v =⋆ BodyMem r vs ra (IsoX G sg L pp perm (setF b f v) MK ST Z) := by
  have e : ∀ b, IsoX G sg L pp perm b MK ST Z = nausparseR.At b ⋆ (VC L G ⋆ (DC L G ⋆ (EC L G ⋆
      (CellsAt 4 pp (arrInt perm) n ⋆ (MK ⋆ (ST ⋆ (SgS sg L G ⋆ Z))))))) := by
    intro b; unfold IsoX; ac_rfl
  rw [e] at h ⊢
  exact rest_store h fun _ hg => by have := nausparseR.store hg f v; exact this

end Loads

end Track4.Sp.Fn.IsautomSg
