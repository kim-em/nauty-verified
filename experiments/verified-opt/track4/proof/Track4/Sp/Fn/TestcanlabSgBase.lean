import Track4.Sp.Fn.UpdatecanSg

/-!
# `testcanlab_sg`: the frame and the memory

`testcanlab_sg(g, canong, lab, &samerows, m, n)` (nausparse.c, chunk 54 of the sparse ELF,
`0x409ca0`). Six pushes and `sub $0x68`: 19 eight-byte cells from `r - 152` (`r` the entry
`rsp`). Slots (`k` = cell `k` = `8k(%rsp)`): 0 `g->v`, 1 `g->d`, 2 `canong->v`, 3 `canong->d`,
4 (high half) the row `i`, 5 `n`, 6 `vmark1_sz`, 7/8 `r10`/`r9` around `memset`, 9 (low half)
`r8d` around `memset`, (high half) `n`, 10 `2 * vmark1_sz`, 11 `samerows`' address, 13..18 the
saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`. Below: the callee's return-address cell at
`r - 160` and `nauty_zalloc`'s 24 bytes.

`TX` is the rest of the body's memory: the graph, the store's struct and arrays, `lab`, `work1`
(`W`), the marks `MK`, the stamp `ST`, `*samerows` (`PS`), nausparse.c's statics `b`, and `Z`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch
open Track4.Sp.Fn.IsautomSg (SgS VC DC EC sep_conv sep_at_eq)
open Track4.Sp.Fn.UpdatecanSg (CS W4 toBytes8_split toBytes8_W4)

/-! ## The frame -/

/-- The 19 frame cells below the entry `rsp` `r`, the return address, the rest `X`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 152) vs 19 ⋆ (RetCell ra r ⋆ X)

/-- The body's memory: the callee's 24 bytes, its return-address cell, the frame. -/
def BodyMem (r : BitVec 64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ Fr r vs ra X)

/-- At a call: the return address `x` in the callee's cell. -/
def CallMem (r : BitVec 64) (x : Int64) (vs : Nat → Int) (ra : Int64) (X : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 24 (r - 184) ⋆ (RetCell x (r - 160) ⋆ Fr r vs ra X)

theorem reserve184 (r : BitVec 64) :
    Reserve 184 r = Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ Owned 152 (r - 152)) := by
  rw [Reserve, show (184 : Nat) = 24 + (8 + 152) from rfl, Owned.split 24 _ _ (by omega),
    Owned.split 8 _ _ (by omega),
    show r - BitVec.ofNat 64 (24 + (8 + 152)) = r - 184 from rfl,
    show r - 184 + 24#64 = r - 160 by bv_omega, show r - 160 + 8#64 = r - 152 by bv_omega]

/-- The caller's view at the entry, as the body's memory with unknown frame contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 184 r ⋆ X)) : ∃ vs, m =⋆ BodyMem r vs ra X := by
  rw [reserve184] at h
  have e : (RetCell ra r ⋆ ((Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ Owned 152 (r - 152))) ⋆
      X)) = (Owned 152 (r - 152) ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆
      (RetCell ra r ⋆ X)))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 152) 19 m1 (by omega) h1
  refine ⟨vs, ?_⟩
  have e' : BodyMem r vs ra X = (CellsAt 8 (r - 152) vs 19 ⋆ (Owned 24 (r - 184) ⋆
      (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) := by unfold BodyMem Fr; ac_rfl
  rw [e']
  exact ⟨m1, m2, hu, hd, hvs, h2⟩

/-- Back to the caller's view. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ Owned 8 r ⋆ (Reserve 184 r ⋆ X) := by
  rw [reserve184]
  unfold BodyMem Fr at h
  have h' : m =⋆ Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (Owned 152 (r - 152) ⋆
      (Owned 8 r ⋆ X))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
      (fun m' h => CellsAt.owned 8 _ vs 19 m' (by omega) h)
      (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h
  have e : (Owned 8 r ⋆ ((Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ Owned 152 (r - 152))) ⋆ X)) =
      (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (Owned 152 (r - 152) ⋆ (Owned 8 r ⋆ X)))) := by
    ac_rfl
  rw [e]; exact h'

theorem body_frame {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ CellsAt 8 (r - 152) vs 19 ⋆ (Owned 24 (r - 184) ⋆
      (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X))) := by
  unfold BodyMem Fr at h; exact sep_conv (by ac_rfl) h

theorem frame_body {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ CellsAt 8 (r - 152) vs 19 ⋆ (Owned 24 (r - 184) ⋆
      (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) : m =⋆ BodyMem r vs ra X := by
  unfold BodyMem Fr; exact sep_conv (by ac_rfl) h

/-- Slot `i` of the frame. -/
theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 152) i)) ⋆ F :=
  CellsAt.load (body_frame h) hi

/-- A store into slot `i`. -/
theorem slot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 152) i) (v : Int) :
    m.storeInt a 8 v =⋆ BodyMem r (upd vs i v) ra X := by
  subst ha
  exact frame_body (CellsAt.store (body_frame h) hi v)

/-! ### 32-bit halves of a slot -/

/-- The high four bytes of an eight-byte value. -/
abbrev hi4 (u : Int) : List UInt8 := Int.toBytes 4 (u / 256 / 256 / 256 / 256)

/-- An 8-byte slot whose high half was overwritten with `v`. -/
def W4H (v u : Int) : Int := Int.ofBytes (Int.toBytes 4 u ++ Int.toBytes 4 v)

theorem toBytes8_W4H (v u : Int) :
    Int.toBytes 8 (W4H v u) = Int.toBytes 4 u ++ Int.toBytes 4 v := by
  unfold W4H
  rw [Int.toBytes_ofBytes 8 _ (by simp [Int.toBytes_length])]
  exact List.take_of_length_le (by simp [Int.toBytes_length])

theorem halves {x : Int} {A B : List UInt8} (h : Int.toBytes 8 x = A ++ B) (hA : A.length = 4) :
    Int.toBytes 4 x = A ∧ hi4 x = B := by
  rw [toBytes8_split] at h
  exact List.append_inj h (by rw [Int.toBytes_length, hA])

theorem lo_W4H (v u : Int) : Int.toBytes 4 (W4H v u) = Int.toBytes 4 u :=
  (halves (toBytes8_W4H v u) (Int.toBytes_length _ _)).1
theorem hi_W4H (v u : Int) : hi4 (W4H v u) = Int.toBytes 4 v :=
  (halves (toBytes8_W4H v u) (Int.toBytes_length _ _)).2
theorem lo_W4 (v u : Int) : Int.toBytes 4 (W4 v u) = Int.toBytes 4 v :=
  (halves (toBytes8_W4 v u) (Int.toBytes_length _ _)).1
theorem hi_W4 (v u : Int) : hi4 (W4 v u) = hi4 u :=
  (halves (toBytes8_W4 v u) (Int.toBytes_length _ _)).2

theorem slot_split {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (vs i)).At (cellAddr 8 (r - 152) i)) ⋆
      (Eq ((hi4 (vs i)).At (cellAddr 8 (r - 152) i + 4)) ⋆ F) := by
  obtain ⟨F, hF⟩ := slot_load h hi
  rw [toBytes8_split, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
    Int.toBytes_length, sep_assoc] at hF
  exact ⟨_, hF⟩

/-- The low half of slot `i`. -/
theorem slot_lo4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {v : Int}
    (hv : Int.toBytes 4 (vs i) = Int.toBytes 4 v) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 v).At (cellAddr 8 (r - 152) i)) ⋆ F := by
  obtain ⟨F, hF⟩ := slot_split h hi
  rw [hv] at hF
  exact ⟨_, hF⟩

/-- The high half of slot `i`. -/
theorem slot_hi4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {v : Int} (hv : hi4 (vs i) = Int.toBytes 4 v) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 v).At (cellAddr 8 (r - 152) i + 4)) ⋆ F := by
  obtain ⟨F, hF⟩ := slot_split h hi
  rw [hv, sep_comm_l] at hF
  exact ⟨_, hF⟩

/-- A 4-byte store into the low half of slot `i`. -/
theorem slot_store4 {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 152) i) (v : Int) :
    m.storeInt a 4 v =⋆ BodyMem r (upd vs i (W4 v (vs i))) ra X := by
  subst ha
  obtain ⟨F, hF⟩ := CellsAt.focus 8 (r - 152) vs 19 i hi
  have hb := body_frame h
  have e1 := hF (vs i); rw [upd_self] at e1
  rw [e1] at hb
  have h1 : m =⋆ Eq ((Int.toBytes 4 (vs i)).At (cellAddr 8 (r - 152) i)) ⋆
      (Eq ((hi4 (vs i)).At (cellAddr 8 (r - 152) i + 4)) ⋆
      (F ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X))))) := by
    have h' : m =⋆ cell 8 (cellAddr 8 (r - 152) i) (vs i) ⋆ (F ⋆ (Owned 24 (r - 184) ⋆
        (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) := sep_conv (by ac_rfl) hb
    unfold cell at h'
    rw [toBytes8_split, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
      Int.toBytes_length] at h'
    exact sep_conv (by rw [sep_assoc]; rfl) h'
  have h2 := Mem.storeInt_sep _ 4 _ _ m ⟨h1, Int.toBytes_length _ _⟩ v
  have h3 : m.storeInt (cellAddr 8 (r - 152) i) 4 v =⋆ cell 8 (cellAddr 8 (r - 152) i)
      (W4 v (vs i)) ⋆ (F ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) := by
    unfold cell
    rw [toBytes8_W4, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length,
      sep_assoc]
    exact h2
  apply frame_body
  rw [hF]
  exact sep_conv (by ac_rfl) h3

/-- A 4-byte store into the high half of slot `i`. -/
theorem slot_store4h {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 19) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 152) i + 4) (v : Int) :
    m.storeInt a 4 v =⋆ BodyMem r (upd vs i (W4H v (vs i))) ra X := by
  subst ha
  obtain ⟨F, hF⟩ := CellsAt.focus 8 (r - 152) vs 19 i hi
  have hb := body_frame h
  have e1 := hF (vs i); rw [upd_self] at e1
  rw [e1] at hb
  have h1 : m =⋆ Eq ((hi4 (vs i)).At (cellAddr 8 (r - 152) i + 4)) ⋆
      (Eq ((Int.toBytes 4 (vs i)).At (cellAddr 8 (r - 152) i)) ⋆
      (F ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X))))) := by
    have h' : m =⋆ cell 8 (cellAddr 8 (r - 152) i) (vs i) ⋆ (F ⋆ (Owned 24 (r - 184) ⋆
        (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) := sep_conv (by ac_rfl) hb
    unfold cell at h'
    rw [toBytes8_split, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]),
      Int.toBytes_length, sep_assoc, sep_comm_l] at h'
    exact h'
  have h2 := Mem.storeInt_sep _ 4 _ _ m ⟨h1, Int.toBytes_length _ _⟩ v
  have h3 : m.storeInt (cellAddr 8 (r - 152) i + 4) 4 v =⋆ cell 8 (cellAddr 8 (r - 152) i)
      (W4H v (vs i)) ⋆ (F ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (RetCell ra r ⋆ X)))) := by
    unfold cell
    rw [toBytes8_W4H, Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length,
      sep_assoc, sep_comm_l]
    exact h2
  apply frame_body
  rw [hF]
  exact sep_conv (by ac_rfl) h3

/-! ### Calls -/

theorem ret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : ∃ F, m =⋆ RetCell ra r ⋆ F :=
  ⟨_, by unfold BodyMem Fr at h; ecancel⟩

theorem cret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) : m =⋆ Owned 8 (r - 160) ⋆ (Owned 24 (r - 184) ⋆ Fr r vs ra X) := by
  unfold BodyMem at h; rw [sep_comm_l] at h; exact h

theorem rest_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q)) :
    m =⋆ P ⋆ (Owned 24 (r - 184) ⋆ (Owned 8 (r - 160) ⋆ (CellsAt 8 (r - 152) vs 19 ⋆
      (RetCell ra r ⋆ Q)))) := by
  unfold BodyMem Fr at h; exact sep_conv (by ac_rfl) h

theorem rest_store {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {P P' Q : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra (P ⋆ Q))
    (hs : ∀ G, (m =⋆ P ⋆ G) → m' =⋆ P' ⋆ G) : m' =⋆ BodyMem r vs ra (P' ⋆ Q) := by
  unfold BodyMem Fr
  exact sep_conv (by ac_rfl) (hs _ (rest_load h))

theorem call_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) (x : Int64) :
    m.storeInt (r - 160) 8 x.toBitVec.toInt =⋆ CallMem r x vs ra X := by
  obtain ⟨bs, hbs, hm⟩ := Owned.elim (cret_load h)
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨hm, hbs⟩ x.toBitVec.toInt
  unfold CallMem; rw [sep_comm_l]; exact hs

theorem callmem_body {m : Mem 64} {r : BitVec 64} {x : Int64} {vs : Nat → Int} {ra : Int64}
    {X : Mem 64 → Prop} (h : m =⋆ CallMem r x vs ra X) : m =⋆ BodyMem r vs ra X := by
  unfold CallMem at h; unfold BodyMem
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩)
    (fun _ h => h) h) h

theorem body_mono {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {X Y : Mem 64 → Prop}
    (h : m =⋆ BodyMem r vs ra X) (hXY : ∀ m, X m → Y m) : m =⋆ BodyMem r vs ra Y := by
  unfold BodyMem Fr at *
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono
    (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) hXY h) h) h) h

/-! ## The memory -/

/-- The rest of the body's memory. -/
def TX {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc) (c : BitVec 64)
    (cl : SgLoc) (pl : BitVec 64) (lab : Array Nat) (nde nv : Int) (lens vv dv ev : Nat → Int)
    (W MK ST PS : Mem 64 → Prop) (b : NausparseF → Int) (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  VC L G ⋆ (DC L G ⋆ (EC L G ⋆ (SgS sg L G ⋆ (CS c cl nde nv lens ⋆
    (CellsAt 8 cl.v vv n ⋆ (CellsAt 4 cl.d dv n ⋆ (CellsAt 4 cl.e ev G.neighbors.size ⋆
    (CellsAt 4 pl (arrInt lab) n ⋆ (W ⋆ (MK ⋆ (ST ⋆ (PS ⋆ (nausparseR.At b ⋆ Z)))))))))))))

section Loads
variable {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64} {n : Nat}
  {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc} {c : BitVec 64} {cl : SgLoc}
  {pl : BitVec 64} {lab : Array Nat} {nde nv : Int} {lens vv dv ev : Nat → Int}
  {W MK ST PS : Mem 64 → Prop} {b : NausparseF → Int} {Z : Mem 64 → Prop}

theorem gv_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (G.offsets[i]! : Int)).At (cellAddr 8 L.v i)) ⋆ F := by
  unfold TX at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem gd_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i : Int)).At
      (cellAddr 4 L.d i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (DC L G) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem ge_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {j : Nat} (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)).At
      (cellAddr 4 L.e j)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (EC L G) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hj
  exact this

theorem lab_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt lab i)).At (cellAddr 4 pl i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 4 pl (arrInt lab) n) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem cv_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vv i)).At (cellAddr 8 cl.v i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 8 cl.v vv n) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem cd_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (dv i)).At (cellAddr 4 cl.d i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 4 cl.d dv n) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem ce_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    {j : Nat} (hj : j < G.neighbors.size) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (ev j)).At (cellAddr 4 cl.e j)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 4 cl.e ev G.neighbors.size) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hj
  exact this

theorem w_load {p : BitVec 64} {w : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w cap) MK ST PS b Z))
    {i : Nat} (hi : i < cap) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (w i)).At (cellAddr 4 p i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 4 p w cap) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem mk_load {p : BitVec 64} {mk : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p mk cap) ST PS b Z))
    {i : Nat} (hi : i < cap) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (mk i)).At (cellAddr 2 p i)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (CellsAt 2 p mk cap) _] at h
  have hF := rest_load h
  have := CellsAt.load hF hi
  exact this

theorem st_load {a : BitVec 64} {v : Int}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 a v) PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 v).At a) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (cell 2 a v) _] at h
  exact ⟨_, rest_load h⟩

theorem ns_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    (f : NausparseF) : ∃ F, m =⋆ Eq ((Int.toBytes 8 (b f)).At (nausparseR.addr f)) ⋆ F := by
  unfold TX at h; simp only [sep_comm_l _ (nausparseR.At b) _] at h
  have hF := rest_load h
  exact ⟨_, nausparseR.load hF f⟩

theorem sgv_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.v)).At (sg + 8)) ⋆ F := by
  unfold TX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 8) (ptr L.v)) _] at h
  exact ⟨_, rest_load h⟩

theorem sgd_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.d)).At (sg + 24)) ⋆ F := by
  unfold TX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 24) (ptr L.d)) _] at h
  exact ⟨_, rest_load h⟩

theorem sge_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr L.e)).At (sg + 32)) ⋆ F := by
  unfold TX SgS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (sg + 32) (ptr L.e)) _] at h
  exact ⟨_, rest_load h⟩

theorem csv_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.v)).At (c + 8)) ⋆ F := by
  unfold TX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 8) (ptr cl.v)) _] at h
  exact ⟨_, rest_load h⟩

theorem csd_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.d)).At (c + 24)) ⋆ F := by
  unfold TX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 24) (ptr cl.d)) _] at h
  exact ⟨_, rest_load h⟩

theorem cse_load (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z)) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptr cl.e)).At (c + 32)) ⋆ F := by
  unfold TX CS at h; simp only [sep_assoc, sep_comm_l _ (cell 8 (c + 32) (ptr cl.e)) _] at h
  exact ⟨_, rest_load h⟩

/-! ### Stores -/

theorem w_store {p : BitVec 64} {w : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p w cap) MK ST PS b Z))
    {i : Nat} (hi : i < cap) (v : Int) :
    m.storeInt (cellAddr 4 p i) 4 v =⋆
      BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev (CellsAt 4 p (upd w i v) cap) MK ST PS b Z) := by
  unfold TX at h ⊢
  simp only [sep_comm_l _ (CellsAt 4 p w cap) _] at h
  simp only [sep_comm_l _ (CellsAt 4 p (upd w i v) cap) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem mk_store {p : BitVec 64} {mk : Nat → Int} {cap : Nat}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p mk cap) ST PS b Z))
    {i : Nat} (hi : i < cap) (v : Int) :
    m.storeInt (cellAddr 2 p i) 2 v =⋆
      BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W (CellsAt 2 p (upd mk i v) cap) ST PS b Z) := by
  unfold TX at h ⊢
  simp only [sep_comm_l _ (CellsAt 2 p mk cap) _] at h
  simp only [sep_comm_l _ (CellsAt 2 p (upd mk i v) cap) _]
  exact rest_store h fun _ hF => CellsAt.store hF hi v

theorem st_store {a : BitVec 64} {v : Int}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 a v) PS b Z))
    (w : Int) : m.storeInt a 2 w =⋆
      BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK (cell 2 a w) PS b Z) := by
  unfold TX at h ⊢
  simp only [sep_comm_l _ (cell 2 a v) _] at h
  simp only [sep_comm_l _ (cell 2 a w) _]
  exact rest_store h fun _ hF => Mem.storeInt_sep _ 2 _ _ m ⟨hF, Int.toBytes_length _ _⟩ w

theorem ps_store {a : BitVec 64} {v : Int}
    (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST (cell 4 a v) b Z))
    (w : Int) : m.storeInt a 4 w =⋆
      BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST (cell 4 a w) b Z) := by
  unfold TX at h ⊢
  simp only [sep_comm_l _ (cell 4 a v) _] at h
  simp only [sep_comm_l _ (cell 4 a w) _]
  exact rest_store h fun _ hF => Mem.storeInt_sep _ 4 _ _ m ⟨hF, Int.toBytes_length _ _⟩ w

theorem ns_store (h : m =⋆ BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS b Z))
    (f : NausparseF) (v : Int) :
    m.storeInt (nausparseR.addr f) 8 v =⋆
      BodyMem r vs ra (TX G sg L c cl pl lab nde nv lens vv dv ev W MK ST PS (setF b f v) Z) := by
  unfold TX at h ⊢
  simp only [sep_comm_l _ (nausparseR.At b) _] at h
  simp only [sep_comm_l _ (nausparseR.At (setF b f v)) _]
  exact rest_store h fun _ hF => nausparseR.store hF f v

end Loads

end Track4.Sp.Fn.TestcanlabSg
