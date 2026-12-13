import Track4.Sp.Fn.SortFrame

/-!
# Loads and stores in the frame of `sortints` / `sortindirect`

`SortFrame.Fr` access for the machine proofs of both functions: the saved-register slots and
the return address (epilogue), the 16-byte stack entries (`stack[k].addr` at
`r - 0x2b8 + 16 k`, `stack[k].len` at `+ 8`), and the caller's memory `Rest` (`fr_rest`).
-/

open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Fn.SortFrame

open Track4

/-- The address of stack entry `k`. -/
abbrev entA (r : BitVec 64) (k : Nat) : BitVec 64 := r - 0x2b8 + BitVec.ofNat 64 (16 * k)

theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) {i : Nat} (hi : i < 6) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 48) i)) ⋆ F := by
  unfold Fr at h
  exact CellsAt.load h hi

theorem ret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) : ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold Fr at h
  refine ⟨CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
    (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
    (Owned 8 (r - 720) ⋆ Rest)))))), ?_⟩
  have e : (RetCell ra r ⋆ (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆
      (StkAt (r - 0x2b8) A L 40 ⋆ (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆
      (cell 4 (r - 0x2bc) l2 ⋆ (Owned 8 (r - 720) ⋆ Rest)))))))) =
      (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
      (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
      (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))))) := by ac_rfl
  rw [e]; exact h

theorem ofInt_toInt_bytes8 (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- The registers restored from the slots. -/
theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 0)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 1)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 2)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 3)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 4)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 5)))) = t.regs.r15 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨ofInt_toInt_bytes8 _, ofInt_toInt_bytes8 _, ofInt_toInt_bytes8 _, ofInt_toInt_bytes8 _,
    ofInt_toInt_bytes8 _, ofInt_toInt_bytes8 _⟩

/-- A part `Q` of the caller's memory comes out of the frame. -/
theorem fr_rest (r : BitVec 64) (vs : Nat → Int) (l0 l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Q Rest : Mem 64 → Prop) :
    Fr r vs l0 l1 l2 A L ra (Q ⋆ Rest) = Q ⋆ Fr r vs l0 l1 l2 A L ra Rest := by
  unfold Fr; ac_rfl

theorem upd_same (f : Nat → Int) (k : Nat) : upd f k (f k) = f := by
  funext j; unfold upd; split <;> simp_all

/-- Stack entry `k` with a frame independent of its two fields. -/
theorem fr_ent (r : BitVec 64) (vs : Nat → Int) (l0 l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) {k : Nat} (hk : k < 40) :
    ∃ F, ∀ a l, Fr r vs l0 l1 l2 (upd A k a) (upd L k l) ra Rest = Ent (entA r k) a l ⋆ F := by
  obtain ⟨F0, hF0⟩ := StkAt.focus (r - 0x2b8) A L 40 k hk
  refine ⟨CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (F0 ⋆
    (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
    (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest))))))), fun a l => ?_⟩
  unfold Fr
  rw [hF0 a l, sep_assoc, sep_comm_l (Owned 8 (r - 56)), sep_comm_l (CellsAt 8 (r - 48) vs 6)]

theorem stk_len_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) {k : Nat} (hk : k < 40) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (L k)).At (entA r k + 8)) ⋆ F := by
  obtain ⟨F, hF⟩ := fr_ent r vs l0 l1 l2 A L ra Rest hk
  have e := hF (A k) (L k)
  rw [upd_same, upd_same] at e
  rw [e] at h
  unfold Ent at h
  refine ⟨cell 8 (entA r k) (A k) ⋆ (Owned 4 (entA r k + 12) ⋆ F), ?_⟩
  have e2 : (cell 8 (entA r k) (A k) ⋆ (cell 4 (entA r k + 8) (L k) ⋆ Owned 4 (entA r k + 12))) ⋆ F
      = cell 4 (entA r k + 8) (L k) ⋆ (cell 8 (entA r k) (A k) ⋆ (Owned 4 (entA r k + 12) ⋆ F)) := by
    ac_rfl
  rw [e2] at h; exact h

theorem stk_addr_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) {k : Nat} (hk : k < 40) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (A k)).At (entA r k)) ⋆ F := by
  obtain ⟨F, hF⟩ := fr_ent r vs l0 l1 l2 A L ra Rest hk
  have e := hF (A k) (L k)
  rw [upd_same, upd_same] at e
  rw [e] at h
  unfold Ent at h
  exact ⟨_, by rw [sep_assoc] at h; exact h⟩

theorem stk_len_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) {k : Nat} (hk : k < 40) (v : Int) :
    m.storeInt (entA r k + 8) 4 v =⋆ Fr r vs l0 l1 l2 A (upd L k v) ra Rest := by
  obtain ⟨F, hF⟩ := fr_ent r vs l0 l1 l2 A L ra Rest hk
  have e := hF (A k) (L k)
  rw [upd_same, upd_same] at e
  rw [e] at h
  unfold Ent at h
  have e2 : ∀ l, (cell 8 (entA r k) (A k) ⋆ (cell 4 (entA r k + 8) l ⋆ Owned 4 (entA r k + 12))) ⋆ F
      = cell 4 (entA r k + 8) l ⋆ (cell 8 (entA r k) (A k) ⋆ (Owned 4 (entA r k + 12) ⋆ F)) :=
    fun l => by ac_rfl
  rw [e2] at h
  have hs := Mem.storeInt_sep _ 4 _ _ m ⟨h, Int.toBytes_length _ _⟩ v
  have e3 := hF (A k) v
  rw [upd_same] at e3
  rw [e3]
  unfold Ent
  rw [e2]
  exact hs

theorem stk_addr_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) {k : Nat} (hk : k < 40) (v : Int) :
    m.storeInt (entA r k) 8 v =⋆ Fr r vs l0 l1 l2 (upd A k v) L ra Rest := by
  obtain ⟨F, hF⟩ := fr_ent r vs l0 l1 l2 A L ra Rest hk
  have e := hF (A k) (L k)
  rw [upd_same, upd_same] at e
  rw [e] at h
  unfold Ent at h
  rw [sep_assoc] at h
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨h, Int.toBytes_length _ _⟩ v
  have e3 := hF v (L k)
  rw [upd_same] at e3
  rw [e3]
  unfold Ent
  rw [sep_assoc]
  exact hs

end Track4.Sp.Fn.SortFrame
