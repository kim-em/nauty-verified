import Track4.Fn.Doref.Slots

/-!
# `doref`: the body's memory at the three calls

The body (`Body`) seen as the callee's `SysV.Call` memory, and the callee's `SysV.Ret` memory seen
as the body again (with fresh slots `vs 0 … vs 4`):

* `zcall_mem`, `zret_mem`: `nauty_zalloc` (24 bytes of reservation, `rsp = r - 144`);
* `fcall_mem`: `free` (none);
* `ref_call_mem`, `ref_ret_mem`: `refproc` (`rsp = r - 176`, the four stack arguments and `d`
  bytes of reservation).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Doref

open Track4.Dense Track4.NautyState Track4.RefineC

theorem dsep_conv {X Y : Mem 64 → Prop} {m : Mem 64} (e : X = Y) (h : X m) : Y m := e ▸ h

/-- The body's memory above the callees' slots: the vector slots, the saved registers, the return
address, the stack arguments and `X`. -/
def FrO (P : DP) (ws : Nat → Int) (X : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned 16 (P.r - 104) ⋆ (Owned 16 (P.r - 88) ⋆ (CellsAt 8 (P.r - 72) ws 9 ⋆
    (RetCell P.ra P.r ⋆ (DArgs P.r P.pcnt P.pact P.pcode P.rp P.mi P.ma P.M P.n ⋆ X))))

theorem body_eq2 (P : DP) (vs ws : Nat → Int) (X : Mem 64 → Prop) :
    Body P vs ws X = Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆
      (CellsAt 8 (P.r - 176) vs 9 ⋆ FrO P ws X) := by
  rw [body_eq]
  simp only [FrO]
  ac_rfl

theorem frO_pull (P : DP) (ws : Nat → Int) (Q Z : Mem 64 → Prop) :
    FrO P ws (Q ⋆ Z) = Q ⋆ FrO P ws Z := by
  simp only [FrO]
  ac_rfl

theorem body_mono {P : DP} {vs ws : Nat → Int} {X X' : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Body P vs ws X) (hX : ∀ m', X m' → X' m') : m =⋆ Body P vs ws X' := by
  rw [body_eq2] at h ⊢
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => ?_) h) h
  simp only [FrO] at h ⊢
  iterate 4 refine sep_mono (fun _ h => h) (fun _ h => ?_) h
  exact sep_mono (fun _ h => h) hX h

theorem cellsAt3 (b : BitVec 64) (f : Nat → Int) :
    CellsAt 8 b f 3 = cell 8 b (f 0) ⋆ (cell 8 (b + 8) (f 1) ⋆ cell 8 (b + 16) (f 2)) := by
  simp only [CellsAt, emp_sep, sep_assoc]
  rw [show cellAddr 8 b 0 = b by simp [cellAddr], show cellAddr 8 b 1 = b + 8 by simp [cellAddr],
    show cellAddr 8 b 2 = b + 16 by simp [cellAddr]]

/-- The nine slots from `a`, one by one up to `vs 4`. -/
theorem cells9s (a : BitVec 64) (vs : Nat → Int) :
    CellsAt 8 a vs 9 = cell 8 a (vs 0) ⋆ (cell 8 (a + 8) (vs 1) ⋆ (cell 8 (a + 16) (vs 2) ⋆
      (cell 8 (a + 24) (vs 3) ⋆ (cell 8 (a + 32) (vs 4) ⋆
      CellsAt 8 (a + 40) (fun x => vs (5 + x)) 4)))) := by
  rw [cells9, cellsAt3]
  rw [show cellAddr 8 a 0 = a by simp [cellAddr], show cellAddr 8 a 1 = a + 8 by simp [cellAddr],
    show cellAddr 8 a 4 = a + 32 by simp [cellAddr], show cellAddr 8 a 5 = a + 40 by simp [cellAddr],
    show a + 8 + 8 = a + 16 by bv_omega, show a + 8 + 16 = a + 24 by bv_omega]
  simp only [sep_assoc]

/-- Five slots of unknown contents become cells again, with the four locals. -/
theorem regain {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {Q : Mem 64 → Prop}
    (h : m =⋆ Owned 40 a ⋆ (CellsAt 8 (a + 40) (fun x => vs (5 + x)) 4 ⋆ Q)) :
    ∃ vs' : Nat → Int, (∀ i, 5 ≤ i → vs' i = vs i) ∧ (m =⋆ CellsAt 8 a vs' 9 ⋆ Q) := by
  rw [← sep_assoc] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h1
  obtain ⟨w, hw⟩ := CellsAt.of_owned 8 a 5 m3 (by omega) h3
  refine ⟨fun i => if i < 5 then w i else vs i, fun i hi => by simp only; rw [ite_eq_right_iff]; intro; omega, ?_⟩
  have e : CellsAt 8 a (fun i => if i < 5 then w i else vs i) 9 =
      CellsAt 8 a w 5 ⋆ CellsAt 8 (a + 40) (fun x => vs (5 + x)) 4 := by
    rw [show 9 = 5 + 4 from rfl, CellsAt.append, show cellAddr 8 a 5 = a + 40 by simp [cellAddr]]
    rw [CellsAt.congr (n := 5) (ws := w) (fun i hi => by simp [hi]),
      CellsAt.congr (n := 4) (ws := fun x => vs (5 + x)) (fun i _ => by rw [ite_eq_right_iff]; intro; omega)]
  rw [e]
  exact ⟨m1, m2, hu, hd, ⟨m3, m4, hu', hd', hw, h4⟩, h2⟩

theorem owned_cell8 {a : BitVec 64} {v : Int} {m : Mem 64} (h : cell 8 a v m) : Owned 8 a m :=
  owned_of_cell h

theorem owned40 (a : BitVec 64) :
    Owned 8 a ⋆ (Owned 8 (a + 8) ⋆ (Owned 8 (a + 16) ⋆ (Owned 8 (a + 24) ⋆ Owned 8 (a + 32)))) =
      Owned 40 a := by
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega)]
  rw [show a + BitVec.ofNat 64 8 = a + 8 from rfl, show a + 8 + BitVec.ofNat 64 8 = a + 16 by bv_omega,
    show a + 16 + BitVec.ofNat 64 8 = a + 24 by bv_omega,
    show a + 24 + BitVec.ofNat 64 8 = a + 32 by bv_omega]

theorem owned24 (a : BitVec 64) :
    Owned 8 a ⋆ (Owned 8 (a + 8) ⋆ Owned 8 (a + 16)) = Owned 24 a := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 8 _ _ (by omega)]
  rw [show a + BitVec.ofNat 64 8 = a + 8 from rfl, show a + 8 + BitVec.ofNat 64 8 = a + 16 by bv_omega]

theorem low_eq (P : DP) :
    P.r - BitVec.ofNat 64 (176 + P.d) = P.r - 176 - BitVec.ofNat 64 P.d := by
  rw [BitVec.ofNat_add]; bv_omega

section Calls
variable {m : Mem 64} (P : DP) (vs ws : Nat → Int)

/-- What `nauty_zalloc` leaves alone: all but the heap and its reservation. -/
def ZR (Z : Mem 64 → Prop) : Mem 64 → Prop :=
  Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (cell 8 (P.r - 176) (vs 0) ⋆
    (CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆ FrO P ws Z))

theorem zcall_mem {cap p : Int} {Y : Mem 64 → Prop} {ra' : Int64}
    (h : m =⋆ Body P vs ws (XW cap p (Heap ⋆ Y))) (h4 : vs 4 = ra'.toBitVec.toInt) :
    m =⋆ RetCell ra' (P.r - 144) ⋆ (Reserve 24 (P.r - 144) ⋆ (Heap ⋆ ZR P vs ws (XW cap p Y))) := by
  rw [body_eq2, cells9s, h4] at h
  have e : XW cap p (Heap ⋆ Y) = Heap ⋆ XW cap p Y := by simp only [XW]; ac_rfl
  rw [e, frO_pull] at h
  have h' : m =⋆ Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆
      ((cell 8 (P.r - 176) (vs 0) ⋆ (Owned 8 (P.r - 176 + 8) ⋆ (Owned 8 (P.r - 176 + 16) ⋆
        (Owned 8 (P.r - 176 + 24) ⋆ (cell 8 (P.r - 176 + 32) ra'.toBitVec.toInt ⋆
        CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4))))) ⋆
        (Heap ⋆ FrO P ws (XW cap p Y))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => owned_cell8 h) (fun _ h => sep_mono
        (fun _ h => owned_cell8 h) (fun _ h => sep_mono (fun _ h => owned_cell8 h)
          (fun _ h => h) h) h) h) h) (fun _ h => h) h) h
  have e2 : Reserve 24 (P.r - 144) = Owned 24 (P.r - 176 + 8) := by
    rw [Reserve, show P.r - 144 - BitVec.ofNat 64 24 = P.r - 176 + 8 by bv_omega]
  rw [e2, ← owned24, show P.r - 176 + 8 + 8 = P.r - 176 + 16 by bv_omega,
    show P.r - 176 + 8 + 16 = P.r - 176 + 24 by bv_omega,
    show P.r - 144 = P.r - 176 + 32 by bv_omega]
  refine dsep_conv ?_ h'
  simp only [ZR, RetCell, cell]
  ac_rfl

theorem zret_mem {cap p : Int} {Y C : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (P.r - 144) ⋆ (Reserve 24 (P.r - 144) ⋆ (Heap ⋆ (C ⋆ ZR P vs ws (XW cap p Y))))) :
    ∃ vs' : Nat → Int, (∀ i, 5 ≤ i → vs' i = vs i) ∧
      (m =⋆ Body P vs' ws (XW cap p (Heap ⋆ (C ⋆ Y)))) := by
  have e2 : Reserve 24 (P.r - 144) = Owned 8 (P.r - 176 + 8) ⋆ (Owned 8 (P.r - 176 + 16) ⋆
      Owned 8 (P.r - 176 + 24)) := by
    rw [Reserve, show P.r - 144 - BitVec.ofNat 64 24 = P.r - 176 + 8 by bv_omega, ← owned24,
      show P.r - 176 + 8 + 8 = P.r - 176 + 16 by bv_omega,
      show P.r - 176 + 8 + 16 = P.r - 176 + 24 by bv_omega]
  rw [e2, show P.r - 144 = P.r - 176 + 32 by bv_omega] at h
  simp only [ZR] at h
  have h' : m =⋆ Owned 8 (P.r - 176 + 32) ⋆ ((Owned 8 (P.r - 176 + 8) ⋆ (Owned 8 (P.r - 176 + 16) ⋆
      Owned 8 (P.r - 176 + 24))) ⋆ (Heap ⋆ (C ⋆ (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆
      (Owned 8 (P.r - 176) ⋆ (CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆
      FrO P ws (XW cap p Y))))))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
        sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_cell8 h) (fun _ h => h) h) h)
        h) h) h) h
  have e : XW cap p (Heap ⋆ (C ⋆ Y)) = Heap ⋆ (C ⋆ XW cap p Y) := by simp only [XW]; ac_rfl
  have h2 : m =⋆ Owned 40 (P.r - 176) ⋆ (CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ FrO P ws (XW cap p (Heap ⋆ (C ⋆ Y))))) := by
    rw [← owned40, e, frO_pull, frO_pull]
    exact dsep_conv (by ac_rfl) h'
  obtain ⟨vs', hv, h3⟩ := regain h2
  refine ⟨vs', hv, ?_⟩
  rw [body_eq2]
  exact dsep_conv (by ac_rfl) h3

theorem fcall_mem {X : Mem 64 → Prop} {ra' : Int64}
    (h : m =⋆ Body P vs ws X) (h4 : vs 4 = ra'.toBitVec.toInt) :
    ∃ FR, m =⋆ RetCell ra' (P.r - 144) ⋆ (Reserve 0 (P.r - 144) ⋆ FR) := by
  rw [body_eq2, cells9s, h4] at h
  refine ⟨Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ (cell 8 (P.r - 176) (vs 0) ⋆
    (cell 8 (P.r - 176 + 8) (vs 1) ⋆ (cell 8 (P.r - 176 + 16) (vs 2) ⋆ (cell 8 (P.r - 176 + 24) (vs 3) ⋆
    (CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆ FrO P ws X))))), ?_⟩
  rw [show P.r - 144 = P.r - 176 + 32 by bv_omega, Reserve, Owned.zero, emp_sep]
  refine dsep_conv ?_ h
  simp only [RetCell, cell]
  ac_rfl

/-- What `refproc` leaves alone besides its arguments: the locals and the frame above. -/
def RR (V : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆ FrO P ws V

theorem ref_call_mem {A B V : Mem 64 → Prop} {ra' : Int64}
    (h : m =⋆ Body P vs ws (A ⋆ (B ⋆ (Heap ⋆ V))))
    (h0 : vs 0 = ra'.toBitVec.toInt)
    (h1 : Int.toBytes 8 (vs 1) = Int.toBytes 8 (ptr P.pact))
    (h2 : Int.toBytes 8 (vs 2) = Int.toBytes 8 (ptr P.pcode))
    (h3 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 P.M ∧ vs 3 = c.toInt)
    (h4 : ∃ c : BitVec 64, c.setWidth 32 = BitVec.ofInt 32 P.n ∧ vs 4 = c.toInt) :
    m =⋆ RetCell ra' (P.r - 176) ⋆ (Reserve P.d (P.r - 176) ⋆
      (StackArgs (P.r - 176) P.pact P.pcode P.M P.n ⋆ (A ⋆ B ⋆ Heap ⋆ RR P vs ws V))) := by
  obtain ⟨c3, hc3, e3⟩ := h3
  obtain ⟨c4, hc4, e4⟩ := h4
  rw [body_eq2, cells9s, h0, frO_pull, frO_pull, frO_pull, low_eq] at h
  have ec1 : cell 8 (P.r - 176 + 8) (vs 1) = cell 8 (P.r - 176 + 8) (ptr P.pact) := by
    simp only [cell, h1]
  have ec2 : cell 8 (P.r - 176 + 16) (vs 2) = cell 8 (P.r - 176 + 16) (ptr P.pcode) := by
    simp only [cell, h2]
  rw [ec1, ec2] at h
  have h' : m =⋆ Owned P.d (P.r - 176 - BitVec.ofNat 64 P.d) ⋆
      ((cell 8 (P.r - 176) ra'.toBitVec.toInt ⋆ (cell 8 (P.r - 176 + 8) (ptr P.pact) ⋆
        (cell 8 (P.r - 176 + 16) (ptr P.pcode) ⋆ (StackInt (P.r - 176 + 24) P.M ⋆
        (StackInt (P.r - 176 + 32) P.n ⋆ CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4))))) ⋆
        (A ⋆ (B ⋆ (Heap ⋆ FrO P ws V)))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => h)
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
        (fun _ h => sep_mono (fun _ h => ⟨c3, hc3, e3 ▸ h⟩)
          (fun _ h => sep_mono (fun _ h => ⟨c4, hc4, e4 ▸ h⟩) (fun _ h => h) h) h) h) h) h)
      (fun _ h => h) h) h
  refine dsep_conv ?_ h'
  simp only [RR, StackArgs, Reserve, RetCell, cell]
  ac_rfl

theorem ref_ret_mem {A B V : Mem 64 → Prop}
    (h : m =⋆ Owned 8 (P.r - 176) ⋆ (Reserve P.d (P.r - 176) ⋆
      (StackArgs (P.r - 176) P.pact P.pcode P.M P.n ⋆ (A ⋆ B ⋆ Heap ⋆ Junk ⋆ RR P vs ws V)))) :
    ∃ vs' : Nat → Int, (∀ i, 5 ≤ i → vs' i = vs i) ∧
      (m =⋆ Body P vs' ws (A ⋆ (B ⋆ (Heap ⋆ V)))) := by
  have hJ : ∀ m', (A ⋆ B ⋆ Heap ⋆ Junk ⋆ RR P vs ws V) m' → (Heap ⋆ (A ⋆ B) ⋆ RR P vs ws V) m' :=
    fun _ h => sep_mono (fun _ h => Heap.absorb (R := A ⋆ B) (P := Junk)
      (dsep_conv (by ac_rfl) h)) (fun _ h => h) h
  simp only [StackArgs] at h
  have h' : m =⋆ Owned 8 (P.r - 176) ⋆ (Reserve P.d (P.r - 176) ⋆
      ((Owned 8 (P.r - 176 + 8) ⋆ Owned 8 (P.r - 176 + 16) ⋆ Owned 8 (P.r - 176 + 24) ⋆
        Owned 8 (P.r - 176 + 32)) ⋆ (Heap ⋆ (A ⋆ B) ⋆ RR P vs ws V))) :=
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
      sep_mono (fun _ h => sep_mono (fun _ h => sep_mono (fun _ h => sep_mono
        (fun _ h => owned_cell8 h) (fun _ h => owned_cell8 h) h)
        (fun _ h => let ⟨_, _, h⟩ := h; owned_cell8 h) h)
        (fun _ h => let ⟨_, _, h⟩ := h; owned_cell8 h) h) hJ h) h) h
  have h2 : m =⋆ Owned 40 (P.r - 176) ⋆ (CellsAt 8 (P.r - 176 + 40) (fun x => vs (5 + x)) 4 ⋆
      (Owned P.d (P.r - BitVec.ofNat 64 (176 + P.d)) ⋆ FrO P ws (A ⋆ (B ⋆ (Heap ⋆ V))))) := by
    rw [← owned40, low_eq, frO_pull, frO_pull, frO_pull]
    rw [Reserve] at h'
    refine dsep_conv ?_ h'
    simp only [RR]
    ac_rfl
  obtain ⟨vs', hv, h3⟩ := regain h2
  refine ⟨vs', hv, ?_⟩
  rw [body_eq2]
  exact dsep_conv (by ac_rfl) h3

end Calls

end Track4.Fn.Doref
