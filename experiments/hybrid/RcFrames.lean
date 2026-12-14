import RcFrame

/-!
# The frame of every phase of `refine_core`

Each memory function of the block and loop lemmas is a frame of the areas it writes:
the save area, the inner fields, the call set-ups and the final zeroing write the scratch (1);
the zeroing writes `count` (6), `workperm` (10), `bucket` (9) and `posp` (11); `count[0] = n`
and the cell scan write `count` and `posp`; `DELELEMENT` writes `active` (7); `EMPTYSET` and
`ADDELEMENT` write `workset` (8); a call's push writes the return slot (12).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- Repeated `Frame.store` down to `Frame.refl`; leaves the store addresses' side goals. -/
macro "kframe" : tactic =>
  `(tactic| (repeat (first | exact Frame.refl _ _ | refine Frame.store ?_ _ _ _ (by decide) ?_)))

section
variable {L : Lay} (h : L.Ok) {S : List Nat}
include h

theorem Lay.Ok.frame_save (hS : 1 ∈ S) (m : DataMem) (ra : BitVec 64) (r : Reg64s) :
    Frame (L.In S) m (saveMem m L.A ra r) := by
  unfold saveMem
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

theorem Lay.Ok.frame_in1 (hS : 1 ∈ S) (m : DataMem) (G LAB PT NC : BitVec 64) :
    Frame (L.In S) m (in1Mem m L.A G LAB PT NC) := by
  unfold in1Mem
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

theorem Lay.Ok.frame_in2 (hS : 1 ∈ S) (m : DataMem) (CNT ACT WS BK WP : BitVec 64) :
    Frame (L.In S) m (in2Mem m L.A CNT ACT WS BK WP) := by
  unfold in2Mem
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

theorem Lay.Ok.frame_in3 (hS : 1 ∈ S) (m : DataMem) (lv mm : BitVec 32) (n : Nat) :
    Frame (L.In S) m (in3Mem m L.A lv mm n) := by
  unfold in3Mem
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

theorem Lay.Ok.frame_inner (hS : 1 ∈ S) (m : DataMem) (G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv mm : BitVec 32)
    (n : Nat) : Frame (L.In S) m (innerMem m L.A G LAB PT NC CNT ACT WS BK WP lv mm n) :=
  ((h.frame_in1 hS _ _ _ _ _).trans (h.frame_in2 hS _ _ _ _ _ _)).trans (h.frame_in3 hS _ _ _ _)

theorem Lay.Ok.frame_zero (hS : 1 ∈ S) (m : DataMem) : Frame (L.In S) m (scratchZero m L.A) := by
  unfold scratchZero zCMem zBMem zAMem
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

/-- The stores of the trivial call's set-up (instructions 167-171). -/
theorem Lay.Ok.frame_triv (hS : 1 ∈ S) (m : DataMem) (x y z : Int) :
    Frame (L.In S) m (Mem.storeInt (Mem.storeInt (Mem.storeInt m (L.A + 396#64) 4 x) (L.A + 400#64) 4 y)
      (L.A + 408#64) 8 z) := by
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

/-- The stores of the nontrivial call's set-up (instructions 217-231). -/
theorem Lay.Ok.frame_cells (hS : 1 ∈ S) (m : DataMem) (a b c d e : Int) :
    Frame (L.In S) m (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m
      (L.A + 300#64) 4 a) (L.A + 304#64) 4 b) (L.A + 308#64) 4 c) (L.A + 312#64) 4 d) (L.A + 320#64) 8 e) := by
  kframe
  all_goals exact fun j hj => h.inScr hS _ j (by omega) (by omega)

/-- A store of `w` bytes at element offset `o` of area `i ∈ S`. -/
theorem Lay.Ok.frame_area {i : Nat} (hi : i ∈ S) {b : BitVec 64} (hb : (L.area i).1 = b) (m : DataMem) (o w : Nat)
    (v : Int) (hw : o + w ≤ (L.area i).2) : Frame (L.In S) m (Mem.storeInt m (b + BitVec.ofNat 64 o) w v) :=
  Frame.store' _ _ _ (by have := h.len_lt i; omega) fun j hj => by
    rw [add_ofNat_ofNat]; exact h.inA hi hb (by omega)

theorem Lay.Ok.frame_zw2 (h6 : 6 ∈ S) (h10 : 10 ∈ S) (j : Nat) :
    ∀ (m : DataMem) (k : Nat), 2 * (k + j) ≤ L.n → Frame (L.In S) m (zw2 L.CNT L.WP m k j) := by
  induction j with
  | zero => intro m k _; exact Frame.refl _ _
  | succ j ih =>
    intro m k hb
    rw [zw2]
    exact ((h.frame_area h6 rfl m _ 8 0 (by simp; omega)).trans
      (h.frame_area h10 rfl _ _ 8 0 (by simp; omega))).trans (ih _ (k + 1) (by omega))

theorem Lay.Ok.frame_zw1 (h9 : 9 ∈ S) (h11 : 11 ∈ S) (j : Nat) :
    ∀ (m : DataMem) (k : Nat), k + j ≤ L.n + 1 → Frame (L.In S) m (zw1 L.BK m k j) := by
  induction j with
  | zero => intro m k _; exact Frame.refl _ _
  | succ j ih =>
    intro m k hb
    rw [zw1]
    refine Frame.trans (Frame.store' _ 8 0 (by decide) fun t ht => ?_) (ih _ (k + 1) (by omega))
    rw [add_ofNat_ofNat]; exact h.inBK h9 h11 _ (by omega)

theorem Lay.Ok.frame_odd (h6 : 6 ∈ S) (h10 : 10 ∈ S) (m : DataMem) :
    Frame (L.In S) m (oddMem m L.CNT L.WP L.n) := by
  have := h.n_pos
  unfold oddMem
  split
  · exact Frame.refl _ _
  · exact (h.frame_area h6 rfl m _ 4 0 (by simp; omega)).trans (h.frame_area h10 rfl _ _ 4 0 (by simp; omega))

/-- The memory after the zeroing (`pMem2`) is a frame of `count`, `workperm`, `bucket`, `posp`. -/
theorem Lay.Ok.frame_pMem2 (h6 : 6 ∈ S) (h9 : 9 ∈ S) (h10 : 10 ∈ S) (h11 : 11 ∈ S) (m : DataMem) :
    Frame (L.In S) m (pMem2 m L.CNT L.WP L.BK L.n) :=
  ((h.frame_zw2 h6 h10 _ m 0 (by omega)).trans (h.frame_odd h6 h10 _)).trans (h.frame_zw1 h9 h11 _ _ 0 (by omega))

theorem Lay.Ok.frame_cnt0 (h6 : 6 ∈ S) (m : DataMem) (v : Int) : Frame (L.In S) m (Mem.storeInt m L.CNT 4 v) :=
  Frame.store' _ _ _ (by decide) fun j hj => h.inA h6 rfl (by have := h.n_pos; simp; omega)

theorem Lay.Ok.frame_scanMem (h6 : 6 ∈ S) (h11 : 11 ∈ S) (ptn : Nat → Int) (lv : Int) (k : Nat) :
    ∀ (c1 pv : Nat) (m : DataMem), pv < L.n → Frame (L.In S) m (scanMem L.CNT L.PP ptn lv L.n k c1 pv m) := by
  induction k with
  | zero => intro _ _ m _; exact Frame.refl _ _
  | succ k ih =>
    intro c1 pv m hpv
    rw [scanMem]
    split
    · rename_i hc1
      have f1 := h.frame_area h11 rfl m (4 * c1) 4
        (BitVec.ofNat 32 (NautyVerified.RefineCells.cellEnd ptn lv (L.n - c1) c1)).toInt (by simp; omega)
      dsimp only
      split
      · exact f1.trans (ih _ pv _ hpv)
      · exact ((f1.trans (h.frame_area h6 rfl _ _ 4 _ (by simp; omega))).trans
          (h.frame_area h6 rfl _ _ 4 _ (by simp; omega))).trans (ih _ c1 _ hc1)
    · exact Frame.refl _ _

/-- The memory after the cell scan (`pMem3`). -/
theorem Lay.Ok.frame_pMem3 (h6 : 6 ∈ S) (h11 : 11 ∈ S) (m : DataMem) (ptn : Nat → Int) (lv : Int) :
    Frame (L.In S) m (pMem3 m L.CNT L.BK ptn lv L.n) :=
  (h.frame_cnt0 h6 m _).trans (h.frame_scanMem h6 h11 ptn lv _ 0 0 _ h.n_pos)

/-- `DELELEMENT(active, c)` for `c < n`. -/
theorem Lay.Ok.frame_del (h7 : 7 ∈ S) (m : DataMem) (c : Nat) (hc : c < L.n) (v : Int) :
    Frame (L.In S) m (Mem.storeInt m (L.ACT + BitVec.ofNat 64 (8 * (c / 64))) 8 v) :=
  h.frame_area h7 rfl m _ 8 v (by have := h.n_le; simp; omega)

/-- `ADDELEMENT(workset, v)` for `v < n`. -/
theorem Lay.Ok.frame_add (h8 : 8 ∈ S) (m : DataMem) (c : Nat) (hc : c < L.n) (v : Int) :
    Frame (L.In S) m (Mem.storeInt m (L.WS + BitVec.ofNat 64 (8 * (c / 64))) 8 v) :=
  h.frame_area h8 rfl m _ 8 v (by have := h.n_le; simp; omega)

/-- `EMPTYSET(workset, m)` from word `j`. -/
theorem Lay.Ok.frame_ez (h8 : 8 ∈ S) (k : Nat) :
    ∀ (mem : DataMem) (j : Nat), j + k ≤ L.m → Frame (L.In S) mem (ezMem mem L.WS j k) := by
  induction k with
  | zero => intro mem j _; rw [ezMem_zero]; exact Frame.refl _ _
  | succ k ih =>
    intro mem j hjk
    rw [ezMem_succ]
    exact (h.frame_area h8 rfl mem _ 8 _ (by simp; omega)).trans (ih _ (j + 1) (by omega))

/-- A store into the return slot. -/
theorem Lay.Ok.frame_slot (h12 : 12 ∈ S) (m : DataMem) (v : Int) : Frame (L.In S) m (Mem.storeInt m L.RSP 8 v) :=
  Frame.store' _ _ _ (by decide) fun j hj => h.inA h12 rfl (by simpa using hj)

end

theorem view_isSome : ∀ (rs : List Region) {d : BitVec 64 → Option UInt8} {a : BitVec 64}, (d a).isSome →
    (view rs d a).isSome
  | [], _, _, h => h
  | (b, L, f) :: rs, d, a, h => by
    simp only [view]
    split
    · rfl
    · exact view_isSome rs h

/-- What a callee's conclusion `Holds d (view (written R outs) (m[·]?))` gives: a frame of `R`. -/
theorem Lay.Ok.frame_written {R : List Region} {outs : List (List Nat)} {m d : DataMem}
    (hd : Holds d (view (written R outs) (m[·]?))) :
    Frame (fun a => ∃ r ∈ R, Inside r.1 r.2.1 a) m d := by
  have sub : ∀ r ∈ written R outs, ∃ r' ∈ R, r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
    intro r hr
    simp only [written, List.mem_map] at hr
    obtain ⟨⟨r', o⟩, hz, rfl⟩ := hr
    exact ⟨r', List.of_mem_zip hz |>.1, rfl, rfl⟩
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [hd a, view_outside]
    intro r hr hin
    obtain ⟨r', hr', e1, e2⟩ := sub r hr
    exact ha ⟨r', hr', by rw [← e1, ← e2]; exact hin⟩
  · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hd a]
    exact view_isSome _ ((Std.ExtHashMap.mem_iff_isSome_getElem? ..).mp ha)

end NautyVerified.Hybrid.RcAsm
