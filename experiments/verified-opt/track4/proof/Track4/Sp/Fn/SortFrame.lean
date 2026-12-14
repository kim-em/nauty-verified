import Track4.Sp.Fn.SortStmt

/-!
# The stack frame of `sortints` and `sortindirect`

Both functions have the same frame (sorttemplates.c's `stack[40]` of `{addr, len}` and three
spilled locals). From the entry `rsp` `r` (`rsp = r - 0x250` after the six pushes and
`sub $0x220`), the 720 bytes of `sortD` are, from the bottom:

| bytes | at | contents |
|---|---|---|
| 8 | `r - 720` | unused |
| 8 | `r - 0x2c8` (`-0x78(%rsp)`) | `nn` (sign-extended) |
| 4 | `r - 0x2c0` (`-0x70(%rsp)`) | `ba` |
| 4 | `r - 0x2bc` (`-0x6c(%rsp)`) | `dc` |
| 640 | `r - 0x2b8` (`-0x68(%rsp)`) | `stack[k]`: `addr` (8) at `+16k`, `len` (4) at `+16k+8`, 4 unused |
| 8 | `r - 0x38` | unused |
| 48 | `r - 48` | saved `rbx`, `rbp`, `r12`, `r13`, `r14`, `r15` |
-/

namespace Track4.Sp.Fn.SortFrame

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4

/-- One stack entry at `e`: `addr`, `len`, 4 unused bytes. -/
def Ent (e : BitVec 64) (a l : Int) : Mem 64 → Prop :=
  cell 8 e a ⋆ (cell 4 (e + 8) l ⋆ Owned 4 (e + 12))

/-- The entries `0 … n-1` of the stack array at `b`. -/
def StkAt (b : BitVec 64) (A L : Nat → Int) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => StkAt b A L n ⋆ Ent (b + BitVec.ofNat 64 (16 * n)) (A n) (L n)

theorem StkAt.congr {b : BitVec 64} {A L A' L' : Nat → Int} :
    ∀ {n : Nat}, (∀ i < n, A i = A' i) → (∀ i < n, L i = L' i) →
      StkAt b A L n = StkAt b A' L' n
  | 0, _, _ => rfl
  | n + 1, hA, hL => by
    rw [StkAt, StkAt, StkAt.congr (fun i hi => hA i (by omega)) (fun i hi => hL i (by omega)),
      hA n (by omega), hL n (by omega)]

/-- Entry `i` and a frame that depends on neither of its values. -/
theorem StkAt.focus (b : BitVec 64) (A L : Nat → Int) :
    ∀ (n i : Nat), i < n → ∃ F, ∀ a l,
      StkAt b (upd A i a) (upd L i l) n = Ent (b + BitVec.ofNat 64 (16 * i)) a l ⋆ F
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    by_cases hi : i = n
    · subst hi
      refine ⟨StkAt b A L i, fun a l => ?_⟩
      rw [StkAt, StkAt.congr (A' := A) (L' := L) (fun j hj => by simp [upd, Nat.ne_of_lt hj])
        (fun j hj => by simp [upd, Nat.ne_of_lt hj]), sep_comm]
      simp [upd]
    · obtain ⟨F, hF⟩ := StkAt.focus b A L n i (by omega)
      refine ⟨F ⋆ Ent (b + BitVec.ofNat 64 (16 * n)) (A n) (L n), fun a l => ?_⟩
      rw [StkAt, hF, sep_assoc]
      simp [upd, Ne.symm hi]

theorem ent_of_owned {e : BitVec 64} {m : Mem 64} (h : Owned 16 e m) : ∃ a l, Ent e a l m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 _ (by omega)] at h2
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  obtain ⟨a, ha⟩ := cell_of_owned h1
  obtain ⟨l, hl⟩ := cell_of_owned h3
  refine ⟨a, l, m1, m2, hu, hd, ha, m3, m4, hu', hd', hl, ?_⟩
  rwa [show e + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = e + 12 by bv_omega] at h4

theorem owned_of_ent {e : BitVec 64} {a l : Int} {m : Mem 64} (h : Ent e a l m) : Owned 16 e m := by
  rw [show (16 : Nat) = 8 + 8 from rfl, Owned.split 8 8 _ (by omega)]
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  refine ⟨m1, m2, hu, hd, owned_of_cell h1, ?_⟩
  rw [show (8 : Nat) = 4 + 4 from rfl, Owned.split 4 4 _ (by omega)]
  obtain ⟨m3, m4, hu', hd', h3, h4⟩ := h2
  refine ⟨m3, m4, hu', hd', owned_of_cell h3, ?_⟩
  rwa [show e + BitVec.ofNat 64 8 + BitVec.ofNat 64 4 = e + 12 by bv_omega]

theorem StkAt.of_owned (b : BitVec 64) :
    ∀ (n : Nat) (m : Mem 64), 16 * n ≤ 2 ^ 64 → Owned (16 * n) b m →
      ∃ A L, StkAt b A L n m
  | 0, m, _, h => ⟨fun _ => 0, fun _ => 0, by
      obtain ⟨bs, hl, rfl⟩ := h
      simp only [Nat.mul_zero, List.length_eq_zero_iff] at hl
      subst hl; rfl⟩
  | n + 1, m, hb, h => by
    rw [Nat.mul_succ, Owned.split _ _ _ (by omega)] at h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    obtain ⟨A, L, hAL⟩ := StkAt.of_owned b n m1 (by omega) h1
    obtain ⟨a, l, hal⟩ := ent_of_owned h2
    refine ⟨upd A n a, upd L n l, m1, m2, hu, hd, ?_, ?_⟩
    · rw [StkAt.congr (A' := A) (L' := L) (fun i hi => by simp [upd, Nat.ne_of_lt hi])
        (fun i hi => by simp [upd, Nat.ne_of_lt hi])]; exact hAL
    · simp only [upd, ↓reduceIte]; exact hal

theorem StkAt.owned (b : BitVec 64) (A L : Nat → Int) :
    ∀ (n : Nat) (m : Mem 64), 16 * n ≤ 2 ^ 64 → StkAt b A L n m → Owned (16 * n) b m
  | 0, m, _, h => by
    show Owned 0 b m
    rw [Owned.zero]; exact h
  | n + 1, m, hb, h => by
    rw [Nat.mul_succ, Owned.split _ _ _ (by omega)]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
    exact ⟨m1, m2, hu, hd, StkAt.owned b A L n m1 (by omega) h1, owned_of_ent h2⟩

/-- The frame below the entry `rsp` `r`, the return address `ra` and the caller's `Rest`. -/
def Fr (r : BitVec 64) (vs : Nat → Int) (l0 l1 l2 : Int) (A L : Nat → Int) (ra : Int64)
    (Rest : Mem 64 → Prop) : Mem 64 → Prop :=
  CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
    (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
    (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))))

/-- The saved registers in the frame's slots. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 0 = t.regs.rbx.toBitVec.toInt ∧ vs 1 = t.regs.rbp.toBitVec.toInt ∧
  vs 2 = t.regs.r12.toBitVec.toInt ∧ vs 3 = t.regs.r13.toBitVec.toInt ∧
  vs 4 = t.regs.r14.toBitVec.toInt ∧ vs 5 = t.regs.r15.toBitVec.toInt

theorem reserve720 (r : BitVec 64) :
    Reserve 720 r = Owned 8 (r - 720) ⋆ (Owned 8 (r - 0x2c8) ⋆ (Owned 4 (r - 0x2c0) ⋆
      (Owned 4 (r - 0x2bc) ⋆ (Owned 640 (r - 0x2b8) ⋆ (Owned 8 (r - 56) ⋆
      Owned 48 (r - 48)))))) := by
  show Owned (8 + (8 + (4 + (4 + (640 + (8 + 48)))))) (r - 720) = _
  rw [Owned.split 8 _ _ (by omega), Owned.split 8 _ _ (by omega), Owned.split 4 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 640 _ _ (by omega), Owned.split 8 _ _ (by omega),
    show r - 720 + BitVec.ofNat 64 8 = r - 0x2c8 by bv_omega,
    show r - 0x2c8 + BitVec.ofNat 64 8 = r - 0x2c0 by bv_omega,
    show r - 0x2c0 + BitVec.ofNat 64 4 = r - 0x2bc by bv_omega,
    show r - 0x2bc + BitVec.ofNat 64 4 = r - 0x2b8 by bv_omega,
    show r - 0x2b8 + BitVec.ofNat 64 640 = r - 56 by bv_omega,
    show r - 56 + BitVec.ofNat 64 8 = r - 48 by bv_omega]

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 720 r ⋆ Rest)) :
    ∃ vs l0 l1 l2 A L, m =⋆ Fr r vs l0 l1 l2 A L ra Rest := by
  rw [reserve720] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨m3, m4, hu3, hd3, h3, h4⟩ := h2
  obtain ⟨m5, m6, hu5, hd5, h5, h6⟩ := h3
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := h6
  obtain ⟨m9, m10, hu9, hd9, h9, h10⟩ := h8
  obtain ⟨m11, m12, hu11, hd11, h11, h12⟩ := h10
  obtain ⟨m13, m14, hu13, hd13, h13, h14⟩ := h12
  obtain ⟨m15, m16, hu15, hd15, h15, h16⟩ := h14
  obtain ⟨l0, hl0⟩ := cell_of_owned h7
  obtain ⟨l1, hl1⟩ := cell_of_owned h9
  obtain ⟨l2, hl2⟩ := cell_of_owned h11
  obtain ⟨A, L, hAL⟩ := StkAt.of_owned (r - 0x2b8) 40 m13 (by omega) h13
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 48) 6 m16 (by omega) h16
  refine ⟨vs, l0, l1, l2, A, L, ?_⟩
  have hall : m =⋆ (RetCell ra r ⋆ ((Owned 8 (r - 720) ⋆
      (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
      (StkAt (r - 0x2b8) A L 40 ⋆ (Owned 8 (r - 56) ⋆ CellsAt 8 (r - 48) vs 6)))))) ⋆ Rest)) :=
    ⟨m1, m2, hu, hd, h1, m3, m4, hu3, hd3, ⟨m5, m6, hu5, hd5, h5, m7, m8, hu7, hd7, hl0,
      m9, m10, hu9, hd9, hl1, m11, m12, hu11, hd11, hl2, m13, m14, hu13, hd13, hAL,
      m15, m16, hu15, hd15, h15, hvs⟩, h4⟩
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 720) ⋆
      (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
      (StkAt (r - 0x2b8) A L 40 ⋆ (Owned 8 (r - 56) ⋆ CellsAt 8 (r - 48) vs 6)))))) ⋆ Rest)) =
      Fr r vs l0 l1 l2 A L ra Rest := by
    unfold Fr; ac_rfl
  rw [e] at hall; exact hall

/-- Back to the caller's view: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int} {A L : Nat → Int}
    {ra : Int64} {Rest : Mem 64 → Prop} (h : m =⋆ Fr r vs l0 l1 l2 A L ra Rest) :
    m =⋆ Owned 8 r ⋆ (Reserve 720 r ⋆ Rest) := by
  rw [reserve720]
  unfold Fr at h
  have e : (CellsAt 8 (r - 48) vs 6 ⋆ (Owned 8 (r - 56) ⋆ (StkAt (r - 0x2b8) A L 40 ⋆
      (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆ (cell 4 (r - 0x2bc) l2 ⋆
      (Owned 8 (r - 720) ⋆ (RetCell ra r ⋆ Rest)))))))) =
      (RetCell ra r ⋆ ((Owned 8 (r - 720) ⋆ (cell 8 (r - 0x2c8) l0 ⋆ (cell 4 (r - 0x2c0) l1 ⋆
      (cell 4 (r - 0x2bc) l2 ⋆ (StkAt (r - 0x2b8) A L 40 ⋆ (Owned 8 (r - 56) ⋆
      CellsAt 8 (r - 48) vs 6)))))) ⋆ Rest)) := by ac_rfl
  rw [e] at h
  refine sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => sep_mono
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
      (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
        (fun _ h => owned_of_cell h) (fun _ h => sep_mono
          (fun m' h => StkAt.owned _ A L 40 m' (by omega) h) (fun _ h => sep_mono
            (fun _ h => h) (fun m' h => CellsAt.owned 8 _ vs 6 m' (by omega) h) h) h) h) h) h) h)
    (fun _ h => h) h) h

end Track4.Sp.Fn.SortFrame
