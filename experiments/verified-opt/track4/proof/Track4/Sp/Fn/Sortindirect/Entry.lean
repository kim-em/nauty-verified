import Track4.Sp.Fn.Sortindirect.Ins

/-!
# `sortindirect`: the prologue (idx 0 → 18 / 250)

`cmp $1,%edx; jle` (not taken: `len ≥ 2`), six pushes into the frame's slots, `r15d = len`,
`r14d = 1`, `r9d = 0`, `r13 = x0`, `r12 = q`, `rsp -= 0x220`, `stack[0] = (x0, len)`, then
`cmp $0xa,%r15d; jle L407c4f`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort

/-- A store into saved-register slot `i`. -/
theorem fslot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {l0 l1 l2 : Int}
    {A L : Nat → Int} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ SortFrame.Fr r vs l0 l1 l2 A L ra Rest) {i : Nat} (hi : i < 6) (v : Int) :
    m.storeInt (cellAddr 8 (r - 48) i) 8 v =⋆ SortFrame.Fr r (upd vs i v) l0 l1 l2 A L ra Rest := by
  unfold SortFrame.Fr at h ⊢
  exact CellsAt.store h hi v

theorem lea10 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 (1#64).toInt + BitVec.ofInt 64 0 +
    BitVec.ofInt 64 (-1))) = 0#64 := by decide

theorem ea0 (r : BitVec 64) : r - 696 + BitVec.ofNat 64 (16 * 0) =
    BitVec.ofNat 64 (r - 592).toNat + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-104) := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (-104) = 0#64 - 104#64 from rfl]
  bv_omega
theorem ea0' (r : BitVec 64) : r - 696 + BitVec.ofNat 64 (16 * 0) =
    r - 592 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-104) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (-104) = 0#64 - 104#64 from rfl]
  bv_omega
theorem ea8 (r : BitVec 64) : r - 696 + BitVec.ofNat 64 (16 * 0) + 8 =
    BitVec.ofNat 64 (r - 592).toNat + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-96) := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (-96) = 0#64 - 96#64 from rfl]
  bv_omega
theorem ea8' (r : BitVec 64) : r - 696 + BitVec.ofNat 64 (16 * 0) + 8 =
    r - 592 + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-96) := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 (-96) = 0#64 - 96#64 from rfl]
  bv_omega

theorem cle10 (v : Nat) (h : v < 2 ^ 31) :
    ((BitVec.ofNat 32 v - 10#32).msb != ((BitVec.ofNat 32 v - 10#32).toInt != (BitVec.ofNat 32 v).toInt - 10) ||
      BitVec.ofNat 32 v - 10#32 == BitVec.zero 32) = decide (v ≤ 10) := by
  have := Track4.cond_le32 (BitVec.ofNat 32 v) 10#32
  rw [Track4.Search.Othernode.toInt32_ofNat h, show (10#32).toInt = 10 from rfl] at this
  simp only [Track4.Search.Othernode.toInt32_ofNat h] at this ⊢
  rw [this]; simp only [decide_eq_decide]; omega

theorem entry_post (P : Par) (hok : P.Ok)
    (hrdi : P.t.regs.rdi.toBitVec = P.p + BitVec.ofNat 64 (4 * P.start)) (hrsi : P.t.regs.rsi.toBitVec = P.q)
    (hl : 2 ≤ P.len) (hdf : P.t.df = false) {r : BitVec 64} (hr : P.t.regs.rsp.toBitVec = r)
    {vs1 : Nat → Int} {l0 l1 l2 : Int} {A0 L0 : Nat → Int} {dm8 : Mem 64}
    (hsav : SortFrame.SavedOk P.t vs1)
    (hm8 : SortFrame.Fr r vs1 l0 l1 l2 (upd A0 0 P.t.regs.rdi.toBitVec.toInt) (upd L0 0 ↑P.len) P.ra
      (CellsAt 4 P.p (arrInt P.X) P.X.size ⋆ (CellsAt 4 P.q (arrInt P.Y) P.Y.size ⋆ P.R)) dm8) :
    ∀ st : MachineData, st.regs.rsp.toBitVec = r - 592 → st.df = P.t.df →
      st.regs.r12.toBitVec = P.t.regs.rsi.toBitVec → st.dmem = dm8 →
      st.regs.r13.toBitVec = P.t.regs.rdi.toBitVec → st.regs.r15.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 P.len) →
      st.regs.r9.toBitVec = 0#64 → st.regs.r14.toBitVec = 1#64 → AtDisp P P.X P.start P.len [] st := by
  intro st e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨outer_init P.X P.Y P.start P.len hok.1 (by omega), upd A0 0 P.t.regs.rdi.toBitVec.toInt,
    upd L0 0 P.len, ⟨vs1, l0, l1, l2, hsav, by rw [e1, hr], by rw [e2, hdf], by rw [e3, hrsi],
    by rw [e4, hr]; exact hm8⟩, fun i hi => absurd hi (by simp), ?_, by rw [e5, hrdi], by rw [e6, ss32],
    by rw [e7]; rfl, by rw [e8]; rfl⟩
  simp only [List.length_nil, upd, if_pos rfl, if_true]
  rw [BitVec.ofInt_toInt, hrdi]

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- `EntryB`. -/
theorem entry_b (P : Par) (hok : P.Ok) : EntryB P := by
  intro hcall hrdi hrsi hrdx hl
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨vs0, l0, l1, l2, A0, L0, hm0⟩ := entry_mem hmem
  generalize hr : P.t.regs.rsp.toBitVec = r at hm0
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 P.len - 1#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  have e2 : BitVec.ofNat 32 P.t.regs.rdx.toNat = BitVec.ofNat 32 P.len := by
    rw [← hrdx, UInt64.toNat, BitVec.ofNat_toNat]
  simp only [e2, cle1 P.len hok.2.1]
  have hd : decide (P.len ≤ 1) = false := decide_eq_false (by omega)
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F5, hF5⟩ := slot_load hm0 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; rw [hr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (r - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; rw [hr]; bv_omega
  clear_value a5; subst ha5
  have hm1 := fslot_store hm0 (i := 5) (by omega) P.t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F4, hF4⟩ := slot_load hm1 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (r - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm2 := fslot_store hm1 (i := 4) (by omega) P.t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F3, hF3⟩ := slot_load hm2 (i := 3) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (r - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm3 := fslot_store hm2 (i := 3) (by omega) P.t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  sym => kstep 1; tactic =>
  simp only [address_size, Int64.reduceToInt, lea10]
  sym => kstep 1; tactic =>
  obtain ⟨F2, hF2⟩ := slot_load hm3 (i := 2) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (r - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm4 := fslot_store hm3 (i := 2) (by omega) P.t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  sym => kstep 1; tactic =>
  obtain ⟨F1, hF1⟩ := slot_load hm4 (i := 1) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (r - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hm5 := fslot_store hm4 (i := 1) (by omega) P.t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F0, hF0⟩ := slot_load hm5 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (r - 48) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  have hm6 := fslot_store hm5 (i := 0) (by omega) P.t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  sym => kstep 1; tactic =>
  rename_i w _
  have hw : w = r - 0x250 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value w; subst hw
  have hsav : SortFrame.SavedOk P.t (upd (upd (upd (upd (upd (upd vs0 5 P.t.regs.r15.toBitVec.toInt) 4
      P.t.regs.r14.toBitVec.toInt) 3 P.t.regs.r13.toBitVec.toInt) 2 P.t.regs.r12.toBitVec.toInt) 1
      P.t.regs.rbp.toBitVec.toInt) 0 P.t.regs.rbx.toBitVec.toInt) := by
    simp [SortFrame.SavedOk, upd]
  generalize upd (upd (upd (upd (upd (upd vs0 5 P.t.regs.r15.toBitVec.toInt) 4
      P.t.regs.r14.toBitVec.toInt) 3 P.t.regs.r13.toBitVec.toInt) 2 P.t.regs.r12.toBitVec.toInt) 1
      P.t.regs.rbp.toBitVec.toInt) 0 P.t.regs.rbx.toBitVec.toInt = vs1 at hsav hm6
  obtain ⟨FA, hA⟩ := stk_addr_load hm6 (k := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hA (by
      simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
        ofNat64_toNat, BitVec.ofInt_toInt]
      exact ea0 r)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat]
  rw [← ea0' r]
  have hm7 := stk_addr_store hm6 (k := 0) (by omega) P.t.regs.rdi.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm7 at hm7 ⊢
  obtain ⟨FL, hL⟩ := stk_len_load hm7 (k := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hL (by
      simp (config := { zetaDelta := true }) only [address_size, Int64.reduceToInt, BitVec.setWidth_eq,
        BitVec.ofInt_toInt]
      exact ea8 r)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [address_size, Int64.reduceToInt, BitVec.setWidth_eq, ofNat64_toNat, BitVec.ofInt_toInt,
    BitVec.ofNat_toNat]
  rw [← ea8' r, e2, Track4.Search.Othernode.toInt32_ofNat hok.2.1]
  have hm8 := stk_len_store hm7 (k := 0) (by omega) (P.len : Int)
  generalize Mem.storeInt _ _ _ _ = dm8 at hm8 ⊢
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 P.len - 10#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, zx32, ss32]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [zx32, cle10 P.len hok.2.1]
  by_cases hn : P.len ≤ 10
  · simp only [hn, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨entry_post P hok hrdi hrsi hl hdf hr hsav hm8 _ rfl rfl rfl rfl rfl rfl rfl rfl, by rw [if_neg (by omega)]⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨entry_post P hok hrdi hrsi hl hdf hr hsav hm8 _ rfl rfl rfl rfl rfl rfl rfl rfl, by rw [if_pos (by omega)]⟩

end Blocks

end Track4.Sp.Fn.Sortindirect
