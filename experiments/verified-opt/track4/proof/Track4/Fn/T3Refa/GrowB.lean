import Track4.Fn.T3Refa.GrowWS

/-!
# `t3_refa`'s grow path: `bucket`'s `DYNALLOC1` (`n + 2` ints) (Tier A)

As `GrowWS.lean`: the head `g_bh`, the allocation `g_ba`, the post `g_bp`.
-/

namespace Track3.Refa
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState (setF NaugraphF naugraphR DynBlock)
open Track4 (Heap)
open Track4.Fn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- `leaq 2(%rax), %rax` on `n`. -/
theorem g_add2 (k : Nat) :
    BitVec.ofInt 64 (BitVec.ofNat 64 k).toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 2) =
      BitVec.ofNat 64 (k + 2) := by
  rw [BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero, BitVec.ofNat_add]
  rfl

theorem g_add2' (k : Nat) :
    BitVec.ofInt 64 (BitVec.ofNat 64 k).toInt + BitVec.ofInt 64 (Int64.toInt 2) =
      BitVec.ofNat 64 (k + 2) := by
  rw [BitVec.ofInt_toInt, BitVec.ofNat_add]
  rfl

section Blocks
variable [WellFormedLayout refaProg]

set_option maxHeartbeats 4000000 in
theorem g_bh (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => ((m.pc = refaProg.toExecutable.addrOf 70 ∨ m.pc = refaProg.toExecutable.addrOf 61) ∧
          GB t P nb G m.data) ∨
        (m.pc = refaProg.toExecutable.addrOf 61 + -34783 ∧
          GK t P nb G (refaProg.toExecutable.addrOf 61) m.data))
      ⟨s, refaProg.toExecutable.addrOf 51⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_n_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 32#64 = s.regs.rsp.toBitVec + 88#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .bucketSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
  kstep 1
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h2 (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v0 st0
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (st0.cf || st0.zf) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨Or.inl rfl, hrsp, hdf, hm, hsv⟩)
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 1; tactic =>
  rename_i v1 _
  clear_value v1
  sym => kstep 1; tactic =>
  by_cases hz : (v1 == BitVec.zero 64) = true
  · simp only [hz, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨Or.inr rfl, hrsp, hdf, hm, hsv⟩)
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F3, h3⟩ := g_nb_load hm .bucket
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (g_cut hm)
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h3 (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 64#64 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  exact .done _ (Or.inr ⟨rfl, rfl, hdf, Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hsv⟩)

set_option maxHeartbeats 4000000 in
theorem g_ba (t : MachineData) (P : GP) (hok : P.Ok) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 67 + -34301 ∧
        GK t P (setF nb .bucketSz ((P.n : Int) + 2)) G (refaProg.toExecutable.addrOf 67) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * (P.n + 2)))
      ⟨s, refaProg.toExecutable.addrOf 61⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_n_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 32#64 = s.regs.rsp.toBitVec + 88#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .bucketSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
  kstep 1
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h2 (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .bucketSz hA (by kaddr; decide)
  clear hA
  obtain ⟨hvn, -, hn, -⟩ := hok
  simp only [ofNat_toNat_bv, g_sx hvn (by omega : P.n < 2 ^ 31), g_add2, BitVec.setWidth_eq,
    g_toInt64 (by omega : P.n + 2 < 2 ^ 63)] at hm1
  rw [show ((P.n + 2 : Nat) : Int) = (P.n : Int) + 2 by omega] at hm1
  obtain ⟨bs, hbs, hmc⟩ := Owned.elim (g_cut hm1)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 64#64 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨rfl, hdf, Mem.storeInt_sep _ 8 bs _ _ ⟨hmc, hbs⟩ _, hsv⟩, ?_⟩
  dsimp only
  simp only [ofNat_toNat_bv, g_sx hvn (by omega : P.n < 2 ^ 31), g_add2', ofInt_toInt_mul, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

set_option maxHeartbeats 4000000 in
theorem g_bp (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (p : Nat) (h : GB t P nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p ≤ 2 ^ 47) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 70 ∧ GB t P (setF nb .bucket p) G m.data)
      ⟨s, refaProg.toExecutable.addrOf 67⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, g_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := g_nb_load hm .bucket
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hw (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .bucket hA (by kaddr; decide)
  clear hA
  rw [hpv] at hm1
  sym => kstep 2; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 p := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', BitVec.setWidth_eq,
      BitVec.and_self, ofNat_toNat_bv, hrax]
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 64 p == BitVec.zero 64) = false :=
    g_ne_zero (by rw [BitVec.toNat_ofNat]; omega)
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact .done _ ⟨rfl, hrsp, hdf, hm1, hsv⟩

end Blocks

end Track3.Refa
