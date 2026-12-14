import Track4.Fn.T3Refa.GrowDefs

/-!
# `t3_refa`'s grow path: the `DYNALLOC1` blocks of `workperm` and `workset` (Tier A)

Per block, for any layout of `refaProg`: the head (`g_wh`, `g_sh`: the size test, to the next
block, to the allocation, or to `free(p)` returning to the allocation), the allocation (`g_wa`,
`g_sa`: the new size stored, to `nauty_zalloc`) and the post (`g_wp`, `g_sp`: the pointer
stored; the `je` to `alloc_error` not taken since the block is not `NULL`).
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

theorem g_ne_zero {x : BitVec 64} (h : x.toNat ≠ 0) : (x == BitVec.zero 64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro hx; apply h; rw [hx]; rfl

section Blocks
variable [WellFormedLayout refaProg]

set_option maxHeartbeats 4000000 in
theorem g_wh (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => ((m.pc = refaProg.toExecutable.addrOf 34 ∨ m.pc = refaProg.toExecutable.addrOf 26) ∧
          GB t P nb G m.data) ∨
        (m.pc = refaProg.toExecutable.addrOf 26 + -34433 ∧
          GK t P nb G (refaProg.toExecutable.addrOf 26) m.data))
      ⟨s, refaProg.toExecutable.addrOf 18⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_n_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 32#64 = s.regs.rsp.toBitVec + 88#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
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
  obtain ⟨F3, h3⟩ := g_nb_load hm .workperm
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
theorem g_wa (t : MachineData) (P : GP) (hok : P.Ok) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 31 + -33947 ∧
        GK t P (setF nb .workpermSz P.n) G (refaProg.toExecutable.addrOf 31) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * P.n))
      ⟨s, refaProg.toExecutable.addrOf 26⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_n_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 32#64 = s.regs.rsp.toBitVec + 88#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .workpermSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h2 (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .workpermSz hA (by kaddr; decide)
  clear hA
  obtain ⟨hvn, -, hn, -⟩ := hok
  simp only [ofNat_toNat_bv] at hm1
  rw [g_sx hvn (by omega), g_toInt64 (by omega)] at hm1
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
  simp only [ofNat_toNat_bv, g_sx hvn (by omega : P.n < 2 ^ 31), ofInt_toInt_mul, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((4 : Nat) : Int)).toNat = 4 from rfl]
  omega

set_option maxHeartbeats 4000000 in
theorem g_wp (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (p : Nat) (h : GB t P nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p ≤ 2 ^ 47) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 34 ∧ GB t P (setF nb .workperm p) G m.data)
      ⟨s, refaProg.toExecutable.addrOf 31⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, g_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := g_nb_load hm .workperm
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hw (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .workperm hA (by kaddr; decide)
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

set_option maxHeartbeats 4000000 in
theorem g_sh (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => ((m.pc = refaProg.toExecutable.addrOf 51 ∨ m.pc = refaProg.toExecutable.addrOf 43) ∧
          GB t P nb G m.data) ∨
        (m.pc = refaProg.toExecutable.addrOf 43 + -34512 ∧
          GK t P nb G (refaProg.toExecutable.addrOf 43) m.data))
      ⟨s, refaProg.toExecutable.addrOf 34⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_M_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 24#64 = s.regs.rsp.toBitVec + 80#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .worksetSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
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
  obtain ⟨F3, h3⟩ := g_nb_load hm .workset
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
theorem g_sa (t : MachineData) (P : GP) (hok : P.Ok) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (h : GB t P nb G s) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 48 + -34026 ∧
        GK t P (setF nb .worksetSz P.M) G (refaProg.toExecutable.addrOf 48) m.data ∧
        m.data.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M))
      ⟨s, refaProg.toExecutable.addrOf 43⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  obtain ⟨F1, h1⟩ := g_M_load hm
  have h1' := Track4.sep_at_eq h1 (show P.r + 24#64 = s.regs.rsp.toBitVec + 80#64 by rw [hrsp]; bv_omega)
  clear h1
  obtain ⟨F2, h2⟩ := g_nb_load hm .worksetSz
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h1' (by kaddr; rfl)
  case h_len => exact Track3.Refine.low4_len _
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq h2 (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .worksetSz hA (by kaddr; decide)
  clear hA
  obtain ⟨-, hvn, -, hn, -⟩ := hok
  simp only [ofNat_toNat_bv] at hm1
  rw [g_sx hvn (by omega), g_toInt64 (by omega)] at hm1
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
  simp only [ofNat_toNat_bv, g_sx hvn (by omega : P.M < 2 ^ 31), ofInt_toInt_mul, ofInt_zero64,
    ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 ((8 : Nat) : Int)).toNat = 8 from rfl]
  omega

set_option maxHeartbeats 4000000 in
theorem g_sp (t : MachineData) (P : GP) (nb : NaugraphF → Int) (G : Mem 64 → Prop)
    (s : MachineData) (p : Nat) (h : GB t P nb G s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 p) (hp0 : 0 < p) (hp1 : p ≤ 2 ^ 47) :
    Eventually (step1 refaProg.toExecutable)
      (fun m => m.pc = refaProg.toExecutable.addrOf 51 ∧ GB t P (setF nb .workset p) G m.data)
      ⟨s, refaProg.toExecutable.addrOf 48⟩ := by
  obtain ⟨hrsp, hdf, hm, hsv⟩ := h
  have hpv : s.regs.rax.toBitVec.toInt = (p : Int) := by rw [hrax, g_toInt64 (by omega)]
  obtain ⟨Fw, hw⟩ := g_nb_load hm .workset
  sym =>
  kstep 1
  case h_mem => tactic => exact Track4.sep_at_eq hw (by kaddr; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := g_nb_store hm .workset hA (by kaddr; decide)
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
