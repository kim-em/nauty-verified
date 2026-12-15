import Track4.Sp.Fn.T3Isautom.Defs

/-!
# `t3s_isautom`: the guard, the pushes and the setup (0..21)

The guard (0..8) reads `vmark1_sz` and `vmark1_val`: if `n > vmark1_sz` (a `PREPAREMARKS1`
reallocation) or `vmark1_val + n > 32000` (a `RESETMARKS1` wrap could happen), `.Lia_old`
(126..127) jumps to gcc's `isautom_sg` having changed only `r8` (its low half kept), `rax`, `r9`
and the flags (`OldS`). Otherwise (`n > 0` by the contract, so 123 is not reached) the five pushes
and the setup reach `Head v0 0` with `v0 = vmark1_val`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt upd)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

/-- At gcc's `isautom_sg` (`tgt`): only `rax`, `r8`'s upper half, `r9` and the flags differ from
the entry `t`. -/
def OldS (t : MachineData) (tgt : Int64) (st : MachineState) : Prop :=
  st.pc = tgt ∧ st.data.dmem = t.dmem ∧ st.data.df = t.df ∧ st.data.rom = t.rom ∧
  st.data.regs.rsp = t.regs.rsp ∧ st.data.regs.rdi = t.regs.rdi ∧
  st.data.regs.rsi = t.regs.rsi ∧ st.data.regs.rdx = t.regs.rdx ∧
  st.data.regs.rcx = t.regs.rcx ∧ st.data.regs.r8.toBitVec.setWidth 32 = t.regs.r8.toBitVec.setWidth 32 ∧
  st.data.regs.rbx = t.regs.rbx ∧ st.data.regs.rbp = t.regs.rbp ∧
  st.data.regs.r12 = t.regs.r12 ∧ st.data.regs.r13 = t.regs.r13 ∧
  st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15

theorem vsz_addr : nausparseR.addr .vmark1Sz = 0x434410#64 := by decide
theorem vmk_addr : nausparseR.addr .vmark1 = 0x434418#64 := by decide

theorem sw32 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem zx16 {v : Nat} (h : v < 2 ^ 15) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 (v : Int))))) =
      BitVec.ofNat 64 v := by
  rw [Track4.ofInt_ofBytes_toBytes 16 2 rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem a_cond (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned) && !(a - b == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  rw [← Bool.not_or, be_cond']
  by_cases h : a.toNat ≤ b.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

/-- After the guard (9): only `rax = vmark1_val`, `r8 = n`, `r9` and the flags changed. -/
def G9 (t : MachineData) (n val : Nat) (sz : Int) (st : MachineState) : Prop :=
  st.pc = iaProg.toExecutable.addrOf 9 ∧ st.data.dmem = t.dmem ∧ st.data.df = t.df ∧
  st.data.regs.rsp = t.regs.rsp ∧ st.data.regs.rdi = t.regs.rdi ∧
  st.data.regs.rsi = t.regs.rsi ∧ st.data.regs.rdx = t.regs.rdx ∧
  st.data.regs.rbx = t.regs.rbx ∧ st.data.regs.rbp = t.regs.rbp ∧
  st.data.regs.r12 = t.regs.r12 ∧ st.data.regs.r13 = t.regs.r13 ∧
  st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧
  st.data.regs.r8.toBitVec = BitVec.ofNat 64 n ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 val ∧
  n ≤ sz.toNat ∧ val + n ≤ 32000

set_option maxHeartbeats 8000000 in
theorem guard_spec (vs0 : Nat → Int) (val : Nat) (mk : Nat → Int)
    (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val) Z))
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000)
    (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hc0 : 0 ≤ b .vmark1Sz) (hcap' : b .vmark1Sz < 2 ^ 63)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hperm : ∀ x < n, perm[x]! < n) (hB : SgBounds sg L n G.neighbors.size) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => OldS t (iaProg.toExecutable.addrOf 128 + -21702) st ∨
        G9 t n val (b .vmark1Sz) st)
      ⟨t, iaProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨F0, h0⟩ := ns_load hm0 .vmark1Sz
  obtain ⟨F1, h1⟩ := st_load hm0
  have hcapn : BitVec.ofInt 64 (b .vmark1Sz) = BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have h8 : BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r8.toNat) = BitVec.ofNat 64 n := by
    rw [ofNat32_toNat, hr8, Track4.signExtend_ofNat32' (by omega)]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq h0 ?_
    simp only [address_size, vsz_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n - BitVec.ofNat 64 (b .vmark1Sz).toNat := by
    simp (config := { zetaDelta := true }) only [h8, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn,
      Track4.ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vt
  subst hvt
  have hcn : (BitVec.ofNat 64 (b .vmark1Sz).toNat).toNat = (b .vmark1Sz).toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have hnn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr8' : (BitVec.signExtend 64 (BitVec.ofNat 32 t.regs.r8.toNat)).setWidth 32 =
      t.regs.r8.toBitVec.setWidth 32 := by
    rw [h8, sw32, hr8]
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [h8, ofNat_toNat_bv, Nat.shiftRight_zero, hcapn,
    a_cond, hnn, hcn, Track4.ofInt_ofBytes_toBytes 64 8 rfl]
  by_cases hlt : (b .vmark1Sz).toNat < n
  · rw [decide_eq_true hlt]
    simp only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [sw32, hr8], rfl, rfl, rfl, rfl, rfl,
      rfl⟩)
  have hle : n ≤ (b .vmark1Sz).toNat := by omega
  rw [decide_eq_false hlt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq h1 ?_
    simp only [address_size]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [zx16 (show val < 2 ^ 15 by omega)]
  have hadd : BitVec.ofNat 64 val + BitVec.ofNat 64 n = BitVec.ofNat 64 (val + n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 2
  tactic =>
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
    BitVec.add_zero, BitVec.mul_one, BitVec.ofInt_natCast, Nat.shiftRight_zero, hadd]
  have hvn : (BitVec.ofNat 64 (val + n)).toNat = val + n := by
    rw [BitVec.toNat_ofNat]; omega
  have h32k : (32000#64).toNat = 32000 := rfl
  sym =>
  kstep 1
  tactic =>
  simp (config := { zetaDelta := true }) only [a_cond, hvn, h32k]
  by_cases hbig : 32000 < val + n
  · rw [decide_eq_true hbig]
    simp only [↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [sw32, hr8], rfl, rfl, rfl,
      rfl, rfl, rfl⟩)
  rw [decide_eq_false hbig]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, ofNat_toNat_bv, Nat.shiftRight_zero]
  have hz : (vt == BitVec.zero 64) = false := by
    rw [hvt, beq_zero_ofNat (by omega)]; simp only [decide_eq_false_iff_not]; omega
  have hs : vt.msb = false := by
    rw [hvt, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  clear_value vt
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_False']
  exact .done _ (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hle,
    by omega⟩)

set_option maxHeartbeats 16000000 in
theorem setup9 (vs0 : Nat → Int) (val : Nat) (mk : Nat → Int) (sd : MachineData)
    (hG : G9 t n val (b .vmark1Sz) ⟨sd, iaProg.toExecutable.addrOf 9⟩)
    (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val) Z))
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000)
    (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hperm : ∀ x < n, perm[x]! < n) (hB : SgBounds sg L n G.neighbors.size) :
    Eventually (step1 iaProg.toExecutable) (Head t ra G sg L pp perm Z b val 0)
      ⟨sd, iaProg.toExecutable.addrOf 9⟩ := by
  obtain ⟨-, hdm, hdf', hrsp, hrdi', hrsi', hrdx', hrbx, hrbp, hr12, hr13, hr14, hr15, hr8, hrax,
    hle, hvn⟩ := hG
  simp only at hdm hdf' hrsp hrdi' hrsi' hrdx' hrbx hrbp hr12 hr13 hr14 hr15 hr8 hrax
  have hmA := hm0
  rw [← hdm] at hmA
  obtain ⟨F14, hF14⟩ := slot_load hmA (i := 14) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hF14 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a14
  have ha14 : a14 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 14 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a14; subst ha14
  have hmP14 := slot_store hmA (i := 14) (by omega) rfl sd.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm14 at hmP14 ⊢
  clear hF14 F14
  obtain ⟨F13, hF13⟩ := slot_load hmP14 (i := 13) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hF13 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a13
  have ha13 : a13 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 13 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a13; subst ha13
  have hmP13 := slot_store hmP14 (i := 13) (by omega) rfl sd.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm13 at hmP13 ⊢
  clear hF13 F13
  obtain ⟨F12, hF12⟩ := slot_load hmP13 (i := 12) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hF12 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a12
  have ha12 : a12 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 12 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a12; subst ha12
  have hmP12 := slot_store hmP13 (i := 12) (by omega) rfl sd.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm12 at hmP12 ⊢
  clear hF12 F12
  obtain ⟨F11, hF11⟩ := slot_load hmP12 (i := 11) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hF11 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a11
  have ha11 : a11 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 11 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a11; subst ha11
  have hmP11 := slot_store hmP12 (i := 11) (by omega) rfl sd.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm11 at hmP11 ⊢
  clear hF11 F11
  obtain ⟨F10, hF10⟩ := slot_load hmP11 (i := 10) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact Track4.Sp.Fn.IsautomSg.sep_at_eq hF10 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a10
  have ha10 : a10 = cellAddr 8 (t.regs.rsp.toBitVec - 120) 10 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega
  clear_value a10; subst ha10
  have hmP10 := slot_store hmP11 (i := 10) (by omega) rfl sd.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm10 at hmP10 ⊢
  clear hF10 F10
  have hsav : SavedS t (upd (upd (upd (upd (upd vs0 14 sd.regs.rbx.toBitVec.toInt) 13
      sd.regs.rbp.toBitVec.toInt) 12 sd.regs.r12.toBitVec.toInt) 11 sd.regs.r14.toBitVec.toInt) 10
      sd.regs.r15.toBitVec.toInt) := by
    simp [SavedS, upd, hrbx, hrbp, hr12, hr14, hr15]
  generalize upd (upd (upd (upd (upd vs0 14 sd.regs.rbx.toBitVec.toInt) 13
      sd.regs.rbp.toBitVec.toInt) 12 sd.regs.r12.toBitVec.toInt) 11 sd.regs.r14.toBitVec.toInt) 10
      sd.regs.r15.toBitVec.toInt = vs1 at hsav hmP10
  obtain ⟨Fv, hv⟩ := sgv_load hmP10
  obtain ⟨Fd, hd⟩ := sgd_load hmP10
  obtain ⟨Fe, he⟩ := sge_load hmP10
  obtain ⟨Fk, hk⟩ := ns_load hmP10 .vmark1
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq hv ?_
    saddr; rw [hrdi', hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq hd ?_
    saddr; rw [hrdi', hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq he ?_
    saddr; rw [hrdi', hrdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine Track4.Sp.Fn.IsautomSg.sep_at_eq hk ?_
    simp only [address_size, vmk_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 64 8 rfl]
  have hcb' := hcb.resolve_left (by omega)
  have hmpb : (b .vmark1).toNat + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47 := by
    obtain ⟨h1, h2⟩ := hcb'
    have h3 : ((b .vmark1).toNat : Int) = b .vmark1 := Int.toNat_of_nonneg h1
    have h4 : (((b .vmark1).toNat + 2 * (b .vmark1Sz).toNat : Nat) : Int) ≤ 2 ^ 47 := by
      rw [Int.natCast_add, Int.natCast_mul, h3]; exact h2
    exact Int.ofNat_le.mp h4
  refine .done _ ⟨rfl, vs1, val, mk, ⟨hsav, hle, hcb'.1, hmpb, hn0, hn, hperm, hB, hv1,
    by omega⟩, ⟨hdf' ▸ hdf, ?_, hr13, hrsi' ▸ hrsi, ptr_bv _, ptr_bv _, ptr_bv _, rfl, hr8, ?_⟩, ?_, ?_,
    ⟨hv1, hv2, hmk⟩, by omega, hn0, fun v hv => absurd hv (Nat.not_lt_zero _), hmP10⟩
  · simp only [cellAddr]; bv_omega
  · have h0 := congrArg BitVec.toNat hrdx
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, hrdx'] at h0 ⊢
    omega
  · simp (config := { zetaDelta := true }) [BitVec.xor_self]
  · rw [← UInt64.toNat_toBitVec, hrax]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega


set_option maxHeartbeats 4000000 in
theorem entry_spec (vs0 : Nat → Int) (val : Nat) (mk : Nat → Int)
    (hdf : t.df = false)
    (hm0 : t.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs0 ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val) Z))
    (hrdi : t.regs.rdi.toBitVec = sg) (hrsi : t.regs.rsi.toBitVec = pp)
    (hrdx : t.regs.rdx.toBitVec.setWidth 32 = 0#32)
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hv1 : 1 ≤ val) (hv2 : val ≤ 32000)
    (hmk : ∀ i < (b .vmark1Sz).toNat, 0 ≤ mk i ∧ mk i ≤ val)
    (hc0 : 0 ≤ b .vmark1Sz) (hcap' : b .vmark1Sz < 2 ^ 63)
    (hcb : (b .vmark1Sz).toNat = 0 ∨ (0 ≤ b .vmark1 ∧ b .vmark1 + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47))
    (hperm : ∀ x < n, perm[x]! < n) (hB : SgBounds sg L n G.neighbors.size) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => OldS t (iaProg.toExecutable.addrOf 128 + -21702) st ∨
        Head t ra G sg L pp perm Z b val 0 st)
      ⟨t, iaProg.toExecutable.addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (guard_spec t ra G sg L pp perm Z b vs0 val mk hdf hm0 hrdi hrsi
    hrdx hr8 hn0 hn hv1 hv2 hmk hc0 hcap' hcb hperm hB) fun st hst => ?_
  rcases hst with hO | hG
  · exact .done _ (Or.inl hO)
  · obtain ⟨sd, pc⟩ := st
    have hpc : pc = iaProg.toExecutable.addrOf 9 := hG.1
    subst hpc
    exact eventually_trans _ _ _ _ (setup9 t ra G sg L pp perm Z b vs0 val mk sd hG hdf hm0 hrdi hrsi
      hrdx hn0 hn hv1 hv2 hmk hcb hperm hB) fun s h => .done _ (Or.inr h)

end

end Track3.SpIsautom
