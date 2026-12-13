import Track4.Sp.Fn.IsautomSgSeg

/-!
# `isautom_sg`: the loop over the rows

`setup_spec` (index 34 to the loop head), the row's segments and the two inner loops.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.IsautomSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk053_layout

set_option maxRecDepth 100000 in
theorem c53a40 : chunk053.toExecutable.addrOf 40 = 0x409b1b := by decide
set_option maxRecDepth 100000 in
theorem c53a41 : chunk053.toExecutable.addrOf 41 = 0x409b22 := by decide

/-- A store into slot `i`, the stored memory named. -/
theorem slot_store_gen {m m' : Mem 64} {r : BitVec 64} {vs : Nat → Int} {ra : Int64}
    {X : Mem 64 → Prop} (h : m =⋆ BodyMem r vs ra X) {i : Nat} (hi : i < 15) {a : BitVec 64}
    (ha : a = cellAddr 8 (r - 120) i) (v : Int) (hm : m.storeInt a 8 v = m') :
    m' =⋆ BodyMem r (upd vs i v) ra X := hm ▸ slot_store h hi ha v

/-- The low byte after `setcc %r11b; mov %r11d, %r15d`. -/
theorem low8_setcc (r : BitVec 64) (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 (BitVec.ofNat 64
      (r.replaceLow x).toNat).toNat)) = x := by
  rw [ofNat_toNat_bv, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_setWidth_of_le _ (by omega), setWidth_replaceLow _ _ (by omega)]

section Setup
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L409b05`: `n > 0`; `2 * vmark1_sz`, `vmark1`, `vmark1_val` into `%dx`, `digraph = 0`, `i = 0`,
no row marked yet. -/
theorem setup_spec (vs : Nat → Int) (hsv : SavedOk t vs) (s : MachineData) (hR : PR t pp n L s)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (b .vmark1Sz).toNat)
    (hncap : n ≤ (b .vmark1Sz).toNat) (hmp0 : 0 ≤ b .vmark1)
    (hmpb : (b .vmark1).toNat + 2 * (b .vmark1Sz).toNat ≤ 2 ^ 47) (hn0 : 0 < n) (hn : n < 2 ^ 30)
    (hperm : ∀ x < n, perm[x]! < n) (hbnd : SgBounds sg L n G.neighbors.size)
    (val0 : Nat) (mk : Nat → Int) (hM : MOk (b .vmark1Sz).toNat val0 mk)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra
      (IsoX G sg L pp perm b (CellsAt 2 (BitVec.ofInt 64 (b .vmark1)) mk (b .vmark1Sz).toNat)
        (cell 2 vmark1ValA val0) Z)) :
    Eventually (step1 chunk053.toExecutable) (Head t ra G sg L pp perm Z b 0)
      ⟨s, chunk053.toExecutable.addrOf 34⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hR.rbx, BitVec.and_self, Track4.Sp.IO.ofNat32_toNat]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hz : (vt == BitVec.zero 32) = false := by
    rw [hvt]; simp only [beq_eq_false_iff_ne, ne_eq]; intro he
    have := congrArg BitVec.toNat he; simp at this; omega
  have hs : vt.msb = false := by
    rw [hvt, BitVec.msb_eq_decide]; simp; omega
  clear_value vt
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  simp only [ite_False']
  sym =>
  kstep 0
  kstep 2
  tactic =>
  obtain ⟨F1, h1⟩ := ns_load hmem .vmark1
  obtain ⟨F2, h2⟩ := st_load hmem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [address_size, rip_addr, c53a40]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    simp only [address_size, rip_addr, c53a41]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear h1 F1 h2 F2
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 2) (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV1 : Mem.storeInt _ _ _ _ = dm1
  have hm1 := slot_store_gen hmem (i := 2) (by omega)
    (by saddr; rw [hR.rsp]; try bv_omega) _ hV1
  clear hV1 h3 F3
  obtain ⟨F4, h4⟩ := slot_load hm1 (i := 1) (by omega)
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by saddr; rw [hR.rsp]; try bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV2 : Mem.storeInt _ _ _ _ = dm2
  have hm2 := slot_store_gen hm1 (i := 1) (by omega)
    (by saddr; rw [hR.rsp]; try bv_omega) _ hV2
  clear hV2 h4 F4
  sym =>
  kstep 4
  tactic =>
  have hcap63 : (b .vmark1Sz).toNat ≤ 2 ^ 46 := by
    omega
  refine .done _ ⟨rfl, _, val0, val0, mk, ⟨?_, ?_, ?_, hncap, hmp0, hmpb, hn0, hn, hperm, hbnd⟩,
    ⟨hR.df, hR.rsp, hR.rbp, hR.r10, hR.rcx, hR.r14, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩, hM, hM.st1,
    hM.st2, hn0, fun v hv => absurd hv (Nat.not_lt_zero v), hm2⟩
  · obtain ⟨h9, h10, h11, h12, h13, h14⟩ := hsv
    exact ⟨by simp [upd, h9], by simp [upd, h10], by simp [upd, h11], by simp [upd, h12],
      by simp [upd, h13], by simp [upd, h14]⟩
  · simp only [upd, ↓reduceIte, hr9]
    rw [toInt_ofNat64 (by omega)]
  · simp only [upd, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, hr9,
      BitVec.setWidth_eq, BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, ofNat_toNat_bv]
    show (BitVec.ofNat 64 (b .vmark1Sz).toNat + BitVec.ofInt 64
      ((BitVec.ofNat 64 (b .vmark1Sz).toNat).toInt * ((1 : Nat) : Int))).toInt = _
    rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt, ← BitVec.ofNat_add,
      toInt_ofNat64 (by omega)]
    omega
  · simp only [ofInt_ofBytes_toBytes 64 8 rfl]
  · show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 16 (Int.ofBytes (Int.toBytes 2 ↑val0)))) = _
    rw [ofInt_ofBytes_toBytes 16 2 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := hM.st2; omega
  · simp (config := { zetaDelta := true }) only [hR.r15]
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp (config := { zetaDelta := true }) only [hR.r12, BitVec.and_self]
    rw [low8_setcc]; decide

end Setup
end Track4.Sp.Fn.IsautomSg
