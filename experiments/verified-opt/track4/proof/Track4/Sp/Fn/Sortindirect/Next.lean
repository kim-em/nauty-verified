import Track4.Sp.Fn.Sortindirect.Inv
import Track4.Sp.Fn.SortFrameMem
import Track4.Shared.Fn.Search.Othernode.Newlevel

/-!
# `sortindirect`: `L407d81` (`test r9d; je L407fd4` = epilogue and `ret`; else pop to `L407c38`)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort

theorem sep_at_eq' {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem lea_dec (x : UInt64) (k : Nat) (c : Int64) (hc : c.toInt = -1)
    (hx : x.toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 1)) (hk : k < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 c.toInt)) = BitVec.ofNat 64 k := by
  have e1 : BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt = x.toBitVec := by
    rw [BitVec.ofInt_toInt]; exact (BitVec.ofNat_toNat 64 x.toBitVec).trans (BitVec.setWidth_eq _)
  rw [e1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    Track4.Search.Othernode.lea32m1 _ _ c hx hc]
  have e2 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
  rw [e2, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sext_ofNat (k : Nat) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_of_msb, BitVec.toInt_eq_toNat_of_msb]
  · simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · simp [BitVec.msb_eq_decide]; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem rev_top {α : Type} [Inhabited α] (x : α) (l : List α) : ((x :: l).reverse)[l.length]! = x := by
  simp [List.reverse_cons]

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
theorem next_exit (P : Par) (a : Array Nat) (s : MachineData) (hout : P.Out a [])
    (A L : Nat → Int) (hb : Base P a A L s)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 0) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => ([] : List (Nat × Nat)) = [] ∧ Done P.t P.p P.X P.start P.len P.q P.Y P.R P.ra st)
      ⟨s, sortindirectProg.toExecutable.addrOf 330⟩ := by
  obtain ⟨vs, l0, l1, l2, hsav, hrsp, hdf, -, hmem⟩ := hb
  have ha := outer_nil hout
  subst ha
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9]
    decide
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  have hc : (0#32 == BitVec.zero 32) = true := by decide
  simp only [hc, ↓reduceIte]
  obtain ⟨F0, h0⟩ := slot_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := slot_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := slot_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 5) (by omega)
  obtain ⟨Fr', hret⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsav
  sym =>
  kstep 0
  kstep 1
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hret (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨trivial, ?_, ?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, by rw [hr]; exact ret_mem hmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, hr]; bv_omega

set_option maxHeartbeats 2000000 in
theorem next_pop (P : Par) (hok : P.Ok) (a : Array Nat) (s0 nn : Nat) (rest : List (Nat × Nat)) (s : MachineData)
    (hout : P.Out a ((s0, nn) :: rest)) (A L : Nat → Int) (hb : Base P a A L s)
    (hstk : StkOk P.p A L ((s0, nn) :: rest))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (rest.length + 1)) :
    Eventually (step1 sortindirectProg.toExecutable)
      (fun st => st.pc = sortindirectProg.toExecutable.addrOf 244 ∧ AtPop P a s0 nn rest st.data)
      ⟨s, sortindirectProg.toExecutable.addrOf 330⟩ := by
  have hb' := hb
  obtain ⟨vs, l0, l1, l2, hsav, hrsp, hdf, hr12, hmem⟩ := hb'
  have hob := outer_bounds hout
  have hlen : ((s0, nn) :: rest).length ≤ 30 := by
    refine Deep.length_lt hok.2.1 hob.2.2.2.2.2.2 ?_
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hob.2.2.1
    · exact (hob.2.2.2.2.2.1 p hp).1
  simp only [List.length_cons] at hlen
  generalize hr : P.t.regs.rsp.toBitVec = r at hmem hrsp
  sym => kstep 1; tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 (rest.length + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr9,
      BitVec.and_self]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  have hc : (BitVec.ofNat 32 (rest.length + 1) == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.zero, Nat.zero_mod, BitVec.toNat_ofNat] at this
    simp at this
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  simp only [address_size]
  rw [lea_dec s.regs.r9 rest.length _ (by decide) hr9 (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i w
  have hw : w = BitVec.ofNat 64 rest.length := by
    simp (config := { zetaDelta := true }) [Nat.mod_eq_of_lt (show rest.length < 2 ^ 64 by omega)]
  clear_value w
  subst hw
  rw [sext_ofNat _ (by omega)]
  sym => kstep 1; kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  have h16 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofNat 64 rest.length).toNat).toNat).toNat).toNat <<< 4 =
      BitVec.ofNat 64 (16 * rest.length) := by
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [h16]
  obtain ⟨FL, hL⟩ := stk_len_load hmem (k := rest.length) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hL (by
      simp (config := { zetaDelta := true })
      rw [hrsp, Nat.mod_eq_of_lt (by omega)]
      generalize BitVec.ofNat 64 (16 * rest.length) = z
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  have hL0 : L rest.length = (nn : Int) := by
    have := (hstk rest.length (by simp)).2
    rw [this, rev_top]
  refine .done _ ⟨rfl, hout, A, L, ⟨vs, l0, l1, l2, hsav, ?_, hdf, hr12, by rw [hr]; exact hmem⟩, hstk, rfl, ?_, ?_⟩
  · simp only; rw [hrsp, hr]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [← hr9, UInt64.toNat, BitVec.ofNat_toNat]
  · simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, hL0, BitVec.ofInt_natCast]

/-- `NextB`: empty stack returns, otherwise pops into `L407c38`. -/
theorem next_b (P : Par) (hok : P.Ok) : NextB P := by
  intro a stk s ⟨hout, A, L, hb, hstk, hr9⟩
  cases stk with
  | nil =>
    exact eventually_weaken _ _ _ _ (fun st h => Or.inl h) (next_exit P a s hout A L hb hr9)
  | cons e rest =>
    obtain ⟨s0, nn⟩ := e
    exact eventually_weaken _ _ _ _ (fun st h => Or.inr ⟨s0, nn, rest, rfl, h⟩)
      (next_pop P hok a s0 nn rest s hout A L hb hstk (by simpa using hr9))

end Blocks

end Track4.Sp.Fn.Sortindirect
