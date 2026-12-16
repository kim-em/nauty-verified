import Track4.Sp.Fn.T3Targetcell.Segs
import Track4.Shared.Lib.Nauty

/-!
# Helpers for `t3s_targetcell`'s cell-body segments (agent ST3)

Register-map congruences, the address of an `int` cell, `movslq` of a small value.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

theorem st3_ofInt_nat {c : Int} (h : 0 ≤ c) : BitVec.ofInt 64 c = BitVec.ofNat 64 c.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem st3_addr4 (p : BitVec 64) (j : Nat) (hj : j < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((4 : Nat) : Int)) = cellAddr 4 p j := by
  rw [idx_addrK 4 j (by omega), cellAddr]

theorem MapC.st3 {P : TP} {nnt i : Nat} {mx : Int} {best : Nat} {d d' : MachineData}
    (h : MapC P nnt i mx best d) (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rcx = d.regs.rcx)
    (h3 : d'.regs.r8 = d.regs.r8) (h4 : d'.regs.r9 = d.regs.r9) (h5 : d'.regs.r10 = d.regs.r10)
    (h6 : d'.regs.r12 = d.regs.r12) (h7 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r14 = d.regs.r14) (h9 : d'.regs.r15 = d.regs.r15) : MapC P nnt i mx best d' :=
  ⟨h1 ▸ h.rdi, h2 ▸ h.rcx, h3 ▸ h.r8, h4 ▸ h.r9, h5 ▸ h.r10, h6 ▸ h.r12, h7 ▸ h.r13,
    h8 ▸ h.r14, h9 ▸ h.r15⟩

theorem st3_sx_nat {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) =
      BitVec.ofNat 64 x.toNat := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [Track3.Refine.toInt_sx32 (by omega) h1, toInt_ofNat64 (by omega)]; omega

theorem At.st3 {t : MachineData} {P : TP} {s : St} {fr : Nat → Int} {d d' : MachineData}
    (h : At t P s fr d) (hr : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem = d.dmem) : At t P s fr d' :=
  ⟨hr ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm ▸ h.mem, h.fix⟩

theorem MapK.st3 {P : TP} {nnt i : Nat} {mx : Int} {best h hc cnt h' cnt' : Nat}
    {d d' : MachineData}
    (hk : MapK P nnt i mx best h hc cnt d) (h1 : d'.regs.rdi = d.regs.rdi) (h2 : d'.regs.rcx = d.regs.rcx)
    (h3 : d'.regs.r8 = d.regs.r8) (h4 : d'.regs.r9 = d.regs.r9) (h5 : d'.regs.r10 = d.regs.r10)
    (h6 : d'.regs.r12 = d.regs.r12) (h7 : d'.regs.r13 = d.regs.r13)
    (h8 : d'.regs.r14 = d.regs.r14) (h9 : d'.regs.r15 = d.regs.r15)
    (h10 : d'.regs.r11 = d.regs.r11) (h11 : d'.regs.rbx = d.regs.rbx)
    (hs : d'.regs.rsi.toBitVec = BitVec.ofNat 64 h')
    (hb : d'.regs.rbp.toBitVec = BitVec.ofNat 64 cnt') : MapK P nnt i mx best h' hc cnt' d' :=
  ⟨hk.c.st3 h1 h2 h3 h4 h5 h6 h7 h8 h9, h10 ▸ hk.r11, hs, h11 ▸ hk.rbx, hb⟩

/-- `decq` of `t + 1`. -/
theorem st3_dec (t : Nat) : BitVec.ofNat 64 (t + 1) - 1 = BitVec.ofNat 64 t := by
  rw [← ofNat64_add_one]; bv_omega

/-- `decq; jle` on `t + 1`: taken iff `t = 0`. -/
theorem st3_dec_le (t : Nat) (ht : t < 2 ^ 62) :
    ((BitVec.ofNat 64 t).msb != ((BitVec.ofNat 64 t).toInt != (BitVec.ofNat 64 (t + 1)).toInt - 1) ||
      BitVec.ofNat 64 t == BitVec.zero 64) = decide (t = 0) := by
  have e1 : (BitVec.ofNat 64 (t + 1)).toInt = ((t + 1 : Nat) : Int) := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 t).toInt = (t : Int) := toInt_ofNat64 (by omega)
  rw [e1, Track3.Refine.zero_iff64, BitVec.msb_eq_toInt]; simp only [e2]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; rfl
  · have h1 : ¬ ((t : Int) = 0) := by omega
    have h2 : ¬ ((t : Int) < 0) := by omega
    have h3 : ((t + 1 : Nat) : Int) - 1 = (t : Int) := by omega
    rw [h3]
    simp [h1, h2, h, Nat.pos_iff_ne_zero.mp h]

/-- `decq; jg` on `t + 1`: taken iff `0 < t`. -/
theorem st3_dec_g (t : Nat) (ht : t < 2 ^ 62) :
    (!(BitVec.ofNat 64 t == BitVec.zero 64) && ((BitVec.ofNat 64 t).msb ==
      ((BitVec.ofNat 64 t).toInt != (BitVec.ofNat 64 (t + 1)).toInt - 1))) = decide (0 < t) := by
  have e1 : (BitVec.ofNat 64 (t + 1)).toInt = ((t + 1 : Nat) : Int) := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 t).toInt = (t : Int) := toInt_ofNat64 (by omega)
  rw [e1, Track3.Refine.zero_iff64, BitVec.msb_eq_toInt]; simp only [e2]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; rfl
  · have h1 : ¬ ((t : Int) = 0) := by omega
    have h2 : ¬ ((t : Int) < 0) := by omega
    have h3 : ((t + 1 : Nat) : Int) - 1 = (t : Int) := by omega
    rw [h3]
    simp [h1, h2, h, Nat.pos_iff_ne_zero.mp h]

end Track3.SpTargetcell
