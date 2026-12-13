import Track4.Sp.Fn.Sortindirect.Next

/-!
# `sortindirect`: `L407c38` (load the top entry's address into `r13`, `r9d = top - 1`, dispatch
on `nn > 10`)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Sortindirect

open Track4 Track4.Fn Track4.Sparse Track4.SparseDispatch Track4.Sp.Fn.SortStmt
open Track4.Sp.Fn.SortFrame Track4.Sp.Fn.SortMath
open Hex.GraphIso.Nauty.Sparse.Sort

theorem rev_lt {α : Type} [Inhabited α] (x : α) (l : List α) (i : Nat) (hi : i < l.length) :
    ((x :: l).reverse)[i]! = l.reverse[i]! := by
  simp only [List.reverse_cons]
  rw [getElem!_pos (l.reverse ++ [x]) i (by simp; omega), getElem!_pos l.reverse i (by simp; omega)]
  exact List.getElem_append_left (by simp; omega)
theorem stk_tail {p : BitVec 64} {A L : Nat → Int} {x : Nat × Nat} {l : List (Nat × Nat)}
    (h : StkOk p A L (x :: l)) : StkOk p A L l := by
  intro i hi
  have := h i (by simp; omega)
  rwa [rev_lt x l i hi] at this
theorem g10 (nn : Nat) (h : nn < 2 ^ 31) :
    (!BitVec.ofNat 32 nn - 10#32 == BitVec.zero 32 &&
            (BitVec.ofNat 32 nn - 10#32).msb ==
              ((BitVec.ofNat 32 nn - 10#32).toInt != (BitVec.ofNat 32 nn).toInt - 10)) = decide (10 < nn) := by
  have hg := Track4.cond_g32 (BitVec.ofNat 32 nn) 10#32
  rw [show (10#32).toInt = 10 from rfl, Track4.Search.Othernode.toInt32_ofNat h] at hg
  rw [Track4.Search.Othernode.toInt32_ofNat h, hg]; simp; omega

section Blocks
variable [WellFormedLayout sortindirectProg]

set_option maxHeartbeats 2000000 in
/-- `PopB`. -/
theorem pop_b (P : Par) (hok : P.Ok) : PopB P := by
  intro a s0 nn rest s ⟨hout, A, L, hb, hstk, hrax, hr14, hr15⟩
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
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  sym => kstep 0; tactic =>
  simp only [ite_False', ite_True']
  sym => kstep 0; tactic =>
  have h16 : s.regs.rax.toBitVec <<< 4 = BitVec.ofNat 64 (16 * rest.length) := by
    rw [hrax]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [h16]
  sym => kstep 1; tactic =>
  simp only [address_size]
  rw [lea_dec s.regs.r14 rest.length _ (by decide) hr14 (by omega)]
  obtain ⟨FA, hA⟩ := stk_addr_load hmem (k := rest.length) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hA (by
      simp (config := { zetaDelta := true })
      rw [hrsp, Nat.mod_eq_of_lt (by omega)]
      generalize BitVec.ofNat 64 (16 * rest.length) = z
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = BitVec.ofNat 32 nn - 10#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr15]
  clear_value v
  subst hv
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat, hr15]
  have hnn : nn < 2 ^ 31 := by have := hok.2.1; omega
  rw [g10 nn hnn]
  have hA0 : BitVec.ofInt 64 (A rest.length) = P.p + BitVec.ofNat 64 (4 * s0) := by
    have := (hstk rest.length (by simp)).1
    rwa [rev_top] at this
  have hpost : ∀ st : MachineData, st.regs.rsp = s.regs.rsp → st.df = s.df → st.regs.r12 = s.regs.r12 →
      st.dmem = s.dmem → st.regs.r13.toBitVec = BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (A rest.length))) →
      st.regs.r15 = s.regs.r15 → st.regs.r14 = s.regs.r14 →
      st.regs.r9.toBitVec = BitVec.ofNat 64 rest.length → AtDisp P a s0 nn rest st := by
    intro st e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨hout, A, L, ⟨vs, l0, l1, l2, hsav, ?_, ?_, ?_, ?_⟩, stk_tail hstk, hA0, ?_, ?_, ?_, ?_⟩
    · rw [e1, hrsp, hr]
    · rw [e2, hdf]
    · rw [e3, hr12]
    · rw [e4, hr]; exact hmem
    · rw [e5, Track4.ofInt_ofBytes_toBytes 64 8 rfl, hA0]
    · rw [e6, hr15]
    · rw [e8]; apply BitVec.eq_of_toNat_eq; simp
    · rw [e7, hr14]
  by_cases hn : 10 < nn
  · simp only [hn, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hpost _ rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hpost _ rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩

end Blocks

end Track4.Sp.Fn.Sortindirect
