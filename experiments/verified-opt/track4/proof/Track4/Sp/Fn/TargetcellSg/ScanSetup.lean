import Track4.Sp.Fn.TargetcellSg.AllocPh

/-!
# `targetcell_sg`: the cell scan's setup (chunk 52 indices 109–121)

`L409791`: `r8 = work1` (`START`), `rbp = work2` (`nntcell`), `r14d = 0` (`nnt`), `esi = 0`
(`i`), `r15 = work1 + 4 (n / 2)` (`SIZE`); `test %ebx; jg L4097d0` is taken since `0 < n`, so the
`jmp L4099f0` at index 122 is not reached.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq')

section
attribute [local instance] chunk052_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem p109 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) (hx : XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s)
    (hn0 : 0 < n) (hn : n < 2 ^ 30) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = A 130 ∧
      st.data.dmem = s.dmem ∧ st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.r8.toBitVec = BitVec.ofInt 64 (b .work1) ∧
      st.data.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2) ∧
      st.data.regs.r14.toBitVec.setWidth 32 = 0#32 ∧
      st.data.regs.rsi.toBitVec.setWidth 32 = 0#32 ∧
      st.data.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2)))
      ⟨s, A 109⟩ := by
  have hmF := hx.mem
  unfold SnOpen at hmF
  rw [frame_sn] at hmF
  have hl1 := nausparseR.load hmF .work1
  have hl2 := nausparseR.load hmF .work2
  rw [show nausparseR.width .work1 = 8 from rfl] at hl1
  rw [show nausparseR.width .work2 = 8 from rfl] at hl2
  sym =>
  kstep 1
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl1 ?_
    simp only [tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z14 _ zsi _
  have e14 : z14 = 0#32 := by simp (config := { zetaDelta := true })
  have esi : zsi = 0#32 := by simp (config := { zetaDelta := true })
  clear_value z14 zsi; subst e14 esi
  have hb32 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 n := by
    rw [ofNat32_toNat', hx.rbx]
  have hbn : s.regs.rbx.toNat % 4294967296 = n % 4294967296 := by
    have := congrArg BitVec.toNat hb32; simpa using this
  simp only [hb32]
  have hn32 : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat).toNat
      = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have ec : cnt = 31 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst ec
  simp only [hn32, show (31 == 0) = false from rfl, show (31 == 1) = false from rfl,
    Bool.false_eq_true, ite_false, Nat.reduceLT, ite_true]
  have hsh : (BitVec.ofNat 32 n).ushiftRight 31 = 0#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; all_goals omega
  simp only [hsh]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hl2 ?_
    simp only [tc_ripS]
    decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i va _
  have eva : va = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [hb32, BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  clear_value va; subst eva
  sym =>
  kstep 1
  tactic =>
  rename_i cnt2
  have ec2 : cnt2 = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt2; subst ec2
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have hsar : (BitVec.ofNat 32 n).sshiftRight 1 = BitVec.ofNat 32 (n / 2) := by
    rw [BitVec.sshiftRight_eq_of_msb_false hmsb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    all_goals omega
  simp only [hn32, show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, hsar]
  sym =>
  kstep 1
  tactic =>
  rename_i ar
  have ear : BitVec.signExtend 64 (BitVec.setWidth 32 ar) = BitVec.ofNat 64 (n / 2) := by
    simp (config := { zetaDelta := true }) only [BitVec.setWidth_setWidth_of_le,
      BitVec.setWidth_eq]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64
          ((BitVec.ofNat 64 ((BitVec.setWidth 64 (BitVec.ofNat 32 (n / 2))).toNat >>> 0)).toNat >>> 0))
        = BitVec.ofNat 32 (n / 2) by
      apply BitVec.eq_of_toNat_eq; simp; all_goals omega]
    exact Track4.Fn.signExtend_ofNat32 (by omega)
  simp only [ear]
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, hb32]
    all_goals (apply BitVec.eq_of_toNat_eq; simp; try omega)
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  simp only [hz, hmsb]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.not_false, Bool.and_true, Bool.true_and, beq_self_eq_true, ite_True'']
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ofInt_ofBytes_toBytes 64 8 rfl _,
    ofInt_ofBytes_toBytes 64 8 rfl _, rfl, rfl, ?_⟩
  simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
    ofInt_ofBytes_toBytes 64 8 rfl, toInt64N (show n / 2 < 2 ^ 63 by omega)]
  rw [show ((n / 2 : Nat) : Int) * ((4 : Nat) : Int) = ((4 * (n / 2) : Nat) : Int) by push_cast; omega,
    BitVec.ofInt_natCast, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero]

end

end Track4.Sp.Fn.TargetcellSg
