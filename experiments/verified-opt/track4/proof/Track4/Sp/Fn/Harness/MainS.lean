import Track4.Sp.Fn.Harness.MainQ

/-!
# The sparse `main` (chunk 0): the output after `sparsenauty`, first part (idx 159..183)

* `s159_seg` (159..160): `nv_write(2)` (`rsp = sp - 16`).
* `s161_seg` (161..166): `rax = 4 n`, pop the two stack arguments, `rbp = lab + 4 n`.
* `s167_seg` (167..169), `s170_seg` (170..171): the `lab` loop.
* `s172_seg` (172..173): `nv_write(3)`; `s174_seg` (174..178): the `orbits` loop's bounds.
* `s179_seg` (179..181), `s182_seg` (182..183): the `orbits` loop.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)

theorem caddS (k a i : Nat) (h : a + k * i < 2 ^ 64) :
    cellAddr k (BitVec.ofNat 64 a) i = BitVec.ofNat 64 (a + k * i) := by
  unfold cellAddr; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

section SegS
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 159..160: `mov $2,%edi; call nv_write`. -/
theorem s159_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 161 + 51567 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 2 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 161) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 159⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 172..173: `mov $3,%edi; call nv_write`. -/
theorem s172_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 174 + 51525 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 3 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 174) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 172⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 161..166: `mov 0x18(%rsp),%rax` (`4 n`); `pop %rcx; pop %rsi`;
`lea (%rbx,%rax,1),%rbp`; to `L4012a0`. -/
theorem s161_seg (s : MachineData) (a n : Nat) (b1 b2 : List UInt8) (X : Mem 64 → Prop)
    (ha : a + 4 * n < 2 ^ 63) (hb1 : b1.length = 8) (hb2 : b2.length = 8)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 a)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 24) ((4 * n : Nat) : Int) ⋆
      (Eq (b1.At s.regs.rsp.toBitVec) ⋆ (Eq (b2.At (s.regs.rsp.toBitVec + 8)) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 167 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16 ∧ st.data.df = s.df ∧
        st.data.dmem = s.dmem ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n))
      ⟨s, chunk000.toExecutable.addrOf 161⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 24)) ⋆
      (Eq (b1.At R) ⋆ (Eq (b2.At (R + 8)) ⋆ X)) := by
    unfold cell at hm; exact hm
  have hl1 : s.dmem =⋆ Eq (b1.At R) ⋆ (Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 24)) ⋆
      (Eq (b2.At (R + 8)) ⋆ X)) := sep_swap hl
  have hl2 : s.dmem =⋆ Eq (b2.At (R + 8)) ⋆ (Eq (b1.At R) ⋆
      (Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 24)) ⋆ X)) := sep_eqv (by ac_rfl) hl
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb1
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb2
  kstep 0
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) [hR]; bv_omega
  · simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      hbx, BitVec.setWidth_eq, BitVec.ofNat_toNat, Track4.Sp.toInt_ofNat64 (by omega : 4 * n < 2 ^ 63),
      Int.mul_one, BitVec.ofInt_natCast, show Int64.toInt 0 = 0 from by decide]
    first
      | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 167..169: `L4012a0: movslq (%rbx),%rdi; add $4,%rbx; call nv_write`: `lab[i]`. -/
theorem s167_seg (s : MachineData) (a n i : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 170 + 51540 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (vs i)) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 170) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 167⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp only [hbx]
    first
      | exact caddS 4 a i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vbx _ vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  have hvbx : vbx = BitVec.ofNat 64 (a + 4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [hbx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    first | omega | (simp; omega)
  clear_value vs2 vbx
  subst hvs2 hvbx
  have hF2 : s.dmem =⋆ Eq (b0.At (R - 8)) ⋆ (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X) :=
    hF0
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF2, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 179..181: `L4012d0: movslq (%rbx),%rdi; add $4,%rbx; call nv_write`: `orbits[i]`. -/
theorem s179_seg (s : MachineData) (a n i : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 182 + 51492 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (vs i)) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 182) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 179⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp only [hbx]
    first
      | exact caddS 4 a i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vbx _ vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  have hvbx : vbx = BitVec.ofNat 64 (a + 4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [hbx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    first | omega | (simp; omega)
  clear_value vs2 vbx
  subst hvs2 hvbx
  have hF2 : s.dmem =⋆ Eq (b0.At (R - 8)) ⋆ (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X) :=
    hF0
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF2, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 170..171: `cmp %rbx,%rbp; jne L4012a0`. -/
theorem s170_seg (s : MachineData) (a n i : Nat) (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 172 else
          chunk000.toExecutable.addrOf 167) ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem)
      ⟨s, chunk000.toExecutable.addrOf 170⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hbx, hbp]
    first
      | (rw [cond_z64]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; congr 1; omega)
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hvn : i + 1 = n
  · simp only [hzf, hvn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hvn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 182..183: `cmp %rbp,%rbx; jne L4012d0`. -/
theorem s182_seg (s : MachineData) (a n i : Nat) (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 184 else
          chunk000.toExecutable.addrOf 179) ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem)
      ⟨s, chunk000.toExecutable.addrOf 182⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hbx, hbp]
    first
      | (rw [cond_z64]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; congr 1; omega)
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hvn : i + 1 = n
  · simp only [hzf, hvn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hvn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 174..178: `mov 0x20(%rsp),%rbx` (`orbits`); `mov 0x8(%rsp),%rax` (`4 n`);
`lea (%rbx,%rax,1),%rbp`; to `L4012d0`. -/
theorem s174_seg (s : MachineData) (a n : Nat) (X : Mem 64 → Prop) (ha : a + 4 * n < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 32) (a : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 179 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 a ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n))
      ⟨s, chunk000.toExecutable.addrOf 174⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (a : Int)).At (R + 32)) ⋆
      (Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 8)) ⋆ X) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at (sep_swap hl) (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
    BitVec.setWidth_eq, BitVec.ofNat_toNat, Track4.Sp.toInt_ofNat64 (by omega : 4 * n < 2 ^ 63),
    Int.mul_one, BitVec.ofInt_natCast, show Int64.toInt 0 = 0 from by decide]
  first
    | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)

end SegS
end Track4.Sp.Fn.Harness.Main
