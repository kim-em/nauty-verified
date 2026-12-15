import Track4.Fn.Harness.MainP

/-!
# `main` (chunk 0): the output after `densenauty`, second part (idx 202..222)

* `w202_seg` (202..205), `w206_seg` (206..207): the `orbits` loop.
* `w208_seg` (208..209): `nv_write(4)`.
* `w215_seg` (215..218), `w219_seg` (219..220): the `canong` loop (8-byte words).
* `w221_seg` (221..222): `nv_write(5)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

section SegQ
attribute [local instance] chunk000_layout


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 208..209: `mov $4,%edi; call nv_write`. -/
theorem w208_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 210 + 38069 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 4 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 210) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 208⟩ := by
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
/-- idx 221..222: `mov $5,%edi; call nv_write`. -/
theorem w221_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 223 + 38021 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 5 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 223) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 221⟩ := by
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
/-- idx 202..205: `L4012f0: movslq (%rbx),%rdi; add $4,%rbx; call nv_write`: `orbits[i]`. -/
theorem w202_seg (s : MachineData) (a n i : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 206 + 38084 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (vs i)) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 206) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 4 (BitVec.ofNat 64 a) vs n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 202⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp only [hbx]
    first
      | exact cadd 4 a i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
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
/-- idx 206..207: `cmp %rbx,%rbp; jne L4012f0`. -/
theorem w206_seg (s : MachineData) (a n i : Nat) (hi : i < n) (ha : a + 4 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 4 * (i + 1)))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 4 * n)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 208 else
          chunk000.toExecutable.addrOf 202) ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem)
      ⟨s, chunk000.toExecutable.addrOf 206⟩ := by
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
/-- idx 215..218: `L401320: mov (%rbx),%rdi; add $8,%rbx; call nv_write`: `canong` word `i`. -/
theorem w215_seg (s : MachineData) (a n i : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (ha : a + 8 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * i))
    (hm : s.dmem =⋆ CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 219 + 38036 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 (vs i)) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * (i + 1)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 219) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 215⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    kaddr
    simp only [hbx]
    first
      | exact cadd 8 a i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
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
  have hvbx : vbx = BitVec.ofNat 64 (a + 8 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [hbx]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    first | omega | (simp; omega)
  clear_value vs2 vbx
  subst hvs2 hvbx
  have hF2 : s.dmem =⋆ Eq (b0.At (R - 8)) ⋆ (CellsAt 8 (BitVec.ofNat 64 a) vs n ⋆ X) :=
    hF0
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF2, hb0⟩ _⟩
  simp only [i64, Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]




set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 219..220: `cmp %rbx,%rbp; jne L401320`. -/
theorem w219_seg (s : MachineData) (a n i : Nat) (hi : i < n) (ha : a + 8 * n < 2 ^ 63)
    (hbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (a + 8 * (i + 1)))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (a + 8 * n)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 221 else
          chunk000.toExecutable.addrOf 215) ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem)
      ⟨s, chunk000.toExecutable.addrOf 219⟩ := by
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

end SegQ
end Track4.Fn.Harness.Main
