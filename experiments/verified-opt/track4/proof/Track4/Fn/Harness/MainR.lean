import Track4.Fn.Harness.MainQ

/-!
# `main` (chunk 0): the statistics written (idx 223..238)

Each `stNNN_seg`: load one `statsblk` member (`movslq` for an `int`, `mov` for a `long`) into
`rdi` and call `nv_write`: `numorbits`, `numgenerators`, `numnodes`, `numbadleaves`,
`maxlevel`, `tctotal`, `canupdates`, `errstatus`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

section SegR
attribute [local instance] chunk000_layout


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 223..224: `movslq 0x5c(%rsp),%rdi; call nv_write` (`numorbits`). -/
theorem st223_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 92)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 225 + 38011 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 225) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 92)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 223⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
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
/-- idx 227..228: `mov 0x68(%rsp),%rdi; call nv_write` (`numnodes`). -/
theorem st227_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 104)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 229 + 37991 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 229) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 104)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 227⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩
  first
    | (simp only [i64, Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 225..226: `movslq 0x60(%rsp),%rdi; call nv_write` (`numgenerators`). -/
theorem st225_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 96)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 227 + 38001 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 227) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 96)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 225⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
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
/-- idx 231..232: `movslq 0x78(%rsp),%rdi; call nv_write` (`maxlevel`). -/
theorem st231_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 120)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 233 + 37971 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 233) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 120)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 231⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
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
/-- idx 237..238: `movslq 0x64(%rsp),%rdi; call nv_write` (`errstatus`). -/
theorem st237_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 100)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 239 + 37935 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 239) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 100)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 237⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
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
/-- idx 229..230: `mov 0x70(%rsp),%rdi; call nv_write` (`numbadleaves`). -/
theorem st229_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 112)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 231 + 37981 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 231) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 112)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 229⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩
  first
    | (simp only [i64, Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 233..234: `mov 0x80(%rsp),%rdi; call nv_write` (`tctotal`). -/
theorem st233_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 128)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 235 + 37958 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 235) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 128)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 233⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩
  first
    | (simp only [i64, Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 235..236: `mov 0x88(%rsp),%rdi; call nv_write` (`canupdates`). -/
theorem st235_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 136)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 237 + 37945 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 237) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 136)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 235⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  refine .done _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩
  first
    | (simp only [i64, Track4.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

end SegR
end Track4.Fn.Harness.Main
