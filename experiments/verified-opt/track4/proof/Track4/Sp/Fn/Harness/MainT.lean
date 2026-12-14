import Track4.Sp.Fn.Harness.MainS

/-!
# The sparse `main` (chunk 0): `nv_write(5)`, the statistics, the epilogue (idx 214..241)

* `s214_seg` (214..215): `nv_write(5)`.
* `stNNN_seg` (216..231): load one `statsblk` member (`movslq` for an `int`, `mov` for a
  `long`) into `rdi` and call `nv_write`: `numorbits`, `numgenerators`, `numnodes`,
  `numbadleaves`, `maxlevel`, `tctotal`, `canupdates`, `errstatus`.
* `epi_seg` (232..241): pop the frame and the callee-saved registers, `rax = 0`, `ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)

section SegT
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 214..215: `mov $5,%edi; call nv_write`. -/
theorem s214_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 216 + 51354 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 5 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 216) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 214⟩ := by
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
/-- idx 216..217: `movslq 0xec(%rsp),%rdi; call nv_write` (`numorbits`). -/
theorem st216_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 236)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 218 + 51341 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 218) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 236)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 216⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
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
/-- idx 218..219: `movslq 0xf0(%rsp),%rdi; call nv_write` (`numgenerators`). -/
theorem st218_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 240)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 220 + 51328 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 220) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 240)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 218⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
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
/-- idx 220..221: `mov 0xf8(%rsp),%rdi; call nv_write` (`numnodes`). -/
theorem st220_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 248)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 222 + 51315 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 222) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 248)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 220⟩ := by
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
    | (simp only [i64, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 222..223: `mov 0x100(%rsp),%rdi; call nv_write` (`numbadleaves`). -/
theorem st222_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 256)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 224 + 51302 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 224) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 256)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 222⟩ := by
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
    | (simp only [i64, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 224..225: `movslq 0x108(%rsp),%rdi; call nv_write` (`maxlevel`). -/
theorem st224_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 264)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 226 + 51289 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 226) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 264)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 224⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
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
/-- idx 226..227: `mov 0x110(%rsp),%rdi; call nv_write` (`tctotal`). -/
theorem st226_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 272)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 228 + 51276 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 228) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 272)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 226⟩ := by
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
    | (simp only [i64, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 228..229: `mov 0x118(%rsp),%rdi; call nv_write` (`canupdates`). -/
theorem st228_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 280)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 230 + 51263 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i64 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 230) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 8 v).At (s.regs.rsp.toBitVec + 280)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 228⟩ := by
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
    | (simp only [i64, Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]; done)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 230..231: `movslq 0xf4(%rsp),%rdi; call nv_write` (`errstatus`). -/
theorem st230_seg (s : MachineData) (v : Int) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 244)) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 232 + 51250 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 v) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 232) (s.regs.rsp.toBitVec - 8) ⋆
          (Eq ((Int.toBytes 4 v).At (s.regs.rsp.toBitVec + 244)) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 230⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hm (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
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
/-- idx 232..241: `L4013ce: add $0x148,%rsp; xor %eax,%eax`; pop the six callee-saved
registers; `ret`. -/
theorem epi_seg (s t0 : MachineData) (ra : Int64) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Saved (s.regs.rsp.toBitVec + 376) t0 ⋆ (RetCell ra (s.regs.rsp.toBitVec + 376) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 384 ∧
        st.data.df = s.df ∧ SysV.SavedRegs t0 st.data ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax.toBitVec = 0#64)
      ⟨s, chunk000.toExecutable.addrOf 232⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have h1 := hm
  unfold Saved cell at h1
  obtain ⟨F1, hF1⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.rbx.toBitVec.toInt).At (R + 376 - 48)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F2, hF2⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.rbp.toBitVec.toInt).At (R + 376 - 40)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F3, hF3⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r12.toBitVec.toInt).At (R + 376 - 32)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F4, hF4⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r13.toBitVec.toInt).At (R + 376 - 24)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F5, hF5⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r14.toBitVec.toInt).At (R + 376 - 16)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F6, hF6⟩ : ∃ F, s.dmem =⋆ Eq ((Int.toBytes 8 t0.regs.r15.toBitVec.toInt).At (R + 376 - 8)) ⋆ F :=
    ⟨_, by ecancel⟩
  obtain ⟨F7, hF7⟩ : ∃ F, s.dmem =⋆ RetCell ra (R + 376) ⋆ F := ⟨_, sep_swap hm⟩
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq hF1 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [hR]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  refine .done _ ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) only [hR]; bv_omega
  · simp (config := { zetaDelta := true })


end SegT
end Track4.Sp.Fn.Harness.Main
