import Track4.Fn.Harness.MainM

/-!
# `main` (chunk 0): the `densenauty` call's setup (idx 167..183)

* `dnA_seg` (167..171): pad the stack, `rdi = g`, `r8 = &options`, `rdx = ptn`, push `canong`.
* `dnB_seg` (172..175): `rsi = lab`, `options.getcanon = 1`, push `n`.
* `dnC_seg` (176..178): `options.defaultptn = 0`, push `m`.
* `dnD_seg` (179..183): `rcx = orbits`, `options.userautomproc`, `options.outfile`,
  `r9 = &stats`, `call densenauty`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit
open Track4.Fn.Harness.Entry

section SegN
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 167..171: `sub $8,%rsp; mov %rbp,%rdi; mov $0x410000,%r8d; mov %r13,%rdx;
push 0x18(%rsp)` (`canong`). -/
theorem dnA_seg (s : MachineData) (p6 : Nat) (X : Mem 64 → Prop) (hp6 : p6 < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 16) (p6 : Int) ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 172 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 16 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.rbp ∧ st.data.regs.rdx = s.regs.r13 ∧
        st.data.regs.r8.toBitVec = optA ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec - 16) (p6 : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 16) (p6 : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 167⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (p6 : Int)).At (R + 16)) ⋆ (Owned 8 (R - 16) ⋆ X) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 4
  tactic =>
  rename_i vsp _
  have hvsp : vsp = R - 8 := by
    simp (config := { zetaDelta := true }) [hR]
  clear_value vsp
  subst hvsp
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hl)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [address_size]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [address_size]; bv_omega)
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 16 := by simp (config := { zetaDelta := true }) [address_size]; bv_omega
  clear_value vs2
  subst hvs2
  rw [ld8_nat hp6, toInt64_ofNat hp6]
  have hm1 := store_at hF0 hb0 rfl (p6 : Int)
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm1⟩


set_option maxRecDepth 100000 in
theorem rip175 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 175).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 60815)) = optR.addr .getcanon := by
  rw [Track4.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip178 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 178).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 60816)) = optR.addr .defaultptn := by
  rw [Track4.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip181 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 181).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 60831)) = optR.addr .userautomproc := by
  rw [Track4.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip182 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 182).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 60804)) = optR.addr .outfile := by
  rw [Track4.IO.rip_addr]; decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 172..175: `mov 0x10(%rsp),%eax` (`n`); `mov %rbx,%rsi`; `movl $1,options.getcanon`;
`push %rax`. -/
theorem dnB_seg (s : MachineData) (n : Nat) (ov : OptF → Int) (X : Mem 64 → Prop) (hn : n < 2 ^ 31)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 16) (n : Int) ⋆ (optR.At ov ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 176 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsi = s.regs.rbx ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec - 8) (n : Int) ⋆
          (cell 4 (s.regs.rsp.toBitVec + 16) (n : Int) ⋆ (optR.At (setF ov .getcanon 1) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 172⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 4 (n : Int)).At (R + 16)) ⋆ (optR.At ov ⋆
      (Owned 8 (R - 8) ⋆ X)) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hz := zx_ofNat (x := n) (by omega)
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, hz]
  have ho := optR.load (sep_swap hl) .getcanon
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at ho (by simp (config := { zetaDelta := true }) only [address_size]; exact rip175.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 1 = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .getcanon 1) ⋆ (Owned 8 (R - 8) ⋆
      (Eq ((Int.toBytes 4 (n : Int)).At (R + 16)) ⋆ X)) := by
    rw [← hA]
    have ho' : s.dmem =⋆ optR.At ov ⋆ (Owned 8 (R - 8) ⋆
        (Eq ((Int.toBytes 4 (n : Int)).At (R + 16)) ⋆ X)) := sep_eqv (by ac_rfl) hl
    exact optR_store' ho' .getcanon (by simp only [address_size]; exact rip175) rfl rfl
  clear hA
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm1)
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
  have hv : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 n).toNat).toNat).toInt = (n : Int) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      toInt64_ofNat (by omega)]
  rw [hv]
  have hm2 := store_at hF0 hb0 rfl (n : Int)
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, by unfold cell; exact sep_eqv (by ac_rfl) hm2⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 176..178: `mov 0x40(%rsp),%eax` (`m`); `movl $0,options.defaultptn`; `push %rax`. -/
theorem dnC_seg (s : MachineData) (M : Nat) (ov : OptF → Int) (X : Mem 64 → Prop) (hM : M < 2 ^ 31)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 64) (M : Int) ⋆ (optR.At ov ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 179 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec - 8) (M : Int) ⋆
          (cell 4 (s.regs.rsp.toBitVec + 64) (M : Int) ⋆ (optR.At (setF ov .defaultptn 0) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 176⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 4 (M : Int)).At (R + 64)) ⋆ (optR.At ov ⋆
      (Owned 8 (R - 8) ⋆ X)) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hz := zx_ofNat (x := M) (by omega)
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, hz]
  have ho := optR.load (sep_swap hl) .defaultptn
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho (by simp (config := { zetaDelta := true }) only [address_size]; exact rip178.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 0 = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .defaultptn 0) ⋆ (Owned 8 (R - 8) ⋆
      (Eq ((Int.toBytes 4 (M : Int)).At (R + 64)) ⋆ X)) := by
    rw [← hA]
    have ho' : s.dmem =⋆ optR.At ov ⋆ (Owned 8 (R - 8) ⋆
        (Eq ((Int.toBytes 4 (M : Int)).At (R + 64)) ⋆ X)) := sep_eqv (by ac_rfl) hl
    exact optR_store' ho' .defaultptn (by simp only [address_size]; exact rip178) rfl rfl
  clear hA
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm1)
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
  have hv : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 M).toNat).toNat).toInt = (M : Int) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      toInt64_ofNat (by omega)]
  rw [hv]
  have hm2 := store_at hF0 hb0 rfl (M : Int)
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [hR], rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, by unfold cell; exact sep_eqv (by ac_rfl) hm2⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 179..183: `mov 0x28(%rsp),%rcx` (`orbits`); `movq $emit_generator,options.userautomproc`;
`movq $dummyfile,options.outfile`; `lea 0x70(%rsp),%r9` (`stats`); `call densenauty`. -/
theorem dnD_seg (s : MachineData) (p4 : Nat) (ov : OptF → Int) (X : Mem 64 → Prop)
    (hp4 : p4 < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 40) (p4 : Int) ⋆ (optR.At ov ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 184 + 33834 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 p4 ∧
        st.data.regs.r9.toBitVec = s.regs.rsp.toBitVec + 112 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 184) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 40) (p4 : Int) ⋆
          (optR.At (setF (setF ov .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 179⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (p4 : Int)).At (R + 40)) ⋆ (optR.At ov ⋆
      (Owned 8 (R - 8) ⋆ X)) := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat hp4]
  have ho := optR.load (sep_swap hl) .userautomproc
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho (by simp (config := { zetaDelta := true }) only [address_size]; exact rip181.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 8 4202464 = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .userautomproc emitGeneratorA) ⋆ (Owned 8 (R - 8) ⋆
      (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 40)) ⋆ X)) := by
    rw [← hA]
    have ho' : s.dmem =⋆ optR.At ov ⋆ (Owned 8 (R - 8) ⋆
        (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 40)) ⋆ X)) := sep_eqv (by ac_rfl) hl
    exact optR_store' ho' .userautomproc (by simp only [address_size]; exact rip181) rfl rfl
  clear hA
  have ho2 := optR.load hm1 .outfile
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho2 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip182.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm1 _ 8 4391264 = dm2
  have hm2 : dm2 =⋆ optR.At (setF (setF ov .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆
      (Owned 8 (R - 8) ⋆ (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 40)) ⋆ X)) := by
    rw [← hA]
    exact optR_store' hm1 .outfile (by simp only [address_size]; exact rip182) rfl (by decide)
  clear hA
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm2)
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
  have hF1 : dm2 =⋆ Eq (b0.At (R - 8)) ⋆ (cell 8 (R + 40) (p4 : Int) ⋆
      (optR.At (setF (setF ov .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)) ⋆ X)) := by
    unfold cell
    rw [sep_comm_l (optR.At (setF (setF ov .userautomproc emitGeneratorA) .outfile (ptr dummyfileA)))
      (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 40))) X] at hF0
    exact hF0
  refine .done _ ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF1, hb0⟩ _⟩
  · rfl
  · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64,
      BitVec.add_zero, hR, BitVec.zero_mul, BitVec.mul_zero, BitVec.ofNat_toNat]
    first | rfl | (simp only [show Int64.toInt 112 = 112 from by decide]; rfl)

end SegN
end Track4.Fn.Harness.Main
