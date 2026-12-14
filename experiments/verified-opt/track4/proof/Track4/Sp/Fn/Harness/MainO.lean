import Track4.Sp.Fn.Harness.MainN
import Track4.Sp.Fn.Harness.SparsenautyFrame

/-!
# The sparse `main` (chunk 0): the `sparsenauty` call's setup (idx 145..158)

* `snA_seg` (145..151): pad the stack, `rsi = lab`, `r8 = &options`, `rdx = ptn`,
  `options.getcanon = 1`, push `&canong` (`sp + 0x90`).
* `snB_seg` (152..158): `rcx = orbits`, `options.defaultptn = 0`, `options.userautomproc`,
  `r9 = &stats`, `rdi = &sg`, `options.outfile`, `call sparsenauty`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Sp.Fn.Harness.Entry

section SegO
attribute [local instance] chunk000_layout

set_option maxRecDepth 100000 in
theorem rip151 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 151).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 77233)) = optR.addr .getcanon := by
  rw [Track4.Sp.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip154 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 154).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 77233)) = optR.addr .defaultptn := by
  rw [Track4.Sp.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip155 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 155).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 77254)) = optR.addr .userautomproc := by
  rw [Track4.Sp.IO.rip_addr]; decide
set_option maxRecDepth 100000 in
theorem rip158 : BitVec.setWidth 64 (BitVec.ofInt 64 (chunk000.toExecutable.addrOf 158).toInt +
    BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 77214)) = optR.addr .outfile := by
  rw [Track4.Sp.IO.rip_addr]; decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 145..151: `sub $8,%rsp; mov %rbx,%rsi; mov $0x414000,%r8d; mov %r12,%rdx;
lea 0x98(%rsp),%rax; movl $1,options.getcanon; push %rax` (`&canong = sp + 0x90`). -/
theorem snA_seg (s : MachineData) (ov : OptF → Int) (X : Mem 64 → Prop)
    (hR47 : s.regs.rsp.toBitVec.toNat + 224 ≤ 2 ^ 47)
    (hm : s.dmem =⋆ optR.At ov ⋆ (Owned 8 (s.regs.rsp.toBitVec - 16) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 152 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 16 ∧ st.data.df = s.df ∧
        st.data.regs.rsi = s.regs.rbx ∧ st.data.regs.rdx = s.regs.r12 ∧
        st.data.regs.r8.toBitVec = optA ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ cell 8 (s.regs.rsp.toBitVec - 16) (ptr (s.regs.rsp.toBitVec + 144)) ⋆
          (optR.At (setF ov .getcanon 1) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 145⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm hR47 ⊢
  sym =>
  kstep 5
  tactic =>
  rename_i vsp _
  have hvsp : vsp = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vsp
  subst hvsp
  have ho := optR.load hm .getcanon
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho (by simp (config := { zetaDelta := true }) only [address_size]; exact rip151.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 1 = dm1
  have hm1 : dm1 =⋆ optR.At (setF ov .getcanon 1) ⋆ (Owned 8 (R - 16) ⋆ X) := by
    rw [← hA]
    exact optR_store' hm .getcanon (by simp only [address_size]; exact rip151) rfl rfl
  clear hA
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [address_size]; bv_omega)
  case h_len => exact hb0
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hn0 := hA2 ▸ store_at hF0 hb0 (by simp (config := { zetaDelta := true }) [address_size]; bv_omega) _
  have hn1 : dm2 =⋆ cell 8 (R - 16) (ptr (R + 144)) ⋆ _ := cell_rw hn0 (by
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, BitVec.ofNat_toNat, ptr,
      show Int64.toInt 152 = 152 from by decide]
    first
      | (rw [BitVec.toInt_eq_toNat_of_lt (by bv_omega)]; congr 1; bv_omega)
      | (rw [BitVec.toInt_eq_toNat_of_lt (by bv_omega)]; simp; bv_omega)
      | trace_state)
  clear hA2
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }) [address_size]; bv_omega, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn1⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 152..158: `mov 0x30(%rsp),%rcx` (`orbits`); `movl $0,options.defaultptn`;
`movq $emit_generator,options.userautomproc`; `lea 0xf0(%rsp),%r9` (`stats`);
`lea 0x50(%rsp),%rdi` (`sg`); `movq $dummyfile,options.outfile`; `call sparsenauty`. -/
theorem snB_seg (s : MachineData) (p4 : Nat) (ov : OptF → Int) (X : Mem 64 → Prop)
    (hp4 : p4 < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 48) (p4 : Int) ⋆ (optR.At ov ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 159 + 49913 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 p4 ∧
        st.data.regs.r9.toBitVec = s.regs.rsp.toBitVec + 240 ∧
        st.data.regs.rdi.toBitVec = s.regs.rsp.toBitVec + 80 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 159) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 48) (p4 : Int) ⋆
          (optR.At (setF (setF (setF ov .defaultptn 0) .userautomproc emitGeneratorA) .outfile
            (ptr dummyfileA)) ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 152⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (p4 : Int)).At (R + 48)) ⋆ (optR.At ov ⋆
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
  have ho := optR.load (sep_swap hl) .defaultptn
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho (by simp (config := { zetaDelta := true }) only [address_size]; exact rip154.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 0 = dm0
  have hm0 : dm0 =⋆ optR.At (setF ov .defaultptn 0) ⋆ (Owned 8 (R - 8) ⋆
      (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 48)) ⋆ X)) := by
    rw [← hA]
    have ho' : s.dmem =⋆ optR.At ov ⋆ (Owned 8 (R - 8) ⋆
        (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 48)) ⋆ X)) := sep_eqv (by ac_rfl) hl
    exact optR_store' ho' .defaultptn (by simp only [address_size]; exact rip154) rfl rfl
  clear hA
  have ho1 := optR.load hm0 .userautomproc
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho1 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip155.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm0 _ 8 4202544 = dm1
  have hm1 : dm1 =⋆ optR.At (setF (setF ov .defaultptn 0) .userautomproc emitGeneratorA) ⋆
      (Owned 8 (R - 8) ⋆ (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 48)) ⋆ X)) := by
    rw [← hA]
    exact optR_store' hm0 .userautomproc (by simp only [address_size]; exact rip155) rfl rfl
  clear hA
  have ho2 := optR.load hm1 .outfile
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at ho2 (by simp (config := { zetaDelta := true }) only [address_size]; exact rip158.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt dm1 _ 8 4407680 = dm2
  have hm2 : dm2 =⋆ optR.At (setF (setF (setF ov .defaultptn 0) .userautomproc emitGeneratorA)
      .outfile (ptr dummyfileA)) ⋆
      (Owned 8 (R - 8) ⋆ (Eq ((Int.toBytes 8 (p4 : Int)).At (R + 48)) ⋆ X)) := by
    rw [← hA]
    exact optR_store' hm1 .outfile (by simp only [address_size]; exact rip158) rfl (by decide)
  clear hA
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (sep_swap hm2)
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
  have hF1 : dm2 =⋆ Eq (b0.At (R - 8)) ⋆ (cell 8 (R + 48) (p4 : Int) ⋆
      (optR.At (setF (setF (setF ov .defaultptn 0) .userautomproc emitGeneratorA) .outfile
        (ptr dummyfileA)) ⋆ X)) :=
    sep_mono (fun _ h => h) (fun _ h => sep_swap h) hF0
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, store_at hF1 hb0 (by simp (config := { zetaDelta := true })) _⟩
  · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64,
      BitVec.add_zero, hR, BitVec.zero_mul, BitVec.mul_zero, BitVec.ofNat_toNat]
    first | rfl | (simp only [show Int64.toInt 240 = 240 from by decide]; rfl) | trace_state
  · simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_zero64,
      BitVec.add_zero, hR, BitVec.zero_mul, BitVec.mul_zero, BitVec.ofNat_toNat]
    first | rfl | (simp only [show Int64.toInt 80 = 80 from by decide]; rfl) | trace_state

end SegO
end Track4.Sp.Fn.Harness.Main
