import Track4.Fn.Harness.MainL

/-!
# `main` (chunk 0): the cell-end marking loop's blocks (`0x401214`..`0x40124a`)

* `p147_seg` (147..152): `esi = n - 1` (`0x2c(%rsp)`), `eax = 0`, to `L401223`.
* `p153_seg` (153..160): to `L40123a` (`addrOf 161`) when `i = n - 1` or `lab[i]`, `lab[i+1]` have
  different colours, else to `L401243` (`addrOf 163`).
* `p161_seg` (161..162): `ptn[i] = 0`.
* `p163_seg` (163..166, 151..152): the next position, or the loop's end (`addrOf 167`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

section SegM
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 147..152: `mov 0x2c(%rsp),%esi; xor %eax,%eax; jmp L401223`. -/
theorem p147_seg (s : MachineData) (n : Nat) (X : Mem 64 → Prop) (hn0 : 0 < n) (hn : n ≤ 65536)
    (hm : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 44) ((n - 1 : Nat) : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 153 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (n - 1) ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 147⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 4 ((n - 1 : Nat) : Int)).At (R + 44)) ⋆ X := by
    unfold cell at hm; exact hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i vax _
  have hvax : vax = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vax
  subst hvax
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  first
    | (show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ((n - 1 : Nat) : Int)))) = _
       rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, zx_ofNat (by omega)])
    | (simp (config := { zetaDelta := true }) only [Track4.ofInt_ofBytes_toBytes 32 4 rfl,
        BitVec.ofInt_natCast, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq]
       first | rw [zx_ofNat (by omega)] | trace_state)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 163..166 (and 151..152): `L401243: lea 0x1(%rax),%rdx; cmp %r15,%rax; jne L401220;
L401220: mov %rdx,%rax`: the next position, or the loop's end (`addrOf 167`). -/
theorem p163_seg (s : MachineData) (n i : Nat) (hi : i < n) (hn : n ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 167 else
          chunk000.toExecutable.addrOf 153) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        (i + 1 < n → st.data.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1)) ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 163⟩ := by
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  have hrdx : BitVec.setWidth 64 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 1)) =
      BitVec.ofNat 64 (i + 1) := by
    rw [hrax, show Int64.toInt 1 = 1 from by decide, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hrdx]
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, hr15]
    first
      | (rw [cond_z64]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; congr 1; omega)
      | trace_state
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hvn : i + 1 = n
  · simp only [hzf, hvn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, fun h => absurd hvn (by omega), rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hvn, decide_false, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, fun _ => by simp; rw [Nat.mod_eq_of_lt (by omega)], rfl, rfl,
      rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 161..162: `L40123a: movl $0x0,0x0(%r13,%rax,4)`: position `i` ends a cell. -/
theorem p161_seg (s : MachineData) (p3 n i : Nat) (ptn : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 p3)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p3) ptn n ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 163 ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (upd ptn i 0) n ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 161⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr13, hrax]
    exact c4_addr _ (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hB : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (upd ptn i 0) n ⋆ X := by
    rw [← hB]
    refine store_cells hm hi ?_ ?_
    · kaddr
      simp only [hr13, hrax]
      exact (c4_addr _ (q := i)).symm
    · first | rfl | (simp; done) | trace_state
  clear hB
  exact .done _ ⟨rfl, rfl, rfl, hm2⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 153..160: `L401223: cmp %eax,%esi; je L40123a; movslq 0x4(%rbx,%rax,4),%rdx;
movslq (%rbx,%rax,4),%rcx; mov (%r14,%rdx,4),%edi; cmp %edi,(%r14,%rcx,4); je L401243`. -/
theorem p153_seg (s : MachineData) (p1 p2 n i : Nat) (key lf : Nat → Nat) (X : Mem 64 → Prop)
    (hi : i < n) (hn : n ≤ 65536) (hkey : ∀ v < n, key v < 2 ^ 31) (hlf : ∀ x < n, lf x < n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (n - 1))
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 p1) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (lf x : Int)) n ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n ∨ key (lf i) ≠ key (lf (i + 1)) then
          chunk000.toExecutable.addrOf 161 else chunk000.toExecutable.addrOf 163) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 153⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrsi,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax, sw_ofNat,
      n_toNat hrsi (by omega : n - 1 < 2 ^ 64), n_toNat hrax (by omega : i < 2 ^ 64)]
    first
      | (rw [cond_z32]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; congr 1; omega)
      | trace_state
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hin : i + 1 = n
  · simp only [hzf, hin, decide_true, ↓reduceIte]
    exact .done _ ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hin, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hi1 : i + 1 < n := by omega
    obtain ⟨F1, hF1⟩ := CellsAt.load (sep_swap hm) hi1
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF1 ?_
      kaddr
      simp only [hrbx, hrax]
      first
        | (rw [cellAddr, show Int64.toInt 4 = 4 from by decide]
           apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega)
        | trace_state
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hl1 := hlf (i + 1) hi1
    have hl0 := hlf i hi
    simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      DN.sext_small (by omega : lf (i + 1) < 2 ^ 31)]
    obtain ⟨F2, hF2⟩ := CellsAt.load (sep_swap hm) hi
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF2 ?_
      kaddr
      simp only [hrbx, hrax]
      first
        | exact c4_addr _ _
        | (rw [cellAddr, show Int64.toInt 0 = 0 from by decide]
           apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega)
        | trace_state
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      DN.sext_small (by omega : lf i < 2 ^ 31)]
    obtain ⟨F3, hF3⟩ := CellsAt.load hm hl1
    obtain ⟨F4, hF4⟩ := CellsAt.load hm hl0
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF3 ?_
      kaddr
      simp only [hr14]
      first
        | exact c4_addr _ _
        | (rw [cellAddr, show Int64.toInt 0 = 0 from by decide]
           apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega)
        | trace_state
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF4 ?_
      kaddr
      simp only [hr14]
      first
        | exact c4_addr _ _
        | (rw [cellAddr, show Int64.toInt 0 = 0 from by decide]
           apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]; omega)
        | trace_state
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i vc2 st2
    have hk1 := hkey _ hl1
    have hk0 := hkey _ hl0
    have hzf2 : st2.zf = decide (key (lf i) = key (lf (i + 1))) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.ofInt_ofBytes_toBytes 32 4 rfl,
        BitVec.ofInt_natCast, sw_ofNat, zx_ofNat (by omega : key (lf (i + 1)) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : key (lf (i + 1)) < 2 ^ 64),
        n_toNat (r := { toBitVec := BitVec.ofNat 64 (key (lf (i + 1))) }) rfl
          (by omega : key (lf (i + 1)) < 2 ^ 64)]
      first
        | (rw [cond_z32]
           apply decide_eq_decide.mpr
           constructor
           · intro h; have := congrArg BitVec.toNat h; simp at this; omega
           · intro h; rw [h])
        | trace_state
    clear_value st2 vc2
    sym =>
    kstep 1
    tactic =>
    by_cases hkk : key (lf i) = key (lf (i + 1))
    · simp only [hzf2, hkk, decide_true, ↓reduceIte]
      exact .done _ ⟨by simp [hin], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hzf2, hkk, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      exact .done _ ⟨by simp [hkk], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SegM
end Track4.Fn.Harness.Main
