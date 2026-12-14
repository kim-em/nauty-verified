import Track4.Sp.Fn.Harness.MainL

/-!
# The sparse `main` (chunk 0): the cell-end marking loop's blocks (idx 126..144)

Ported from the dense `Fn/Harness/MainM.lean` (dense idx 148..166 = sparse idx 126..144). The sparse
loop has no `esi = n - 1` load: it compares with `0x1c(%rsp)` (`n - 1`) each pass; its scratch
register is `esi` (dense `edi`); its last compare is `cmp %rax,%r13`.

* `p126_seg` (126..128): `eax = 0`, to `L401203` (`addrOf 131`).
* `p131_seg` (131..138): to `L40121c` (`addrOf 139`) when `i = n - 1` or `lab[i]`, `lab[i+1]` have
  different colours, else to `L401224` (`addrOf 141`).
* `p139_seg` (139..140): `ptn[i] = 0`.
* `p141_seg` (141..144, 129..130): the next position, or the loop's end (`addrOf 145`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

section SegM
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 126..128: `xor %eax,%eax; jmp L401203`. -/
theorem p126_seg (s : MachineData) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 131 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 126⟩ := by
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
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 141..144 (and 129..130): `L401224: lea 0x1(%rax),%rdx; cmp %rax,%r13; jne L401200;
L401200: mov %rdx,%rax`: the next position, or the loop's end (`addrOf 145`). -/
theorem p141_seg (s : MachineData) (n i : Nat) (hi : i < n) (hn : n ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 145 else
          chunk000.toExecutable.addrOf 131) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        (i + 1 < n → st.data.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1)) ∧
        st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 141⟩ := by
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
      BitVec.setWidth_eq, hrax, hr13]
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
/-- idx 139..140: `L40121c: movl $0x0,(%r12,%rax,4)`: position `i` ends a cell. -/
theorem p139_seg (s : MachineData) (p3 n i : Nat) (ptn : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 p3)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p3) ptn n ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 141 ∧ st.data.regs = s.regs ∧
        st.data.df = s.df ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (upd ptn i 0) n ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 139⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr12, hrax]
    exact c4_addr _ (q := i)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hB : Mem.storeInt s.dmem _ 4 _ = dm2
  have hm2 : dm2 =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (upd ptn i 0) n ⋆ X := by
    rw [← hB]
    refine store_cells hm hi ?_ ?_
    · kaddr
      simp only [hr12, hrax]
      exact (c4_addr _ (q := i)).symm
    · first | rfl | (simp; done) | trace_state
  clear hB
  exact .done _ ⟨rfl, rfl, rfl, hm2⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 131..138: `L401203: cmp %eax,0x1c(%rsp); je L40121c; movslq 0x4(%rbx,%rax,4),%rdx;
movslq (%rbx,%rax,4),%rcx; mov (%r15,%rdx,4),%esi; cmp %esi,(%r15,%rcx,4); je L401224`. -/
theorem p131_seg (s : MachineData) (p1 p2 n i : Nat) (key lf : Nat → Nat) (X Y : Mem 64 → Prop)
    (hi : i < n) (hn : n ≤ 65536) (hkey : ∀ v < n, key v < 2 ^ 31) (hlf : ∀ x < n, lf x < n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 p1) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (hl : s.dmem =⋆ cell 4 (s.regs.rsp.toBitVec + 28) ((n - 1 : Nat) : Int) ⋆ Y)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (fun v => (key v : Int)) n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p2) (fun x => (lf x : Int)) n ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n ∨ key (lf i) ≠ key (lf (i + 1)) then
          chunk000.toExecutable.addrOf 139 else chunk000.toExecutable.addrOf 141) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 131⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hl
  have hl' : s.dmem =⋆ Eq ((Int.toBytes 4 ((n - 1 : Nat) : Int)).At (R + 28)) ⋆ Y := by
    unfold cell at hl; exact hl
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hl' (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax, sw_ofNat,
      Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      n_toNat hrax (by omega : i < 2 ^ 64)]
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
    simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      sext_small (by omega : lf (i + 1) < 2 ^ 31)]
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
    simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast,
      sext_small (by omega : lf i < 2 ^ 31)]
    obtain ⟨F3, hF3⟩ := CellsAt.load hm hl1
    obtain ⟨F4, hF4⟩ := CellsAt.load hm hl0
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF3 ?_
      kaddr
      simp only [hr15]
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
      simp only [hr15]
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
        BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl,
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
end Track4.Sp.Fn.Harness.Main
