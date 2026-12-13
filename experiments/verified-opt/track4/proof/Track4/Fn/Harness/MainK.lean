import Track4.Fn.Harness.MainJ

/-!
# `main` (chunk 0): the `lab`/`ptn` listing's blocks (`0x4011d0`..`0x401212`)

* `l122_seg` (122..126): `r12d = mx + 1`, `edi = esi = 0`.
* `l127_seg` (127..132): `eax = 0`, to `L4011eb`.
* `l133_seg` (133..139): vertex `v` listed at `lab[len]`, `ptn[len] = 1` when its colour is `c`.
* `l140_seg` (140..143, 131..132): the next vertex, or the pass's end (`addrOf 144`).
* `l144_seg` (144..146): the next colour, or the listing's end (`addrOf 147`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Fn.Harness.Main
open Track4.Dense Track4.IO Track4.Fn Track4.NautyState Track4.NautyTop
open Track4.Fn.Harness.DN Track4.Fn.Harness.Top Track4.Fn.Harness.Start
open Track4.Fn.Harness.MainDefs Track4.Fn.Harness.MainPure Track4.Fn.Harness.MainBit

section SegL
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 122..126: `L4011d0: add $1,%r12d; xor %edi,%edi; xor %esi,%esi; nop`. -/
theorem l122_seg (s : MachineData) (mx : Nat) (hmx : mx < 2 ^ 31)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 mx) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 127 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (mx + 1) ∧
        st.data.regs.rdi.toBitVec = 0#64 ∧ st.data.regs.rsi.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 122⟩ := by
  sym =>
  kstep 5
  tactic =>
  rename_i v12 _ vdi _ vsi _
  have hv12 : v12 = BitVec.ofNat 32 (mx + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr12, sw_ofNat]
    first | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega) | trace_state
  have hvdi : vdi = 0#32 := by simp (config := { zetaDelta := true })
  have hvsi : vsi = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v12 vdi vsi
  subst hv12 hvdi hvsi
  exact .done _ ⟨rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 127..132: `L4011e0: xor %eax,%eax; jmp L4011eb`. -/
theorem l127_seg (s : MachineData) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 133 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 127⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i vax _
  have hvax : vax = 0#32 := by simp (config := { zetaDelta := true })
  clear_value vax
  subst hvax
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 144..146: `add $1,%esi; cmp %r12d,%esi; jne L4011e0`. -/
theorem l144_seg (s : MachineData) (c K : Nat) (hc : c + 1 ≤ K) (hK : K < 2 ^ 31)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 K) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if c + 1 = K then chunk000.toExecutable.addrOf 147 else
          chunk000.toExecutable.addrOf 127) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (c + 1) ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 144⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vsi _
  have hvsi : vsi = BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, sw_ofNat]
    first | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega) | trace_state
  clear_value vsi
  subst hvsi
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (c + 1 = K) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hr12,
      Nat.mod_eq_of_lt (by omega : K < 2 ^ 64), zx_ofNat (by omega : c + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 64)]
    first
      | (rw [cond_z32]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; rw [h])
      | trace_state
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hkn : c + 1 = K
  · simp only [hzf, hkn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hkn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem c4_addr (p : BitVec 64) (q : Nat) :
    cellAddr 4 p q = p + BitVec.ofNat 64 q * BitVec.ofInt 64 ((4 : Nat) : Int) := by
  rw [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 133..139: `L4011eb: cmp %esi,(%r14,%rax,4); jne L401203; movslq %edi,%rdx;
add $1,%edi; mov %eax,(%rbx,%rdx,4); movl $1,0x0(%r13,%rdx,4)`: vertex `v` listed if its
colour is `c`. -/
theorem l133_seg (s : MachineData) (p1 p2 p3 n v c len kv : Nat) (keys lab ptn : Nat → Int)
    (X : Mem 64 → Prop) (hv : v < n) (hn : n ≤ 65536) (hc : c < 2 ^ 31) (hkv : kv < 2 ^ 31)
    (hlen : kv = c → len < n) (hlen' : len < 2 ^ 31) (hkey : keys v = (kv : Int))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 v) (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 len)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 p1) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 p3)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) lab n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) ptn n ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 140 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rsi = s.regs.rsi ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (if kv = c then len + 1 else len) ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (if kv = c then upd lab len (v : Int) else lab) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p3) (if kv = c then upd ptn len 1 else ptn) n ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 133⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hv
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    simp only [hr14, hrax]
    exact c4_addr _ (q := v)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (kv = c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrsi,
      Track4.ofInt_ofBytes_toBytes 32 4 rfl, hkey, BitVec.ofInt_natCast,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), BitVec.ofNat_toNat, BitVec.setWidth_eq, sw_ofNat,
      n_toNat hrsi (by omega : c < 2 ^ 64)]
    first
      | (rw [cond_z32]
         apply decide_eq_decide.mpr
         constructor
         · intro h; have := congrArg BitVec.toNat h; simp at this; omega
         · intro h; rw [h])
      | trace_state
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hkc : kv = c
  · simp only [hzf, hkc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 2
    tactic =>
    rename_i vdi _
    have hvdi : vdi = BitVec.ofNat 32 (len + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hrdi, sw_ofNat]
      first | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega) | trace_state
    clear_value vdi
    subst hvdi
    simp only [n_toNat hrdi (by omega : len < 2 ^ 64), DN.sext_small (by omega : len < 2 ^ 31)]
    have hl := hlen hkc
    obtain ⟨F2, hF2⟩ := CellsAt.load (sep_swap hm) hl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF2 ?_
      kaddr
      simp only [hrbx]
      exact c4_addr _ (q := len)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm1 : dm1 =⋆ CellsAt 4 (BitVec.ofNat 64 p2) (upd lab len (v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆ (CellsAt 4 (BitVec.ofNat 64 p3) ptn n ⋆ X)) := by
      rw [← hA]
      refine store_cells (sep_swap hm) hl ?_ ?_
      · kaddr
        simp only [hrbx]
        exact (c4_addr _ (q := len)).symm
      · first
          | (rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
             rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega)
          | trace_state
    clear hA
    obtain ⟨F3, hF3⟩ := CellsAt.load₃ hm1 hl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF3 ?_
      kaddr
      simp only [hr13]
      exact c4_addr _ (q := len)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hB : Mem.storeInt dm1 _ 4 _ = dm2
    have hm2 : dm2 =⋆ CellsAt 4 (BitVec.ofNat 64 p3) (upd ptn len 1) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p2) (upd lab len (v : Int)) n ⋆
        (CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆ X)) := by
      rw [← hB]
      refine store_cells (sep_eqv (by ac_rfl) hm1) hl ?_ ?_
      · kaddr
        simp only [hr13]
        exact (c4_addr _ (q := len)).symm
      · first | rfl | (simp; done) | trace_state
    clear hB
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl,
      sep_eqv (by ac_rfl) hm2⟩
  · simp only [hzf, hkc, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, hrdi, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 140..143 (and 131..132): `L401203: lea 0x1(%rax),%rdx; cmp %r15,%rax; jne L4011e8;
L4011e8: mov %rdx,%rax`: the next vertex, or the end of the colour's pass. -/
theorem l140_seg (s : MachineData) (n v : Nat) (hv : v < n) (hn : n ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 v)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (n - 1)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if v + 1 = n then chunk000.toExecutable.addrOf 144 else
          chunk000.toExecutable.addrOf 133) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        (v + 1 < n → st.data.regs.rax.toBitVec = BitVec.ofNat 64 (v + 1)) ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdi = s.regs.rdi ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15)
      ⟨s, chunk000.toExecutable.addrOf 140⟩ := by
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  have hrdx : BitVec.setWidth 64 (s.regs.rax.toBitVec + BitVec.ofInt 64 (Int64.toInt 1)) =
      BitVec.ofNat 64 (v + 1) := by
    rw [hrax, show Int64.toInt 1 = 1 from by decide, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hrdx]
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (v + 1 = n) := by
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
  by_cases hvn : v + 1 = n
  · simp only [hzf, hvn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, fun h => absurd hvn (by omega), rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  · simp only [hzf, hvn, decide_false, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, fun _ => by simp; rw [Nat.mod_eq_of_lt (by omega)], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end SegL
end Track4.Fn.Harness.Main
