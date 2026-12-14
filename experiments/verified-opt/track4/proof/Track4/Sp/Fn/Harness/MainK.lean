import Track4.Sp.Fn.Harness.MainJ

/-!
# The sparse `main` (chunk 0): the `lab`/`ptn` listing's blocks (idx 101..125)

Ported from the dense `Fn/Harness/MainK.lean` (dense idx 122..146 = sparse idx 101..125; registers
renamed: dense `r14` colour -> `r15`, `r13` ptn -> `r12`, `r15` (`n - 1`) -> `r13`, `esi` colour
counter -> `ecx`, `r12d` (`K`) -> `ebp`, `rbp` -> `r14`).

* `l101_seg` (101..105): `ebp = mx + 1`, `edi = ecx = 0`.
* `l106_seg` (106..108): `eax = 0`, to `L4011cb` (`addrOf 112`).
* `l112_seg` (112..118): vertex `v` listed at `lab[len]`, `ptn[len] = 1` when its colour is `c`.
* `l119_seg` (119..122, 110..111): the next vertex, or the pass's end (`addrOf 123`).
* `l123_seg` (123..125): the next colour, or the listing's end (`addrOf 126`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN

theorem mk_sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem n_toNat {r : UInt64} {x : Nat} (h : r.toBitVec = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    r.toNat = x := by
  rw [← UInt64.toNat_toBitVec, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

section SegL
attribute [local instance] chunk000_layout


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 101..105: `L4011d0: add $1,%ebp; xor %edi,%edi; xor %ecx,%ecx; nop`. -/
theorem l101_seg (s : MachineData) (mx : Nat) (hmx : mx < 2 ^ 31)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 106 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (mx + 1) ∧
        st.data.regs.rdi.toBitVec = 0#64 ∧ st.data.regs.rcx.toBitVec = 0#64 ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r15 = s.regs.r15 ∧
        st.data.regs.r13 = s.regs.r13)
      ⟨s, chunk000.toExecutable.addrOf 101⟩ := by
  sym =>
  kstep 5
  tactic =>
  rename_i v12 _ vdi _ vsi _
  have hv12 : v12 = BitVec.ofNat 32 (mx + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp, sw_ofNat]
    first | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega) | trace_state
  have hvdi : vdi = 0#32 := by simp (config := { zetaDelta := true })
  have hvsi : vsi = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v12 vdi vsi
  subst hv12 hvdi hvsi
  exact .done _ ⟨rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 106..111: `L4011e0: xor %eax,%eax; jmp L4011eb`. -/
theorem l106_seg (s : MachineData) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 112 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧ st.data.regs.rax.toBitVec = 0#64 ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r13 = s.regs.r13)
      ⟨s, chunk000.toExecutable.addrOf 106⟩ := by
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
/-- idx 123..125: `add $1,%ecx; cmp %ebp,%ecx; jne L4011e0`. -/
theorem l123_seg (s : MachineData) (c K : Nat) (hc : c + 1 ≤ K) (hK : K < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 K) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if c + 1 = K then chunk000.toExecutable.addrOf 126 else
          chunk000.toExecutable.addrOf 106) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (c + 1) ∧
        st.data.regs.rdi = s.regs.rdi ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r14 = s.regs.r14 ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r15 = s.regs.r15 ∧
        st.data.regs.r13 = s.regs.r13)
      ⟨s, chunk000.toExecutable.addrOf 123⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i vsi _
  have hvsi : vsi = BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx, sw_ofNat]
    first | rfl | (apply BitVec.eq_of_toNat_eq; simp; omega) | trace_state
  clear_value vsi
  subst hvsi
  sym =>
  kstep 1
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (c + 1 = K) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrbp,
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
/-- idx 112..118: `L4011eb: cmp %ecx,(%r15,%rax,4); jne L401203; movslq %edi,%rdx;
add $1,%edi; mov %eax,(%rbx,%rdx,4); movl $1,0x0(%r12,%rdx,4)`: vertex `v` listed if its
colour is `c`. -/
theorem l112_seg (s : MachineData) (p1 p2 p3 n v c len kv : Nat) (keys lab ptn : Nat → Int)
    (X : Mem 64 → Prop) (hv : v < n) (hn : n ≤ 65536) (hc : c < 2 ^ 31) (hkv : kv < 2 ^ 31)
    (hlen : kv = c → len < n) (hlen' : len < 2 ^ 31) (hkey : keys v = (kv : Int))
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 v) (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 c)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 len)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 p1) (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 p2)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 p3)
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆ (CellsAt 4 (BitVec.ofNat 64 p2) lab n ⋆
      (CellsAt 4 (BitVec.ofNat 64 p3) ptn n ⋆ X))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 119 ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.regs.rax = s.regs.rax ∧ st.data.regs.rcx = s.regs.rcx ∧
        st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (if kv = c then len + 1 else len) ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r13 = s.regs.r13 ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) keys n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p2) (if kv = c then upd lab len (v : Int) else lab) n ⋆
          (CellsAt 4 (BitVec.ofNat 64 p3) (if kv = c then upd ptn len 1 else ptn) n ⋆ X))))
      ⟨s, chunk000.toExecutable.addrOf 112⟩ := by
  obtain ⟨F, hF⟩ := CellsAt.load hm hv
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine mk_sep_at_eq hF ?_
    kaddr
    simp only [hr15, hrax]
    exact c4_addr _ (q := v)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (kv = c) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.toNat_ofNat, hrcx,
      Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, hkey, BitVec.ofInt_natCast,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), BitVec.ofNat_toNat, BitVec.setWidth_eq, sw_ofNat,
      n_toNat hrcx (by omega : c < 2 ^ 64)]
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
    simp only [n_toNat hrdi (by omega : len < 2 ^ 64), sext_small (by omega : len < 2 ^ 31)]
    have hl := hlen hkc
    obtain ⟨F2, hF2⟩ := CellsAt.load (sep_swap hm) hl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine mk_sep_at_eq hF2 ?_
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
      refine mk_sep_at_eq hF3 ?_
      kaddr
      simp only [hr12]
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
        simp only [hr12]
        exact (c4_addr _ (q := len)).symm
      · first | rfl | (simp; done) | trace_state
    clear hB
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, zx_ofNat (by omega), rfl, rfl, rfl, rfl, rfl, rfl,
      sep_eqv (by ac_rfl) hm2⟩
  · simp only [hzf, hkc, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, hrdi, rfl, rfl, rfl, rfl, rfl, rfl, hm⟩


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 119..122 (and 110..111): `L401203: lea 0x1(%rax),%rdx; cmp %r13,%rax; jne L4011e8;
L4011e8: mov %rdx,%rax`: the next vertex, or the end of the colour's pass. -/
theorem l119_seg (s : MachineData) (n v : Nat) (hv : v < n) (hn : n ≤ 65536)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 v)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (n - 1)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if v + 1 = n then chunk000.toExecutable.addrOf 123 else
          chunk000.toExecutable.addrOf 112) ∧ st.data.regs.rsp = s.regs.rsp ∧
        st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        (v + 1 < n → st.data.regs.rax.toBitVec = BitVec.ofNat 64 (v + 1)) ∧
        st.data.regs.rcx = s.regs.rcx ∧ st.data.regs.rdi = s.regs.rdi ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rbx = s.regs.rbx ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.r13 = s.regs.r13)
      ⟨s, chunk000.toExecutable.addrOf 119⟩ := by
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
end Track4.Sp.Fn.Harness.Main
