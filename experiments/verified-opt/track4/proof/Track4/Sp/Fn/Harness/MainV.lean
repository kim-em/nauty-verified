import Track4.Sp.Fn.Harness.MainQ

/-!
# The sparse `main` (chunk 0): the canonical graph's rows, step1 segments (idx 184..213)

* `r184_seg` (184..186): `nv_write(4)`, `ebp = 0`.
* `r187_seg` (187..188): `rax = canong.d`, to `L4012f8`.
* `r190_seg` (190..191): `nv_write(d[i])`.
* `r192_seg` (192..195): `d[i] = 0` jumps to `L401351`.
* `r196_seg` (196..198): `r12 = 8 i`, `ebx = 0`, to `L401320`.
* `r200_seg` (200..206): `nv_write(e[v[i] + j])`, `rbx = j + 1`.
* `r207_seg` (207..209): `j + 1 < d[i]` jumps back to `L401320`.
* `r211_seg` (211..213): `rbp += 4`; back to `L4012f8` unless `rbp = 4 n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Start Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN
open Track4.Fn.Harness.MainDefs (i32 i64)

/-- A `(base, idx, scale)` address with both registers small naturals. -/
theorem idx_addr2 {r q : UInt64} {p x : Nat} (k : Nat) (hr : r.toBitVec = BitVec.ofNat 64 p)
    (hq : q.toBitVec = BitVec.ofNat 64 x) (hp : p < 2 ^ 62) (hx : x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 q.toNat).toInt * ((k : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (p + k * x) := by
  have h := idx_addr p x k hp hx
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)] at h
  rw [n_toNat hr (by omega), n_toNat hq (by omega)]
  exact h

/-- A `(base, idx, scale)` address, the base just loaded, the index a small register. -/
theorem idx_addrL {q : UInt64} {p x : Nat} (k : Nat) (hq : q.toBitVec = BitVec.ofNat 64 x)
    (hp : p < 2 ^ 62) (hx : x < 2 ^ 62) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 (BitVec.ofNat 64 p).toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 q.toNat).toInt * ((k : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = BitVec.ofNat 64 (p + k * x) := by
  have h := idx_addr p x k hp hx
  rw [BitVec.toNat_ofNat x, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)] at h
  rw [n_toNat hq (by omega)]
  exact h

section SegV
attribute [local instance] chunk000_layout

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 184..186: `mov $4,%edi; xor %ebp,%ebp; call nv_write`. -/
theorem r184_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 187 + 51475 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 4 ∧
        st.data.regs.rbp.toBitVec = 0#64 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 187) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 184⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact hb0
  kstep 0
  tactic =>
  rename_i vs2
  have hvs2 : vs2 = R - 8 := by simp (config := { zetaDelta := true }) [hR]
  clear_value vs2
  subst hvs2
  exact .done _ ⟨rfl, rfl, rfl, rfl, by simp (config := { zetaDelta := true }),
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 187..188: `mov 0xa8(%rsp),%rax` (`canong.d`); `nop`; to `L4012f8` (`addrOf 189`). -/
theorem r187_seg (s : MachineData) (pd : Nat) (X : Mem 64 → Prop) (hpd : pd < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 168) (pd : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 189 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 pd)
      ⟨s, chunk000.toExecutable.addrOf 187⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (pd : Int)).At (R + 168)) ⋆ X := hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat hpd]
  sym =>
  kstep 1
  tactic =>
  first
    | exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | trace_state

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 189..191: `L4012f8: movslq (%rax,%rbp,1),%rdi; call nv_write`: `d[i]`. -/
theorem r189_seg (s : MachineData) (pd n i : Nat) (dv : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hpd : pd + 4 * n ≤ 2 ^ 47)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pd)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆
      (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 192 + 51455 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (dv i)) ∧
        st.data.regs.rbp = s.regs.rbp ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 192) (s.regs.rsp.toBitVec - 8) ⋆
          (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 189⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F1, hF1⟩ := CellsAt.load hm hi
  have hca : cellAddr 4 (BitVec.ofNat 64 pd) i = BitVec.ofNat 64 (pd + 1 * (4 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add, Nat.one_mul]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by
      simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addr2 1 hrax hrbp (by omega) (by omega), hca])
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
  have hF2 : s.dmem =⋆ Eq (b0.At (R - 8)) ⋆ (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ X) :=
    hF0
  first
    | exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF2, hb0⟩ _⟩
    | trace_state

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 192..195: `mov 0xa8(%rsp),%rax; mov (%rax,%rbp,1),%edx; test %edx,%edx;
jle L401351`: an empty row jumps to `L401351`. -/
theorem r192_seg (s : MachineData) (pd n i dg : Nat) (dv : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hpd : pd + 4 * n ≤ 2 ^ 47) (hdg : dv i = (dg : Int)) (hdg2 : dg < 2 ^ 30)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i))
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 168) (pd : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if dg = 0 then chunk000.toExecutable.addrOf 210 else
          chunk000.toExecutable.addrOf 196) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 pd)
      ⟨s, chunk000.toExecutable.addrOf 192⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (pd : Int)).At (R + 168)) ⋆ _ := hm
  obtain ⟨F1, hF1⟩ := CellsAt.load (sep_swap hm) hi
  have hca : cellAddr 4 (BitVec.ofNat 64 pd) i = BitVec.ofNat 64 (pd + 1 * (4 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add, Nat.one_mul]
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
    exact sep_at hF1 (by
      simp (config := { zetaDelta := true }) only [address_size]
      first
        | rw [idx_addrL 1 hrbp (by omega) (by omega), hca]
        | trace_state)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, hdg, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 32 dg := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    congr 1; omega
  clear_value v1; subst hv1
  have hz : (BitVec.ofNat 32 dg == BitVec.zero 32) = decide (dg = 0) := by
    by_cases h0 : dg = 0
    · subst h0; rfl
    · rw [beq_eq_false_iff_ne.mpr]
      · simp [h0]
      · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  have hs : (BitVec.ofNat 32 dg).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hs]
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : dg = 0
  · simp only [h0, decide_true, decide_false, Bool.false_or, Bool.or_false, Bool.true_or,
      Bool.or_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    first
      | exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | trace_state
  · simp only [h0, decide_true, decide_false, Bool.false_or, Bool.or_false, Bool.true_or,
      Bool.or_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    first
      | exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | trace_state

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 196..198: `lea (%rbp,%rbp,1),%r12; xor %ebx,%ebx; nop`; to `L401320` (`addrOf 199`). -/
theorem r196_seg (s : MachineData) (i : Nat) (hi : i < 2 ^ 58)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 199 ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12.toBitVec = BitVec.ofNat 64 (8 * i) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 0)
      ⟨s, chunk000.toExecutable.addrOf 196⟩ := by
  sym =>
  kstep 3
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [address_size]
    first
      | (rw [idx_addr2 1 hrbp hrbp (by omega) (by omega)]; congr 1; omega)
      | trace_state
  · first
      | (simp (config := { zetaDelta := true }); done)
      | trace_state

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 199..206: `L401320: mov 0x98(%rsp),%rax; mov (%rax,%r12,1),%rdx; mov 0xb0(%rsp),%rax;
add %rbx,%rdx; add $1,%rbx; movslq (%rax,%rdx,4),%rdi; call nv_write`: `e[v[i] + j]`. -/
theorem r199_seg (s : MachineData) (pv pe n nde i j w : Nat) (vv ev : Nat → Int)
    (X : Mem 64 → Prop) (hi : i < n) (hj : j < 2 ^ 31) (hwj : w + j < nde)
    (hpv : pv + 8 * n ≤ 2 ^ 47) (hpe : pe + 4 * nde ≤ 2 ^ 47) (hvi : vv i = (w : Int))
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (8 * i))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 j)
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 152) (pv : Int) ⋆
      (cell 8 (s.regs.rsp.toBitVec + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
      (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ (Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X))))) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 207 + 51388 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (i32 (ev (w + j))) ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (j + 1) ∧
        st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 207) (s.regs.rsp.toBitVec - 8) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 152) (pv : Int) ⋆
          (cell 8 (s.regs.rsp.toBitVec + 176) (pe : Int) ⋆ (CellsAt 8 (BitVec.ofNat 64 pv) vv n ⋆
          (CellsAt 4 (BitVec.ofNat 64 pe) ev nde ⋆ X))))))
      ⟨s, chunk000.toExecutable.addrOf 199⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  have hl1 : s.dmem =⋆ Eq ((Int.toBytes 8 (pv : Int)).At (R + 152)) ⋆ _ := hm
  have hl2 : s.dmem =⋆ Eq ((Int.toBytes 8 (pe : Int)).At (R + 176)) ⋆ _ := sep_swap hm
  obtain ⟨F1, hF1⟩ := CellsAt.load (pull2 hm) hi
  rw [hvi] at hF1
  have hcv : cellAddr 8 (BitVec.ofNat 64 pv) i = BitVec.ofNat 64 (pv + 1 * (8 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add, Nat.one_mul]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl1 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF1 (by
      simp (config := { zetaDelta := true }) only [address_size]
      first
        | rw [idx_addrL 1 hr12 (by omega) (by omega), hcv]
        | trace_state)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl2 (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ld8_nat (by omega)]
  sym =>
  kstep 2
  tactic =>
  rename_i vdx _ vbx _
  have hvdx : vdx = BitVec.ofNat 64 (w + j) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hvbx : vbx = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value vdx vbx
  subst hvdx hvbx
  obtain ⟨F2, hF2⟩ := CellsAt.load (pull3 hm) hwj
  have hce : cellAddr 4 (BitVec.ofNat 64 pe) (w + j) = BitVec.ofNat 64 (pe + 4 * (w + j)) := by
    simp only [cellAddr, BitVec.ofNat_add]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hF2 (by
      simp (config := { zetaDelta := true }) only [address_size]
      first
        | rw [idx_addr _ _ _ (by omega) (by omega), hce]
        | trace_state)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim (pull4 hm)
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
  first
    | exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩
    | trace_state

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 207..209: `mov 0xa8(%rsp),%rax; cmp %ebx,(%rax,%rbp,1); jg L401320`. -/
theorem r207_seg (s : MachineData) (pd n i dg j : Nat) (dv : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hpd : pd + 4 * n ≤ 2 ^ 47) (hdg : dv i = (dg : Int)) (hdg2 : dg < 2 ^ 30)
    (hj : j + 1 ≤ dg)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i))
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 (j + 1))
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 168) (pd : Int) ⋆
      (CellsAt 4 (BitVec.ofNat 64 pd) dv n ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if j + 1 < dg then chunk000.toExecutable.addrOf 199 else
          chunk000.toExecutable.addrOf 210) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 pd)
      ⟨s, chunk000.toExecutable.addrOf 207⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 (pd : Int)).At (R + 168)) ⋆ _ := hm
  obtain ⟨F1, hF1⟩ := CellsAt.load (sep_swap hm) hi
  have hca : cellAddr 4 (BitVec.ofNat 64 pd) i = BitVec.ofNat 64 (pd + 1 * (4 * i)) := by
    simp only [cellAddr, BitVec.ofNat_add, Nat.one_mul]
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
    exact sep_at hF1 (by
      simp (config := { zetaDelta := true }) only [address_size]
      rw [idx_addrL 1 hrbp (by omega) (by omega), hca])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc st
  have hg : (!st.zf && (st.sf == st.of)) = decide (j + 1 < dg) := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.ofInt_ofBytes_toBytes 32 4 rfl, hdg,
      BitVec.ofInt_natCast, n_toNat hrbx (by omega)]
    rw [cond_g32, toInt32_ofNat (by omega), toInt32_ofNat (by omega)]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hjd : j + 1 < dg
  · simp only [hg, hjd, decide_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hg, hjd, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 210..213: `L401351: add $4,%rbp; cmp %rbp,0x8(%rsp); jne L4012f8`. -/
theorem r210_seg (s : MachineData) (n i : Nat) (X : Mem 64 → Prop) (hi : i < n) (hn : n < 2 ^ 30)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * i))
    (hm : s.dmem =⋆ cell 8 (s.regs.rsp.toBitVec + 8) ((4 * n : Nat) : Int) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = (if i + 1 = n then chunk000.toExecutable.addrOf 214 else
          chunk000.toExecutable.addrOf 189) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rax = s.regs.rax ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * (i + 1)))
      ⟨s, chunk000.toExecutable.addrOf 210⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm
  have hl : s.dmem =⋆ Eq ((Int.toBytes 8 ((4 * n : Nat) : Int)).At (R + 8)) ⋆ X := hm
  sym =>
  kstep 2
  tactic =>
  rename_i vbp _
  have hvbp : vbp = BitVec.ofNat 64 (4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value vbp
  subst hvbp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hl (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vc st
  have hzf : st.zf = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ld8_nat (by omega : 4 * n < 2 ^ 63)]
    rw [ofNat_eqz (by omega) (by omega)]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> omega)
  clear_value st vc
  sym =>
  kstep 1
  tactic =>
  by_cases hin : i + 1 = n
  · simp only [hzf, hin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hzf, hin, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SegV
end Track4.Sp.Fn.Harness.Main
