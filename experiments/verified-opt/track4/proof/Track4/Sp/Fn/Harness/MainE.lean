import Track4.Sp.Fn.Harness.MainB
import Track4.Sp.Fn.T3NvReadE.Spec
import Track4.Fn.KStep

/-!
# The sparse `main` (chunk 0): the colour loop's blocks (`L401090`, idx 37..44)

* `rdcall`: a call of `nv_read()` at the end of a step1 segment, in the process.
* `rdcall_e`: the edge loop's call of `t3s_nv_read_e` (0x40eb80), in the process: `m + 1`
  readings of the numbers `xs`, `e[k..k+m)` filled, the loop counter slot at `k + m`.
* `rd37_seg` (37..38): the loop's `call nv_read`, return address `addrOf 39`.
* `col_body` (39..44): `cmp %eax,%ebp; mov %eax,(%r14); cmovl %eax,%ebp; add $4,%r14;
  cmp %r14,0x8(%rsp); jne L401090`: colour `x` stored, `ebp = max ebp x`, `r14 += 4`; to
  `addrOf 45` after the last colour, else back to `addrOf 37`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Main
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.Sp.Fn.Harness.Top Track4.Sp.Fn.Harness.SN Track4.Sp.Fn.Harness.Start

/-- A call of `nv_read()` at the end of a step1 segment, in the process: it reads `x`. -/
theorem rdcall {P : Proc → Prop} {os : OS} {init : MachineState} {ret target : Int64}
    {S : BitVec 64} (x : Int) (xs : List Int) (I : List UInt8) (F : Mem 64 → Prop)
    (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (htgt : target = Int64.ofInt 0x40dac0) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hll : LinesLeft (x :: xs) I)
    (hseg : Eventually (step1 sparseImage.exe) (fun st => st.pc = target ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧ Q st.data ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (InState os.stdin I ⋆ F))) init)
    (hk : ∀ d s (os' : OS) (I' : List UInt8), Q d → SavedRegs d s → s.regs.rsp.toBitVec = S →
      s.df = false → s.regs.rax.toBitVec = BitVec.ofInt 64 x → os'.out = os.out →
      LinesLeft xs I' → (s.dmem =⋆ Owned 8 (S - 8) ⋆ (InState os'.stdin I' ⋆ F)) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, hq, hm⟩ htt
  simp only at hpc hrsp hdf hq hm htt ⊢
  subst hpc
  rw [htgt]
  obtain ⟨hra, hll'⟩ := readsAs_lines hll hx1 hx2
  refine ProcSpec.call (ProcSpec.tt (Track3.SpNvRead.t3s_nv_read_spec I _ x F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, hra⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hrsp, reserve0, emp_sep]; exact hm
  rintro os' s ⟨⟨hout, ⟨hrsp', hdf', hsav, hm'⟩, hrax, -, -⟩, htt'⟩
  rw [hrsp, reserve0, emp_sep] at hm'
  exact hk d s os' _ hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hrax hout hll' hm' htt'

open Track3.SpNvReadE (EFr fillE ReadsN linesLeft_readsN) in
/-- The edge loop's call of `t3s_nv_read_e` (0x40eb80) at the end of a step1 segment, in the
process, at iteration `k` of `nde` with the numbers `xs` (the loop's `nde - k` remaining ones)
then `zs` left in the input: for some `m` with `k + (m + 1) ≤ nde`, it read `xs[0..m]`, stored
`xs[0..m)` in `e[k..k+m)`, set the slot to `k + m` and returned `xs[m]`. -/
theorem rdcall_e {P : Proc → Prop} {os : OS} {init : MachineState} {ret : Int64}
    {S : BitVec 64} (xs zs : List Int) (I : List UInt8) (pe nde k : Nat) (ev : Nat → Int)
    (F : Mem 64 → Prop) (Q : MachineData → Prop) (hS : S.toNat % 16 = 0) (ht : TT init.data)
    (hb : ∀ y ∈ xs, -2 ^ 63 ≤ y ∧ y < 2 ^ 63) (hll : LinesLeft (xs ++ zs) I)
    (hxs : xs.length = nde - k) (hk : k < nde) (hnde : nde ≤ 2 ^ 32) (hpe : pe + 4 * nde ≤ 2 ^ 47)
    (hseg : Eventually (step1 sparseImage.exe) (fun st => st.pc = Int64.ofInt 0x40eb80 ∧
      st.data.regs.rsp.toBitVec = S - 8 ∧ st.data.df = false ∧
      st.data.regs.r14.toBitVec = BitVec.ofNat 64 nde ∧ Q st.data ∧
      (st.data.dmem =⋆ RetCell ret (S - 8) ⋆ (InState os.stdin I ⋆ (EFr S pe nde k ev ⋆ F)))) init)
    (hK : ∀ d s (os' : OS) (I' : List UInt8) (m : Nat), Q d → SavedRegs d s →
      s.regs.rsp.toBitVec = S → s.df = false → k + (m + 1) ≤ nde →
      s.regs.rax.toBitVec = BitVec.ofInt 64 (xs.getD m 0) → os'.out = os.out →
      LinesLeft (xs.drop (m + 1) ++ zs) I' →
      (s.dmem =⋆ Owned 8 (S - 8) ⋆ (InState os'.stdin I' ⋆
        (EFr S pe nde (k + m) (fillE ev k (xs.take m)) ⋆ F))) → TT s →
      Eventually (Proc.step sparseImage) P ⟨⟨s, ret⟩, os', none⟩) :
    Eventually (Proc.step sparseImage) P ⟨init, os, none⟩ := by
  refine lift_tt hseg ht ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrsp, hdf, h14, hq, hm⟩ htt
  simp only at hpc hrsp hdf h14 hq hm htt ⊢
  subst hpc
  obtain ⟨J, hJ, -⟩ := linesLeft_readsN xs hll hb
  have hS8 : d.regs.rsp.toBitVec + 8 = S := by rw [hrsp]; exact BitVec.sub_add_cancel _ _
  refine ProcSpec.call (ProcSpec.tt (Track3.SpNvReadE.t3s_nv_read_e_spec I J xs pe nde k ev F ret))
    ⟨⟨⟨?_, hdf, ?_⟩, hJ, hxs, hk, hnde, hpe, h14⟩, htt⟩ ?_
  · show d.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; bv_omega
  · rw [hS8, hrsp, reserve0, emp_sep]; exact hm
  rintro os' s ⟨⟨m, I', hkm, hrd, hout, ⟨hrsp', hdf', hsav, hm'⟩, hrax, -, -⟩, htt'⟩
  rw [hS8, hrsp, reserve0, emp_sep] at hm'
  have hll' : LinesLeft (xs.drop (m + 1) ++ zs) I' := by
    rw [← List.take_append_drop (m + 1) xs, List.append_assoc] at hll
    obtain ⟨L, hL, hLz⟩ := linesLeft_readsN (xs.take (m + 1)) hll
      (fun y hy => hb y (List.mem_of_mem_take hy))
    rw [hrd.det hL]; exact hLz
  exact hK d s os' I' m hq hsav (by rw [hrsp', hrsp]; bv_omega) hdf' hkm hrax hout hll' hm' htt'

/-- Storing into cell `i` of an array, the address and value up to equality. -/
theorem store_cells {m : Mem 64} {k : Nat} {a a' : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {R : Mem 64 → Prop} (h : m =⋆ CellsAt k a vs n ⋆ R) (hi : i < n)
    (ha : a' = cellAddr k a i) {v v' : Int} (hv : v' = v) :
    m.storeInt a' k v' =⋆ CellsAt k a (upd vs i v) n ⋆ R := by
  subst ha hv; exact CellsAt.store h hi _

theorem sep_eqv {m : Mem 64} {P Q : Mem 64 → Prop} (e : P = Q) (h : m =⋆ P) : m =⋆ Q := e ▸ h

theorem sep_swap {m : Mem 64} {A B F : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ F)) :
    m =⋆ B ⋆ (A ⋆ F) := sep_eqv (by ac_rfl) h

theorem toInt32_ofNat {x : Nat} (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega

/-- `cmp %eax,%ebp; cmovl %eax,%ebp` on small naturals: the maximum. -/
theorem cmovl_max {mx x : Nat} (hmx : mx < 2 ^ 31) (hx : x < 2 ^ 31) :
    (if ((BitVec.ofNat 32 mx - BitVec.ofNat 32 x).msb !=
        ((BitVec.ofNat 32 mx - BitVec.ofNat 32 x).toInt !=
          (BitVec.ofNat 32 mx).toInt - (BitVec.ofNat 32 x).toInt)) = true
      then BitVec.ofNat 32 x else BitVec.ofNat 32 mx) = BitVec.ofNat 32 (max mx x) := by
  rw [cond_l32, toInt32_ofNat hmx, toInt32_ofNat hx]
  by_cases h : mx < x
  · have h' : (mx : Int) < (x : Int) := by omega
    simp only [h', decide_true, ↓reduceIte]; rw [Nat.max_eq_right (by omega)]
  · have h' : ¬ (mx : Int) < (x : Int) := by omega
    simp only [h', decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.max_eq_left (by omega)]

theorem i64_0 : Int64.toInt 0 = 0 := by decide

theorem ofNat_add4 (a : Nat) : 4#64 + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 4) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_eqz {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) == BitVec.zero 64) = decide (a = b) := by
  rw [cond_z64]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp [h, this]

theorem ld8_nat {v : Nat} (hv : v < 2 ^ 63) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (v : Int))) = BitVec.ofNat 64 v := by
  rw [Track4.Sp.ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]

section Col
attribute [local instance] chunk000_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- idx 37..38: the colour loop's `call nv_read`. -/
theorem rd37_seg (s : MachineData) (X : Mem 64 → Prop)
    (hm : s.dmem =⋆ Owned 8 (s.regs.rsp.toBitVec - 8) ⋆ X) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => st.pc = chunk000.toExecutable.addrOf 39 + 51755 ∧
        st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8 ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ RetCell (chunk000.toExecutable.addrOf 39) (s.regs.rsp.toBitVec - 8) ⋆ X))
      ⟨s, chunk000.toExecutable.addrOf 37⟩ := by
  obtain ⟨b0, hb0, hF0⟩ := Owned.elim hm
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF0 (by simp (config := { zetaDelta := true }))
  case h_len => exact hb0
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, by simp (config := { zetaDelta := true }), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    Mem.storeInt_sep _ 8 b0 _ _ ⟨hF0, hb0⟩ _⟩

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- idx 39..44: colour `x` stored at `r14`, `ebp = max ebp x`, `r14 += 4`, back to `L401090`
unless `r14` reached `colour + 4 n` (`0x8(%rsp)`). -/
theorem col_body (s : MachineData) (p1 n i mx x : Nat) (vs : Nat → Int) (X : Mem 64 → Prop)
    (hi : i < n) (hn : n ≤ 65536) (hp1 : p1 + 4 * n ≤ 2 ^ 47) (hmx : mx < 2 ^ 31) (hx : x < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 mx)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 (p1 + 4 * i))
    (hm : s.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) vs n ⋆
      (cell 8 (s.regs.rsp.toBitVec + 8) ((p1 + 4 * n : Nat) : Int) ⋆ X)) :
    Eventually (step1 chunk000.toExecutable)
      (fun st => (if i + 1 = n then st.pc = chunk000.toExecutable.addrOf 45
          else st.pc = chunk000.toExecutable.addrOf 37) ∧
        st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧
        st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (max mx x) ∧
        st.data.regs.r14.toBitVec = BitVec.ofNat 64 (p1 + 4 * (i + 1)) ∧
        st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
        st.data.regs.r15 = s.regs.r15 ∧
        (st.data.dmem =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (upd vs i (x : Int)) n ⋆
          (cell 8 (s.regs.rsp.toBitVec + 8) ((p1 + 4 * n : Nat) : Int) ⋆ X)))
      ⟨s, chunk000.toExecutable.addrOf 39⟩ := by
  generalize hR : s.regs.rsp.toBitVec = R at hm ⊢
  obtain ⟨F, hF⟩ := CellsAt.load hm hi
  have hca : s.regs.r14.toBitVec = cellAddr 4 (BitVec.ofNat 64 p1) i := by
    rw [hr14]; simp only [cellAddr, BitVec.ofNat_add]
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hF (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, i64_0]
      exact hca.symm)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ CellsAt 4 (BitVec.ofNat 64 p1) (upd vs i (x : Int)) n ⋆
      (cell 8 (R + 8) ((p1 + 4 * n : Nat) : Int) ⋆ X) := by
    rw [← hA]
    refine store_cells hm hi ?_ ?_
    · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
        BitVec.ofInt_toInt, Track4.Fn.ofInt_zero64, BitVec.add_zero, BitVec.setWidth_eq, i64_0]
      exact hca
    · rw [← UInt64.toNat_toBitVec, hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
  clear hA
  have hL : dm1 =⋆ Eq ((Int.toBytes 8 ((p1 + 4 * n : Nat) : Int)).At (R + 8)) ⋆
      (CellsAt 4 (BitVec.ofNat 64 p1) (upd vs i (x : Int)) n ⋆ X) := by
    have := sep_swap hm1; unfold cell at this; exact this
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hL (by simp (config := { zetaDelta := true }) [hR])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vbp v14 _ vc _
  have hvbp : vbp = BitVec.ofNat 32 (max mx x) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp, hrax, sw_ofNat]
    exact cmovl_max hmx hx
  clear_value vbp; subst hvbp
  have hv14 : v14 = BitVec.ofNat 64 (p1 + 4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr14]
    rw [ofNat_add4]; congr 1
  clear_value v14; subst hv14
  have hvc : (vc == BitVec.zero 64) = decide (i + 1 = n) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ld8_nat (by omega : p1 + 4 * n < 2 ^ 63)]
    rw [ofNat_eqz (by omega) (by omega)]
    by_cases h : i + 1 = n <;> simp [h] <;> omega
  simp only [hvc]
  sym =>
  kstep 1
  tactic =>
  by_cases hl : i + 1 = n
  · simp only [hvc, hl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp only []; exact zx_ofNat (by omega), rfl, rfl, rfl,
      rfl, hm1⟩
  · simp only [hvc, hl, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp, rfl, rfl, rfl, by simp only []; exact zx_ofNat (by omega), rfl, rfl,
      rfl, rfl, hm1⟩

end Col

end Track4.Sp.Fn.Harness.Main
