import Track4.Sp.Fn.Nauty.Seg3
import Track4.Sp.Fn.Nauty.Dyn
import Track4.Sp.Fn.Nauty.BackDefs
import Track4.Sp.Fn.Nauty.Orb2
import Track4.Sp.Fn.Nauty.Root1

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

/-!
# `nauty()` after `updatecan`: `lab` becomes `canonlab` (indices 613 to 654)

`for (i = 0; i < n; ++i) lab[i] = canonlab[i]` (`0x404863`..`0x404900`). gcc vectorises it: if
`lab - (canonlab + 4) > 8` (unsigned) and `n ≥ 4` it copies 16 bytes per pass (`cp_body`,
`cp_loop`) and then up to three cells (`cp_exit`, `cp_ta`, `cp_tl`, `cp_tb`), otherwise one cell
per pass from `0x404e52` (`sc_body`, `sc_loop`). Both arms are proved (`cp_seg`). The arrays are
handled as bytes: after copying `q` bytes `lab` holds `C.take q ++ L.drop q` (`cp_store`).
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem bk_copy_list (C L : List UInt8) (q w : Nat) (hq : q + w ≤ C.length)
    (hL : L.length = C.length) :
    (C.take q ++ L.drop q).take q ++ (C.drop q).take w ++ (C.take q ++ L.drop q).drop (q + w) =
      C.take (q + w) ++ L.drop (q + w) := by
  have h1 : (C.take q).length = q := by simp; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append, h1, List.drop_eq_nil_of_le (as := C.take q) (by omega), List.nil_append,
    show q + w - q = w by omega, List.drop_drop, List.take_add, List.append_assoc]

theorem bk_rt (k : Nat) (bs : List UInt8) (hl : bs.length = k) :
    Int.toBytes k (BitVec.ofInt (8 * k) (Int.ofBytes bs)).toInt = bs := by
  rw [BitVec.toInt_ofInt, show (2 ^ (8 * k) : Nat) = 256 ^ k by
    rw [Nat.pow_mul]]
  exact Int.toBytes_bmod_ofBytes k bs hl

theorem cp_store {m : Mem 64} {C L : List UInt8} {pl : BitVec 64} {G : Mem 64 → Prop} {q w : Nat}
    (hm : m =⋆ Eq ((C.take q ++ L.drop q).At pl) ⋆ G) (hq : q + w ≤ C.length)
    (hL : L.length = C.length) (hl : C.length ≤ 2 ^ 64) :
    m.storeBytes (pl + BitVec.ofNat 64 q) ((C.drop q).take w) =⋆
      Eq ((C.take (q + w) ++ L.drop (q + w)).At pl) ⋆ G := by
  have hlen : (C.take q ++ L.drop q).length = C.length := by simp; omega
  have h := Track4.Sp.IO.bytes_store hm q ((C.drop q).take w) (by simp; omega) (by omega)
  rw [show ((C.drop q).take w).length = w by simp; omega, bk_copy_list C L q w hq hL] at h
  exact h

theorem cp_focus {m : Mem 64} {C L : List UInt8} {pl : BitVec 64} {G : Mem 64 → Prop} {q w : Nat}
    (hm : m =⋆ Eq ((C.take q ++ L.drop q).At pl) ⋆ G) (hq : q + w ≤ C.length)
    (hL : L.length = C.length) (hl : C.length ≤ 2 ^ 64) :
    ∃ F, m =⋆ Eq ((((C.take q ++ L.drop q).drop q).take w).At (pl + BitVec.ofNat 64 q)) ⋆ F := by
  have hlen : (C.take q ++ L.drop q).length = C.length := by simp; omega
  exact ⟨_, Track4.Sp.IO.bytes_focus hm q w (by omega) (by omega)⟩

theorem cp_val16 (z : BitVec 512) (bs : List UInt8) (hl : bs.length = 16) :
    Int.toBytes 16 (BitVec.ofNat 128 (BitVec.replaceLow z (BitVec.ofInt 128 (Int.ofBytes bs))).toNat).toInt
      = bs := by
  rw [BitVec.ofNat_toNat, setWidth_replaceLow _ _ (by decide)]; exact bk_rt 16 bs hl

theorem cp_val4 (bs : List UInt8) (hl : bs.length = 4) :
    Int.toBytes 4 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs)))).toInt
      = bs := by
  rw [setWidth_setWidth32]; exact bk_rt 4 bs hl

theorem cp_jbe64 (X : BitVec 64) :
    (((X - 8#64).unsigned != X.unsigned - (8#64).unsigned) || (X - 8#64 == BitVec.zero 64)) =
      decide (X.toNat ≤ 8) := by
  simp only [show ∀ x : BitVec 64, x.unsigned = (x.toNat : Int) from fun _ => rfl]
  have hx := X.isLt
  by_cases h : X.toNat ≤ 8
  · rw [decide_eq_true h]
    by_cases h8 : X.toNat = 8
    · have : X - 8#64 = BitVec.zero 64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.zero]; omega
      simp [this]
    · have : (((X - 8#64).toNat : Int) != (X.toNat : Int) - ((8#64).toNat : Int)) = true := by
        simp only [bne_iff_ne, ne_eq, BitVec.toNat_sub]; simp; omega
      rw [this]; rfl
  · rw [decide_eq_false h]
    have h1 : (((X - 8#64).toNat : Int) != (X.toNat : Int) - ((8#64).toNat : Int)) = false := by
      simp only [bne_eq_false_iff_eq, BitVec.toNat_sub]; simp; omega
    have h2 : (X - 8#64 == BitVec.zero 64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg BitVec.toNat e; simp [BitVec.toNat_sub, BitVec.zero] at this; omega
    rw [h1, h2]; rfl

theorem cp_q8 (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl]; simp [ptr]

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
theorem cp_body (s : MachineData) (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop)
    (n j : Nat) (hj : 16 * j + 16 ≤ C.length) (hL : L.length = C.length) (hC : C.length = 4 * n)
    (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j))
    (hrdx : s.regs.rdx.toBitVec = pCL) (hrbp : s.regs.rbp.toBitVec = pl)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)))
    (hm : s.dmem =⋆ Eq ((C.take (16 * j) ++ L.drop (16 * j)).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 635 ∧
      st.data.status.zf = decide (j + 1 = n / 4) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (16 * (j + 1)) ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rcx = s.regs.rcx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rsp = s.regs.rsp ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
      (st.data.dmem =⋆ Eq ((C.take (16 * (j + 1)) ++ L.drop (16 * (j + 1))).At pl) ⋆
        (Eq (C.At pCL) ⋆ F))) ⟨s, A 630⟩ := by
  have hB := Track4.Sp.IO.bytes_focus (sep_swap hm) (16 * j) 16 hj (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hB ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, (show ((1 : Nat) : Int) = 1 from rfl), Int.mul_one, hrdx, hrax]
  case h_len => tactic => simp only [List.length_take, List.length_drop]; omega
  kstep 0
  tactic =>
  obtain ⟨F1, hF1⟩ := cp_focus (w := 16) hm hj hL (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, (show ((1 : Nat) : Int) = 1 from rfl), Int.mul_one, hrbp, hrax]
  case h_len => tactic => simp only [List.length_take, List.length_drop, List.length_append]; omega
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 16 _ = dm
  have hdm' : dm = s.dmem.storeBytes (pl + BitVec.ofNat 64 (16 * j)) ((C.drop (16 * j)).take 16) := by
    rw [← hdm]
    simp only [Mem.storeInt, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_disp_zero, BitVec.add_zero,
      (show ((1 : Nat) : Int) = 1 from rfl), Int.mul_one, hrbp, hrax]
    exact congrArg (Mem.storeBytes s.dmem _) (cp_val16 _ _ (by simp; omega))
  subst hdm'
  have hm' := cp_store (w := 16) hm hj hL (by omega)
  generalize Mem.storeBytes _ _ _ = dm at hm' ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i va vr vc vs
  have hva : va = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [va, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add (16 * j) 16, BitVec.add_comm]
  clear_value va; subst hva
  have hzf : vs.zf = decide (j + 1 = n / 4) := by
    simp (config := { zetaDelta := true }) only [vs, vc, hrcx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [orb_ne _ _ (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs vc vr
  exact .done _ ⟨rfl, hzf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm'⟩

set_option maxHeartbeats 1000000 in
theorem sc_body (s : MachineData) (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop)
    (n t : Nat) (ht : t < n) (hL : L.length = C.length) (hC : C.length = 4 * n)
    (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 t)
    (hrdx : s.regs.rdx.toBitVec = pCL) (hrbp : s.regs.rbp.toBitVec = pl)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 n)
    (hm : s.dmem =⋆ Eq ((C.take (4 * t) ++ L.drop (4 * t)).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 1012 ∧
      st.data.status.zf = decide (t + 1 = n) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (t + 1) ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rsi = s.regs.rsi ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rsp = s.regs.rsp ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = s.df ∧
      (st.data.dmem =⋆ Eq ((C.take (4 * (t + 1)) ++ L.drop (4 * (t + 1))).At pl) ⋆
        (Eq (C.At pCL) ⋆ F))) ⟨s, A 1007⟩ := by
  have hB := Track4.Sp.IO.bytes_focus (sep_swap hm) (4 * t) 4 (by omega) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hB ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrdx, hrax]
    rw [idx_addrK 4 t (by omega)]
  case h_len => tactic => simp only [List.length_take, List.length_drop]; omega
  kstep 0
  tactic =>
  obtain ⟨F1, hF1⟩ := cp_focus (w := 4) hm (by omega) hL (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrbp, hrax]
    rw [idx_addrK 4 t (by omega)]
  case h_len => tactic => simp only [List.length_take, List.length_drop, List.length_append]; omega
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = s.dmem.storeBytes (pl + BitVec.ofNat 64 (4 * t)) ((C.drop (4 * t)).take 4) := by
    rw [← hdm]
    simp only [Mem.storeInt, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrbp, hrax]
    rw [idx_addrK 4 t (by omega), cp_val4 _ (by simp; omega)]
  subst hdm'
  have hm' := cp_store (w := 4) hm (by omega) hL (by omega)
  generalize Mem.storeBytes _ _ _ = dm at hm' ⊢
  sym =>
  kstep 2
  tactic =>
  rename_i va vr vc vs
  have hva : va = BitVec.ofNat 64 (t + 1) := by
    simp (config := { zetaDelta := true }) only [va, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.ofNat_add t 1, BitVec.add_comm]
  clear_value va; subst hva
  have hzf : vs.zf = decide (t + 1 = n) := by
    simp (config := { zetaDelta := true }) only [vs, vc, hrsi, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [orb_ne _ _ (by omega) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs vc vr
  exact .done _ ⟨rfl, hzf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm'⟩

/-- The registers the lab copy keeps. -/
structure CpK (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r9 : d.regs.r9 = s.regs.r9
  r12 : d.regs.r12 = s.regs.r12
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15

theorem CpK.trans {s d e : MachineData} (h1 : CpK s d) (h2 : CpK d e) : CpK s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r9.trans h1.r9, h2.r12.trans h1.r12, h2.r13.trans h1.r13, h2.r14.trans h1.r14,
    h2.r15.trans h1.r15⟩

theorem CpK.rfl' (s : MachineData) : CpK s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CpK` without `r9`. -/
structure CpS (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r12 : d.regs.r12 = s.regs.r12
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15

theorem sc_jne (s : MachineData) (b : Bool) (hz : s.status.zf = b)
    (Q : MachineState → Prop)
    (K1 : b = false → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 1007⟩)
    (K2 : b = true → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 654⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 1012⟩ := by
  sym =>
  kstep 1
  tactic =>
  cases b
  · simp only [hz, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1 rfl
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact K2 rfl

/-- The scalar copy loop, from cell `t` to the end. -/
theorem sc_loop (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hL : L.length = C.length) (hC : C.length = 4 * n) (hn : n < 2 ^ 31) :
    ∀ k t s, n - t = k → t < n →
      s.regs.rax.toBitVec = BitVec.ofNat 64 t → s.regs.rdx.toBitVec = pCL →
      s.regs.rbp.toBitVec = pl → s.regs.rsi.toBitVec = BitVec.ofNat 64 n →
      (s.dmem =⋆ Eq ((C.take (4 * t) ++ L.drop (4 * t)).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) →
      CpK s0 s →
      Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 654 ∧ CpK s0 st.data ∧
        (st.data.dmem =⋆ Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ F))) ⟨s, A 1007⟩ := by
  intro k
  induction k with
  | zero => intro t s hk ht; omega
  | succ k ih =>
    intro t s hk ht hrax hrdx hrbp hrsi hm hK
    refine eventually_trans _ _ _ _ (sc_body s pl pCL C L F n t ht hL hC hn hrax hrdx hrbp hrsi hm)
      fun σ ⟨hpc, hzf, hax, hdx, hsi, hbp, hsp, hbx, h9, h12, h13, h14, h15, hdf, hm'⟩ => ?_
    obtain ⟨s1, pc1⟩ := σ
    simp only at hpc hzf hax hdx hsi hbp hsp hbx h9 h12 h13 h14 h15 hdf hm'
    subst hpc
    have hK' : CpK s0 s1 := hK.trans ⟨hsp, hdf, hbx, hbp, h9, h12, h13, h14, h15⟩
    refine sc_jne s1 _ hzf _ (fun h => ?_) (fun h => ?_)
    · have : t + 1 ≠ n := by simpa using h
      exact ih (t + 1) s1 (by omega) (by omega) hax (by rw [hdx]; exact hrdx)
        (by rw [hbp]; exact hrbp) (by rw [hsi]; exact hrsi) hm' hK'
    · have e : t + 1 = n := by simpa using h
      rw [e, ← hC, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil] at hm'
      exact .done _ ⟨rfl, hK', hm'⟩

theorem cp_jne (s : MachineData) (b : Bool) (hz : s.status.zf = b)
    (Q : MachineState → Prop)
    (K1 : b = false → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 630⟩)
    (K2 : b = true → Eventually (step1 chunk025.toExecutable) Q ⟨s, A 636⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 635⟩ := by
  sym =>
  kstep 1
  tactic =>
  cases b
  · simp only [hz, Bool.not_false, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1 rfl
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K2 rfl

/-- The vector copy loop, from pass `j` to the end. -/
theorem cp_loop (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop) (n : Nat)
    (s0 : MachineData) (hL : L.length = C.length) (hC : C.length = 4 * n) (hn : n < 2 ^ 31) :
    ∀ k j s, n / 4 - j = k → j < n / 4 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 (16 * j) → s.regs.rdx.toBitVec = pCL →
      s.regs.rbp.toBitVec = pl → s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      (s.dmem =⋆ Eq ((C.take (16 * j) ++ L.drop (16 * j)).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) →
      CpK s0 s →
      Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 636 ∧ CpK s0 st.data ∧
        st.data.regs.rdx.toBitVec = pCL ∧
        (st.data.dmem =⋆ Eq ((C.take (16 * (n / 4)) ++ L.drop (16 * (n / 4))).At pl) ⋆
          (Eq (C.At pCL) ⋆ F))) ⟨s, A 630⟩ := by
  intro k
  induction k with
  | zero => intro j s hk hj; omega
  | succ k ih =>
    intro j s hk hj hrax hrdx hrbp hrcx hm hK
    refine eventually_trans _ _ _ _
      (cp_body s pl pCL C L F n j (by omega) hL hC hn hrax hrdx hrbp hrcx hm)
      fun σ ⟨hpc, hzf, hax, hdx, hcx, hbp, hsp, hbx, h9, h12, h13, h14, h15, hdf, hm'⟩ => ?_
    obtain ⟨s1, pc1⟩ := σ
    simp only at hpc hzf hax hdx hcx hbp hsp hbx h9 h12 h13 h14 h15 hdf hm'
    subst hpc
    have hK' : CpK s0 s1 := hK.trans ⟨hsp, hdf, hbx, hbp, h9, h12, h13, h14, h15⟩
    refine cp_jne s1 _ hzf _ (fun h => ?_) (fun h => ?_)
    · have : j + 1 ≠ n / 4 := by simpa using h
      exact ih (j + 1) s1 (by omega) (by omega) hax (by rw [hdx]; exact hrdx)
        (by rw [hbp]; exact hrbp) (by rw [hcx]; exact hrcx) hm' hK'
    · have e : j + 1 = n / 4 := by simpa using h
      rw [e] at hm'
      exact .done _ ⟨rfl, hK', by rw [hdx]; exact hrdx, hm'⟩

set_option maxHeartbeats 1000000 in
/-- Index 636: `eax = 4 (n / 4)`; `je 4048b0` iff `n % 4 = 0`. -/
theorem cp_exit (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (K0 : ∀ d, n % 4 = 0 → CpK s d → d.regs.rdx = s.regs.rdx → d.dmem = s.dmem →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 654⟩)
    (K1 : ∀ d, n % 4 ≠ 0 → CpK s d → d.regs.rdx = s.regs.rdx → d.dmem = s.dmem →
      d.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * (n / 4)) →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 640⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 636⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i va _ vb _
  have h8 := congrArg BitVec.toNat hr9
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h8
  have hva : va = BitVec.ofNat 32 (4 * (n / 4)) := by
    simp (config := { zetaDelta := true }) only [va]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero,
      UInt64.toNat_toBitVec]
    rw [show s.regs.r9.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 % 2 ^ 32 = n by omega,
      show (4294967292 : Nat) % 2 ^ 32 = 4294967292 from rfl, rt_and4 n (by omega)]
    omega
  have hz : (vb == BitVec.zero 8) = decide (n % 4 = 0) := by
    simp (config := { zetaDelta := true }) only [vb]
    have e : BitVec.ofNat 8 ((BitVec.ofNat 64 (s.regs.r9.toBitVec.toNat >>> 0)).toNat >>> 0) &&& 3#8 =
        BitVec.ofNat 8 (n % 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftRight_zero, UInt64.toNat_toBitVec]
      rw [show (3 : Nat) % 2 ^ 8 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [e]
    by_cases h : n % 4 = 0
    · rw [h]; rfl
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; intro e'
      have := congrArg BitVec.toNat e'; simp [BitVec.zero] at this; omega
  clear_value va vb
  subst hva
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : n % 4 = 0
  · simp only [hz, h4, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K0 _ h4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  · simp only [hz, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact K1 _ h4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (setWidth_setWidth32 _)

set_option maxHeartbeats 1000000 in
/-- Indices 640 to 644: the tail's first cell `t`; `rcx = 4 t`. -/
theorem cp_ta (s : MachineData) (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop)
    (n t : Nat) (ht : t < n) (hL : L.length = C.length) (hC : C.length = 4 * n) (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (hrdx : s.regs.rdx.toBitVec = pCL) (hrbp : s.regs.rbp.toBitVec = pl)
    (hm : s.dmem =⋆ Eq ((C.take (4 * t) ++ L.drop (4 * t)).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 644 ∧ CpK s st.data ∧
      st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.rax = s.regs.rax ∧
      st.data.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * t) ∧
      (st.data.dmem =⋆ Eq ((C.take (4 * (t + 1)) ++ L.drop (4 * (t + 1))).At pl) ⋆
        (Eq (C.At pCL) ⋆ F))) ⟨s, A 640⟩ := by
  have hB := Track4.Sp.IO.bytes_focus (sep_swap hm) (4 * t) 4 (by omega) (by omega)
  have hsi : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = BitVec.ofNat 64 t := by
    rw [ae_u32, hrax]; apply BitVec.eq_of_toNat_eq; simp; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hsi]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hB ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrdx]
    rw [idx_addrK 4 t (by omega)]
  case h_len => tactic => simp only [List.length_take, List.length_drop]; omega
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, idx_addrK 4 t (by omega),
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.zero_add]
  obtain ⟨F1, hF1⟩ := cp_focus (w := 4) hm (by omega) hL (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF1 ?_
    simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrbp]
    rw [idx_addrK 4 t (by omega)]
  case h_len => tactic => simp only [List.length_take, List.length_drop, List.length_append]; omega
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
  have hdm' : dm = s.dmem.storeBytes (pl + BitVec.ofNat 64 (4 * t)) ((C.drop (4 * t)).take 4) := by
    rw [← hdm]
    simp only [Mem.storeInt, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrbp]
    rw [idx_addrK 4 t (by omega), cp_val4 _ (by simp; omega)]
  subst hdm'
  have hm' := cp_store (w := 4) hm (by omega) hL (by omega)
  generalize Mem.storeBytes _ _ _ = dm at hm' ⊢
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hm'⟩

set_option maxHeartbeats 1000000 in
theorem cp_tl (s : MachineData) (t : Nat) (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 645 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rsi := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (t + 1)) ⟨s, A 644⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, rt_lea1 _ t hrax⟩

theorem cp_addr (p : BitVec 64) (a d : Nat) (ha : a < 2 ^ 62) :
    p + BitVec.ofNat 64 (a + d) = p + BitVec.ofInt 64 ((BitVec.ofNat 64 a).toInt * ((1 : Nat) : Int)) +
      BitVec.ofNat 64 d := by
  rw [idx_addrK 1 a (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.one_mul]

set_option maxHeartbeats 1000000 in
/-- Indices 645 to 654: the tail's cells `t + 1` and `t + 2`, as far as `n`. -/
theorem cp_tb (s : MachineData) (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop)
    (n t : Nat) (ht : t < n) (ht3 : n ≤ t + 3) (hL : L.length = C.length) (hC : C.length = 4 * n)
    (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (t + 1))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * t))
    (hrdx : s.regs.rdx.toBitVec = pCL) (hrbp : s.regs.rbp.toBitVec = pl)
    (hm : s.dmem =⋆ Eq ((C.take (4 * (t + 1)) ++ L.drop (4 * (t + 1))).At pl) ⋆ (Eq (C.At pCL) ⋆ F)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 654 ∧ CpK s st.data ∧
      (st.data.dmem =⋆ Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ F))) ⟨s, A 645⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : (st.sf == st.of) = decide (n ≤ t + 1) := by
    simp (config := { zetaDelta := true }) only [st, v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ae_u32, hr9, hrsi]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp <;> omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h1 : n ≤ t + 1
  · simp only [hc, h1, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    rw [show t + 1 = n by omega, ← hC, List.take_length, List.drop_eq_nil_of_le (by omega),
      List.append_nil] at hm
    exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm⟩
  · simp only [hc, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hB := Track4.Sp.IO.bytes_focus (sep_swap hm) (4 * (t + 1)) 4 (by omega) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hB ?_
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrdx, hrcx]
      rw [show 4 * (t + 1) = 4 * t + 4 by omega, cp_addr _ _ _ (by omega)]; rfl
    case h_len => tactic => simp only [List.length_take, List.length_drop]; omega
    kstep 0
    tactic =>
    sym =>
    kstep 1
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 (t + 2) := by
      simp (config := { zetaDelta := true }) only [va, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ae_u32, hrax]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    clear_value va; subst hva
    obtain ⟨F1, hF1⟩ := cp_focus (q := 4 * (t + 1)) (w := 4) hm (by omega) hL (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF1 ?_
      simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrbp, hrcx]
      rw [show 4 * (t + 1) = 4 * t + 4 by omega, cp_addr _ _ _ (by omega)]; rfl
    case h_len => tactic => simp only [List.length_take, List.length_drop, List.length_append]; omega
    tactic =>
    generalize hdm : Mem.storeInt s.dmem _ 4 _ = dm
    have hdm' : dm = s.dmem.storeBytes (pl + BitVec.ofNat 64 (4 * (t + 1)))
        ((C.drop (4 * (t + 1))).take 4) := by
      rw [← hdm]
      simp only [Mem.storeInt, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
        BitVec.setWidth_eq, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrbp, hrcx]
      rw [show 4 * (t + 1) = 4 * t + 4 by omega, cp_addr _ _ _ (by omega), cp_val4 _ (by simp; omega)]
      rfl
    subst hdm'
    have hm2 := cp_store (w := 4) hm (by omega) hL (by omega)
    generalize Mem.storeBytes _ _ _ = dm at hm2 ⊢
    sym =>
    kstep 1
    tactic =>
    rename_i v2 st2
    have hc2 : (st2.sf == st2.of) = decide (n ≤ t + 2) := by
      simp (config := { zetaDelta := true }) only [st2, v2, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, ae_u32, hr9, setWidth_setWidth32]
      rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp <;> omega
    clear_value st2 v2
    sym =>
    kstep 1
    tactic =>
    by_cases h2 : n ≤ t + 2
    · simp only [hc2, h2, decide_true, ↓reduceIte]
      sym =>
      kstep 0
      tactic =>
      rw [show 4 * (t + 1) + 4 = 4 * n by omega, ← hC, List.take_length,
        List.drop_eq_nil_of_le (by omega), List.append_nil] at hm2
      exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm2⟩
    · simp only [hc2, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hB2 := Track4.Sp.IO.bytes_focus (sep_swap hm2) (4 * (t + 2)) 4 (by omega) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq hB2 ?_
        simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrdx, hrcx]
        rw [show 4 * (t + 2) = 4 * t + 8 by omega, cp_addr _ _ _ (by omega)]; rfl
      case h_len => tactic => simp only [List.length_take, List.length_drop]; omega
      kstep 0
      tactic =>
      obtain ⟨F2, hF2⟩ := cp_focus (q := 4 * (t + 1) + 4) (w := 4) hm2 (by omega) hL (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq hF2 ?_
        simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero, hrbp, hrcx]
        rw [show 4 * (t + 1) + 4 = 4 * t + 8 by omega, cp_addr _ _ _ (by omega)]; rfl
      case h_len => tactic => simp only [List.length_take, List.length_drop, List.length_append]; omega
      tactic =>
      generalize hdm : Mem.storeInt dm _ 4 _ = dm2
      have hdm' : dm2 = Mem.storeBytes dm (pl + BitVec.ofNat 64 (4 * (t + 1) + 4))
          ((C.drop (4 * (t + 1) + 4)).take 4) := by
        rw [← hdm]
        simp only [Mem.storeInt, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
          BitVec.setWidth_eq, ofInt_disp_zero, BitVec.add_zero, BitVec.ofNat_toNat, hrbp, hrcx]
        rw [show 4 * (t + 1) + 4 = 4 * t + 8 by omega, cp_addr _ _ _ (by omega),
          show 4 * (t + 2) = 4 * t + 8 by omega, cp_val4 _ (by simp; omega)]
        rfl
      subst hdm'
      have hm3 := cp_store (w := 4) hm2 (by omega) hL (by omega)
      generalize Mem.storeBytes _ _ _ = dm2 at hm3 ⊢
      sym =>
      kstep 0
      tactic =>
      rw [show 4 * (t + 1) + 4 + 4 = 4 * n by omega, ← hC, List.take_length,
        List.drop_eq_nil_of_le (by omega), List.append_nil] at hm3
      exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm3⟩

set_option maxHeartbeats 1000000 in
theorem cp_pre (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (n : Nat) (pl pCL : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ X) (hbn : b .n = n) (hbcl : b .canonlab = ptr pCL)
    (hrbp : s.regs.rbp.toBitVec = pl)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (Q : MachineState → Prop)
    (Ks : ∀ d, CpS s d → d.regs.rdx.toBitVec = pCL →
      d.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n → d.dmem = s.dmem →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 1003⟩)
    (Kv : ∀ d, 8 < (pl - (pCL + 4#64)).toNat → CpS s d → d.regs.rdx.toBitVec = pCL →
      d.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n → d.dmem = s.dmem →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 622⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 613⟩ := by
  have h1 := nautyR.load hm .n
  rw [hbn] at h1
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.n = 4 from rfl, lo32_val n hn]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [vt]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hms]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, Bool.or_false, Bool.false_or, bne_self_eq_false,
    Bool.bne_false, ↓reduceIte, Bool.not_false, ite_false]
  have h2 := nautyR.load hm .canonlab
  rw [hbcl] at h2
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show nautyR.width NautyF.canonlab = 8 from rfl, cp_q8]
  sym =>
  kstep 4
  tactic =>
  rename_i v1 st1 v2 st2
  have hv1 : v1 = pl - (pCL + 4#64) := by
    simp (config := { zetaDelta := true }) only [v1, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64, ofInt_disp_zero,
      BitVec.add_zero, Nat.shiftRight_zero, hrbp]
    rfl
  have hc : (st2.cf || st2.zf) = decide ((pl - (pCL + 4#64)).toNat ≤ 8) := by
    simp (config := { zetaDelta := true }) only [st2, v2, hv1, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cp_jbe64 _
  clear_value st2 v2 st1 v1
  subst hv1
  sym =>
  kstep 1
  tactic =>
  have hr9 : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
    simp [BitVec.setWidth_ofNat_of_le]
  by_cases h8 : (pl - (pCL + 4#64)).toNat ≤ 8
  · simp only [hc, h8, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact Ks _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hr9 rfl
  · simp only [hc, h8, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact Kv _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hr9 rfl
set_option maxHeartbeats 1000000 in
/-- Index 622: `eax = n - 1` (32-bit `lea`); the post names the new state. -/
theorem cp_lea (s : MachineData) (n : Nat) (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 623 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rax := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1)) ⟨s, A 622⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, rt_lea _ n hr9 hn0⟩

set_option maxHeartbeats 1000000 in
/-- Indices 623 to 630 (or 1003): `jbe 404e02` iff `n ≤ 3`; else `rcx = 16 (n / 4)`, `rax = 0`. -/
theorem cp_mid (s : MachineData) (n : Nat) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1))
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (Q : MachineState → Prop)
    (Ks : ∀ d, n ≤ 3 → d.regs = s.regs → d.dmem = s.dmem → d.df = s.df →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 1003⟩)
    (Kv : ∀ d, 3 < n → d.regs.rsp = s.regs.rsp → d.regs.rbx = s.regs.rbx →
      d.regs.rbp = s.regs.rbp → d.regs.rdx = s.regs.rdx → d.regs.r9 = s.regs.r9 →
      d.regs.r12 = s.regs.r12 → d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 →
      d.regs.r15 = s.regs.r15 → d.dmem = s.dmem → d.df = s.df →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (16 * 0) →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * (n / 4)) →
      Eventually (step1 chunk025.toExecutable) Q ⟨d, A 630⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 623⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hx : BitVec.ofNat 32 ((BitVec.ofNat 64 (s.regs.rax.toBitVec.toNat >>> 0)).toNat >>> 0) =
      BitVec.ofNat 32 (n - 1) := by
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hrax
  have hc : (st.cf || st.zf) = decide (n - 1 ≤ 2) := by
    simp (config := { zetaDelta := true }) only [st, v, hx]
    simp only [show ∀ x : BitVec 32, x.unsigned = (x.toNat : Int) from fun _ => rfl]
    exact rt_jbe32 (n - 1) (by omega)
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases h3 : n ≤ 3
  · simp only [hc, show n - 1 ≤ 2 by omega, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact Ks _ h3 rfl rfl rfl
  · simp only [hc, show ¬ n - 1 ≤ 2 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    rename_i cnt
    have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
    sym =>
    kstep 1
    tactic =>
    rename_i cnt
    have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
    clear_value cnt; subst hcnt
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true]
    sym =>
    kstep 1
    tactic =>
    have h8 := congrArg BitVec.toNat hr9
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h8
    refine Kv _ (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp (config := { zetaDelta := true })
    · show BitVec.ofNat 64 _ <<< 4 = _
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      omega

set_option maxHeartbeats 1000000 in
/-- Indices 1003 to 1007 (`0x404e52`): `esi = n`, `eax = 0`, into the scalar copy loop. -/
theorem sc_pre (s : MachineData) (n : Nat) (hn : n < 2 ^ 31)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 1007 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rdx = s.regs.rdx ∧ st.data.regs.r9 = s.regs.r9 ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.dmem = s.dmem ∧
      st.data.df = s.df ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 0 ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 n) ⟨s, A 1003⟩ := by
  have h8 := congrArg BitVec.toNat hr9
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h8
  sym =>
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp (config := { zetaDelta := true })
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem CpS.trans_K {s d e : MachineData} (h1 : CpS s d) (h2 : CpK d e) : CpS s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r12.trans h1.r12, h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15⟩

/-- The scalar copy from `0x404e52` (index 1003). -/
theorem sc_seg (pl pCL : BitVec 64) (C L : List UInt8) (F : Mem 64 → Prop) (n : Nat)
    (hL : L.length = C.length) (hC : C.length = 4 * n) (hn0 : 0 < n) (hn : n < 2 ^ 31)
    (d : MachineData) (hrdx : d.regs.rdx.toBitVec = pCL) (hrbp : d.regs.rbp.toBitVec = pl)
    (hr9 : d.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hm : d.dmem =⋆ Eq (L.At pl) ⋆ (Eq (C.At pCL) ⋆ F)) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 654 ∧ CpK d st.data ∧
      (st.data.dmem =⋆ Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ F))) ⟨d, A 1003⟩ := by
  refine eventually_trans _ _ _ _ (sc_pre d n hn hr9)
    fun σ ⟨hpc, k1, k2, k3, k4, k5, k6, k7, k8, k9, hdm, hdf, hax, hsi⟩ => ?_
  obtain ⟨d1, pc1⟩ := σ
  simp only at hpc k1 k2 k3 k4 k5 k6 k7 k8 k9 hdm hdf hax hsi
  subst hpc
  have hm1 : d1.dmem =⋆ Eq ((C.take (4 * 0) ++ L.drop (4 * 0)).At pl) ⋆ (Eq (C.At pCL) ⋆ F) := by
    rw [hdm]; simpa using hm
  exact eventually_weaken _ _ _ _ (fun σ ⟨a, b, c⟩ => ⟨a, (⟨k1, hdf, k2, k3, k5, k6, k7, k8, k9⟩ :
      CpK d d1).trans b, c⟩)
    (sc_loop pl pCL C L F n d1 hL hC hn (n - 0) 0 d1 rfl hn0 hax (by rw [k4]; exact hrdx)
      (by rw [k3]; exact hrbp) hsi hm1 (CpK.rfl' d1))

/-- **Indices 613 to 654: `lab` becomes `canonlab`** (`0x404863`..`0x404900`): the vector copy
when `lab` and `canonlab + 4` are more than 8 bytes apart and `n ≥ 4`, else the scalar copy at
`0x404e52` (both arms). `jle 4048b0` at 0x40486d is not taken (`n > 0`). -/
theorem cp_seg (s : MachineData) (b : NautyF → Int) (F : Mem 64 → Prop) (n : Nat)
    (pl pCL : BitVec 64) (C L : List UInt8)
    (hm : s.dmem =⋆ Eq (L.At pl) ⋆ (Eq (C.At pCL) ⋆ (nautyR.At b ⋆ F)))
    (hbn : b .n = n) (hbcl : b .canonlab = ptr pCL) (hrbp : s.regs.rbp.toBitVec = pl)
    (hL : L.length = C.length) (hC : C.length = 4 * n) (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 654 ∧ CpS s st.data ∧
      st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      (st.data.dmem =⋆ Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ (nautyR.At b ⋆ F)))) ⟨s, A 613⟩ := by
  have hm0 : s.dmem =⋆ nautyR.At b ⋆ (Eq (L.At pl) ⋆ (Eq (C.At pCL) ⋆ F)) := by
    rw [sep_comm_l (Eq (C.At pCL)), sep_comm_l (Eq (L.At pl))] at hm; exact hm
  have scal : ∀ d, CpS s d → d.regs.rdx.toBitVec = pCL →
      d.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n → d.dmem = s.dmem →
      Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 654 ∧ CpS s st.data ∧
        st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
        (st.data.dmem =⋆ Eq (C.At pl) ⋆ (Eq (C.At pCL) ⋆ (nautyR.At b ⋆ F)))) ⟨d, A 1003⟩ := by
    intro d hK hdx h9 hdm
    exact eventually_weaken _ _ _ _ (fun σ ⟨a, k, c⟩ => ⟨a, hK.trans_K k, by rw [k.r9]; exact h9, c⟩)
      (sc_seg pl pCL C L _ n hL hC hn0 hn d hdx (by rw [hK.rbp]; exact hrbp) h9 (by rw [hdm]; exact hm))
  refine cp_pre s b _ n pl pCL hm0 hbn hbcl hrbp hn0 hn _ scal (fun d1 h8 hK1 hdx1 h91 hdm1 => ?_)
  refine eventually_trans _ _ _ _ (cp_lea d1 n h91 hn0) fun σ ⟨hpc, v, hd, hv⟩ => ?_
  obtain ⟨d2, pc2⟩ := σ
  simp only at hpc hd hv
  subst hpc hd
  refine cp_mid { d1 with regs := { d1.regs with rax := v } } n hn0 hn hv h91 _ (fun d3 h3 hr hdm3 hdf3 => ?_) (fun d3 h3 j1 j2 j3 j4 j5 j6 j7 j8
    j9 hdm3 hdf3 hax hcx => ?_)
  · exact scal d3 ⟨by rw [hr]; exact hK1.rsp, by rw [hdf3]; exact hK1.df, by rw [hr]; exact hK1.rbx,
      by rw [hr]; exact hK1.rbp, by rw [hr]; exact hK1.r12, by rw [hr]; exact hK1.r13,
      by rw [hr]; exact hK1.r14, by rw [hr]; exact hK1.r15⟩ (by rw [hr]; exact hdx1)
      (by rw [hr]; exact h91) (by rw [hdm3]; exact hdm1)
  · have hK3 : CpS s d3 := ⟨j1.trans hK1.rsp, hdf3.trans hK1.df, j2.trans hK1.rbx,
      j3.trans hK1.rbp, j6.trans hK1.r12, j7.trans hK1.r13, j8.trans hK1.r14, j9.trans hK1.r15⟩
    have h93 : d3.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [j5]; exact h91
    have hm3 : d3.dmem =⋆ Eq ((C.take (16 * 0) ++ L.drop (16 * 0)).At pl) ⋆
        (Eq (C.At pCL) ⋆ (nautyR.At b ⋆ F)) := by rw [hdm3, hdm1]; simpa using hm
    refine eventually_trans _ _ _ _ (cp_loop pl pCL C L _ n d3 hL hC hn (n / 4 - 0) 0 d3 rfl
      (by omega) hax (by rw [j4]; exact hdx1) (by rw [hK3.rbp]; exact hrbp) hcx hm3 (CpK.rfl' d3))
      fun σ ⟨hpc, hK4, hdx4, hm4⟩ => ?_
    obtain ⟨d4, pc4⟩ := σ
    simp only at hpc hK4 hdx4 hm4
    subst hpc
    have h94 : d4.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [hK4.r9]; exact h93
    refine cp_exit d4 n hn h94 _ (fun d5 h4 hK5 hdx5 hdm5 => ?_)
      (fun d5 h4 hK5 hdx5 hdm5 hax5 => ?_)
    · rw [show 16 * (n / 4) = 4 * n by omega, ← hC, List.take_length,
        List.drop_eq_nil_of_le (by omega), List.append_nil] at hm4
      exact .done _ ⟨rfl, (hK3.trans_K hK4).trans_K hK5, by rw [hK5.r9]; exact h94,
        by rw [hdm5]; exact hm4⟩
    · have hm5 : d5.dmem =⋆ Eq ((C.take (4 * (4 * (n / 4))) ++ L.drop (4 * (4 * (n / 4)))).At pl) ⋆
          (Eq (C.At pCL) ⋆ (nautyR.At b ⋆ F)) := by
        rw [hdm5, show 4 * (4 * (n / 4)) = 16 * (n / 4) by omega]; exact hm4
      refine eventually_trans _ _ _ _ (cp_ta d5 pl pCL C L _ n (4 * (n / 4)) (by omega) hL hC hn
        hax5 (by rw [hdx5]; exact hdx4) (by rw [hK5.rbp, hK4.rbp, hK3.rbp]; exact hrbp) hm5)
        fun σ ⟨hpc, hK6, hdx6, hax6, hcx6, hm6⟩ => ?_
      obtain ⟨d6, pc6⟩ := σ
      simp only at hpc hK6 hdx6 hax6 hcx6 hm6
      subst hpc
      refine eventually_trans _ _ _ _ (cp_tl d6 (4 * (n / 4)) (by rw [hax6]; exact hax5))
        fun σ ⟨hpc, v, hd, hv⟩ => ?_
      obtain ⟨d7, pc7⟩ := σ
      simp only at hpc hd hv
      subst hpc hd
      refine eventually_weaken _ _ _ _ (fun σ ⟨a, k, c⟩ => ⟨a,
          (((hK3.trans_K hK4).trans_K hK5).trans_K hK6).trans_K
            (⟨k.rsp, k.df, k.rbx, k.rbp, k.r9, k.r12, k.r13, k.r14, k.r15⟩ : CpK d6 σ.data),
          by rw [k.r9, hK6.r9, hK5.r9]; exact h94, c⟩)
        (cp_tb _ pl pCL C L _ n (4 * (n / 4)) (by omega) (by omega) hL hC hn
          (by rw [hax6]; exact hax5) hv (by rw [hK6.r9, hK5.r9]; exact h94) hcx6
          (by rw [hdx6, hdx5]; exact hdx4) (by rw [hK6.rbp, hK5.rbp, hK4.rbp, hK3.rbp]; exact hrbp) hm6)

end
end Track4.Sp.Fn.NautyBody
