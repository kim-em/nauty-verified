import Track4.Sp.Fn.TargetcellSg.JoinsCell

/-!
# `targetcell_sg`: the final loop (chunk 52 indices 236–259)

`r9 = COUNT` (`0x28`), `r14d = k` (`0x10`), `r8 = START` (`0x18`), `ecx = COUNT[0]`; for
`k > 1` the loop at `L409968` (index 247) keeps the first maximal count (`argStep`), and
`eax = START[best]` (index 259): `bestcell` (`JP.best_arg`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)
open Track4.Targetcell (sep_at_eq')
open NautyVerified.Proofs.Sparse.Bestcell (cells countAt hitStep countStep joins Good argStep)

/-! ## Model facts -/

/-- The final loop's state is an index seen so far and its count. -/
theorem fold_arg (cnt : Nat → Nat) : ∀ m,
    ((List.range' 1 m).foldl (argStep cnt) (0, cnt 0)).1 ≤ m ∧
      ((List.range' 1 m).foldl (argStep cnt) (0, cnt 0)).2 =
        cnt ((List.range' 1 m).foldl (argStep cnt) (0, cnt 0)).1
  | 0 => ⟨Nat.le_refl _, rfl⟩
  | m + 1 => by
    rw [JP.arg_succ cnt _ (m + 1) (by omega), show m + 1 - 1 = m by omega]
    obtain ⟨h1, h2⟩ := fold_arg cnt m
    generalize (List.range' 1 m).foldl (argStep cnt) (0, cnt 0) = q at h1 h2 ⊢
    unfold argStep
    split
    · exact ⟨Nat.le_refl _, rfl⟩
    · exact ⟨by omega, h2⟩

section
variable {n : Nat} (G : Hex.SparseGraph n) {labv ptnv : Array Nat} {level k : Nat}
  {W1 W2 : Nat → Int}

/-- A cell's count is at most its first vertex's degree, so at most `n`. -/
theorem cnt_le (hok : PartOk n level labv ptnv)
    (hmi : MI n labv ptnv level n k W1 W2 (cells n labv ptnv level)) {j : Nat} (hj : j < k) :
    countAt (.ofGraph G) labv (cells n labv ptnv level) j ≤ n := by
  obtain ⟨-, -, hdeg⟩ := cell_facts G hok hmi hj
  rw [JP.countAt_eq]
  have := (NautyVerified.Proofs.Sparse.Bestcell.joins_zero (.ofGraph G)
    (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes
    (JP.hitsZ (.ofGraph G) labv (cells n labv ptnv level) j).2 (vJ labv ptnv level (n := n) j)).2.2
  rw [List.length_range'] at this
  exact Nat.le_trans this hdeg

end

theorem dm2J : BitVec.ofInt 64 (Int64.toInt (-2)) = -2#64 := by decide

theorem zext32J {x : Nat} (h : x < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `lea -0x2(%r14),%esi` with `r14d = k ≥ 2`. -/
theorem lea32 {k : Nat} (h2 : 2 ≤ k) (hk : k < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 k) + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt (-2)))) = BitVec.ofNat 64 (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [dm2J, zext32J (by omega), show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
    BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + -2#64 = 0#64 by decide,
    BitVec.add_zero, sw32, zext32J (by omega), Nat.add_sub_cancel]

/-! ## The loop -/

section
attribute [local instance] chunk052_layout

variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
  (k : Nat) (W1 W2 : Nat → Int)

/-- The final loop after cells `1 .. m`. -/
abbrev fJ (m : Nat) : Nat × Nat :=
  (List.range' 1 m).foldl (argStep (countAt (.ofGraph G) labv (cells n labv ptnv level)))
    (0, countAt (.ofGraph G) labv (cells n labv ptnv level) 0)

/-- The memory and the frame registers in the final loop. -/
def AM (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 ∧ s.df = false ∧
    ∃ H C, (∀ x < k, H x = 0) ∧ CpJ G labv ptnv level k k C ∧
      JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C s

/-- `L409968` (index 247): cell `a` of the final loop. -/
def Am (a : Nat) (st : MachineState) : Prop :=
  st.pc = A 247 ∧ 1 ≤ a ∧ a < k ∧
    AM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofInt 64 (b .work4) ∧
    st.data.regs.r8.toBitVec = BitVec.ofInt 64 (b .work1) ∧
    st.data.regs.rax.toBitVec = BitVec.ofNat 64 a ∧ st.data.regs.rsi.toBitVec = BitVec.ofNat 64 k ∧
    st.data.regs.rdi.toBitVec = BitVec.ofNat 64 (fJ G labv ptnv level (a - 1)).1 ∧
    st.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (fJ G labv ptnv level (a - 1)).2

/-- `L409982` (index 258): `r8 = START + 4 best`. -/
def Fn258 (st : MachineState) : Prop :=
  st.pc = A 258 ∧ AM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st.data ∧
    st.data.regs.r8.toBitVec =
      BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (fJ G labv ptnv level (k - 1)).1)

theorem fJ_succ (a : Nat) (ha : 1 ≤ a) :
    fJ G labv ptnv level a =
      if countAt (.ofGraph G) labv (cells n labv ptnv level) a > (fJ G labv ptnv level (a - 1)).2
      then (a, countAt (.ofGraph G) labv (cells n labv ptnv level) a)
      else fJ G labv ptnv level (a - 1) := by
  simp only [fJ]; rw [JP.arg_succ _ _ a ha]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 236: into the final loop. -/
theorem a236 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (s : MachineData)
    (h : Ex t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 ⟨s, A 236⟩)
    (KA : ∀ st, Am t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 1 st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KF : ∀ st, Fn258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 236⟩ := by
  obtain ⟨-, hr, H, C, hH, hC, hm⟩ := h
  simp only at hr hm
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, -⟩ := jsg hm
  have hn := hsb.nlt
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  have hk0 := hf.k0
  obtain ⟨F1, g1⟩ := loc_load hm hf.bsLen (o := 40) (k := 8) (by omega)
  rw [hf.w40] at g1
  obtain ⟨F2, g2⟩ := loc_load hm hf.bsLen (o := 16) (k := 4) (by omega)
  rw [hf.w16] at g2
  obtain ⟨F3, g3⟩ := loc_load hm hf.bsLen (o := 24) (k := 8) (by omega)
  rw [hf.w24] at g3
  obtain ⟨F4, g4⟩ := jC_ld hm hk0
  rw [hC 0 hk0, if_pos hk0] at g4
  have hc0 := cnt_le G hok hf.mi hk0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g1 ?_
    kaddr; rw [hr.rsp, show (40 : Int64).toInt = 40 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g2 ?_
    kaddr; rw [hr.rsp, show (16 : Int64).toInt = 16 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g3 ?_
    kaddr; rw [hr.rsp, show (24 : Int64).toInt = 24 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g4 ?_
    kaddr; rw [ld8]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ld8, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i va sa
  have hz : sa.zf = decide (k = 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, setWidth_setWidth32]
    rw [cond_z32, show (1#32) = BitVec.ofNat 32 1 from rfl, dec32 (by omega) (by omega)]
  clear_value sa va
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  refine all_ite (fun hk1 => ?_) (fun hk1 => ?_)
  · simp only [decide_eq_true_eq] at hk1
    subst hk1
    sym => kstep 0; tactic =>
    exact KF _ ⟨rfl, ⟨hr.rsp, hr.df, H, C, hH, hC, hm⟩, by simp [fJ]⟩
  · simp only [decide_eq_true_eq] at hk1
    sym =>
    kstep 0
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero]
    rw [lea32 (by omega) (by omega)]
    sym =>
    kstep 1
    kstep 1
    kstep 1
    tactic =>
    rename_i x1 a1 x2 s2
    have hx1 : x1 = 0#32 := by
      simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    have hx2 : x2 = BitVec.ofNat 64 k := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
      congr 1; omega
    clear_value s2 x2 x1
    subst hx1 hx2
    sym =>
    kstep 1
    tactic =>
    exact KA _ ⟨rfl, Nat.le_refl _, by omega, ⟨hr.rsp, hr.df, H, C, hH, hC, hm⟩, rfl, rfl, rfl, rfl,
      by simp [fJ], by simp [fJ]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 253: the end of cell `a` of the final loop. -/
theorem a253 (Q : MachineState → Prop) (hk : k < 2 ^ 31) (a : Nat) (s : MachineData)
    (ha1 : 1 ≤ a) (hak : a < k)
    (hA : AM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 s)
    (e9 : s.regs.r9.toBitVec = BitVec.ofInt 64 (b .work4))
    (e8 : s.regs.r8.toBitVec = BitVec.ofInt 64 (b .work1))
    (eax : s.regs.rax.toBitVec = BitVec.ofNat 64 a) (esi : s.regs.rsi.toBitVec = BitVec.ofNat 64 k)
    (edi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (fJ G labv ptnv level a).1)
    (ecx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (fJ G labv ptnv level a).2)
    (KA : ∀ st, Am t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 (a + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KF : ∀ st, Fn258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 253⟩ := by
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = BitVec.ofNat 64 (a + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, eax]
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
  clear_value sa va
  subst hva
  sym =>
  kstep 1
  tactic =>
  rename_i vb sb
  have hz : sb.zf = decide (k = a + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, esi]
    rw [cond_z64]
    congr 1; apply propext; constructor
    · intro e; have := congrArg BitVec.toNat e; simp at this; omega
    · intro e; rw [e]
  clear_value sb vb
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  refine all_ite (fun hne => ?_) (fun hne => ?_)
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    sym => kstep 0; tactic =>
    exact KA _ ⟨rfl, by omega, by omega, hA, e9, e8, rfl, esi, edi, ecx⟩
  · simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne
    sym =>
    kstep 0
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, BitVec.ofInt_toInt,
      ofInt_toInt_mul, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero, e8, edi, mulcS]
    sym =>
    kstep 1
    tactic =>
    refine KF _ ⟨rfl, hA, ?_⟩
    have hb := (fold_arg (countAt (.ofGraph G) labv (cells n labv ptnv level)) a).1
    have hrd : s.regs.rdi.toNat = (fJ G labv ptnv level a).1 := by
      show s.regs.rdi.toBitVec.toNat = _
      rw [edi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show s.regs.r8.toBitVec + BitVec.ofNat 64 (4 * s.regs.rdi.toNat) = _
    rw [e8, hrd, hne, Nat.add_sub_cancel]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 247: cell `a` of the final loop. -/
theorem a247 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (a : Nat) (s : MachineData)
    (h : Am t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 a ⟨s, A 247⟩)
    (KA : ∀ st, Am t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 (a + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KF : ∀ st, Fn258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 247⟩ := by
  obtain ⟨-, ha1, hak, hA, e9, e8, eax, esi, edi, ecx⟩ := h
  simp only at hA e9 e8 eax esi edi ecx
  obtain ⟨hrsp, hdf, H, C, hH, hC, hm⟩ := hA
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, -⟩ := jsg hm
  have hn := hsb.nlt
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  obtain ⟨F4, g4⟩ := jC_ld hm hak
  rw [hC a hak, if_pos hak] at g4
  have hca := cnt_le G hok hf.mi hak
  have hfa := fold_arg (countAt (.ofGraph G) labv (cells n labv ptnv level)) (a - 1)
  have hbc := cnt_le G hok hf.mi (j := (fJ G labv ptnv level (a - 1)).1)
    (Nat.lt_of_le_of_lt hfa.1 (by omega))
  have hb2 : (fJ G labv ptnv level (a - 1)).2 ≤ n := by rw [hfa.2]; exact hbc
  have hsucc := fJ_succ G labv ptnv level a ha1
  have hk31 : k < 2 ^ 31 := by omega
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g4 ?_
    kaddr; rw [e9, eax, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i v1 s1
  have hc : (s1.sf == s1.of) = decide (countAt (.ofGraph G) labv (cells n labv ptnv level) a ≤
      (fJ G labv ptnv level (a - 1)).2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, setWidth_setWidth32, ecx]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le]
  clear_value s1 v1
  sym =>
  kstep 1
  tactic =>
  simp only [hc]
  refine all_ite (fun hge => ?_) (fun hge => ?_)
  · simp only [decide_eq_true_eq] at hge
    have e : fJ G labv ptnv level a = fJ G labv ptnv level (a - 1) :=
      hsucc.trans (if_neg (Nat.not_lt.2 hge))
    sym => kstep 0; tactic =>
    exact a253 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hk31 a _ ha1 hak
      ⟨hrsp, hdf, H, C, hH, hC, hm⟩ e9 e8 eax esi
      (edi.trans (congrArg (fun q : Nat × Nat => BitVec.ofNat 64 q.1) e.symm))
      (ecx.trans (congrArg (fun q : Nat × Nat => BitVec.ofNat 32 q.2) e.symm))
      KA KF
  · simp only [decide_eq_true_eq] at hge
    have e : fJ G labv ptnv level a = (a, countAt (.ofGraph G) labv (cells n labv ptnv level) a) :=
      hsucc.trans (if_pos (Nat.lt_of_not_le hge))
    sym =>
    kstep 0
    kstep 1
    kstep 1
    tactic =>
    refine a253 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hk31 a _ ha1 hak
      ⟨hrsp, hdf, H, C, hH, hC, hm⟩ e9 e8 eax esi ?_ ?_ KA KF
    · refine Eq.trans ?_ (congrArg (fun q : Nat × Nat => BitVec.ofNat 64 q.1) e.symm)
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, eax]
    · refine Eq.trans ?_ (congrArg (fun q : Nat × Nat => BitVec.ofNat 32 q.2) e.symm)
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        setWidth_setWidth32]

/-- Index 260: the result. -/
def Fin260 (st : MachineState) : Prop :=
  st.pc = A 260 ∧ AM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st.data ∧
    st.data.regs.rax.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (cells n labv ptnv level).starts[(fJ G labv ptnv level (k - 1)).1]!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 258: `eax = START[best]`. -/
theorem f258 (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (s : MachineData)
    (h : Fn258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 ⟨s, A 258⟩) :
    Eventually (step1 chunk052.toExecutable)
      (Fin260 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2) ⟨s, A 258⟩ := by
  obtain ⟨-, hA, e8⟩ := h
  simp only at hA e8
  have hA' := hA
  obtain ⟨hrsp, hdf, H, C, hH, hC, hm⟩ := hA
  unfold JM at hm
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  have hfa := fold_arg (countAt (.ofGraph G) labv (cells n labv ptnv level)) (k - 1)
  have hbk : (fJ G labv ptnv level (k - 1)).1 < k := Nat.lt_of_le_of_lt hfa.1 (by have := hf.k0; omega)
  obtain ⟨F1, g1⟩ := j1_ld hm (show (fJ G labv ptnv level (k - 1)).1 < n by omega)
  rw [hf.mi.starts _ hbk] at g1
  have hsl := hf.mi.good.startLt _ (by rw [hf.mi.size]; exact hbk)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g1 ?_
    kaddr; rw [e8]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, hA', ?_⟩
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, setWidth_setWidth32]

/-- The final loop from cell `a`. -/
theorem am_run (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) :
    ∀ d a st, k - a = d → Am t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 a st →
      Eventually (step1 chunk052.toExecutable)
        (Fin260 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2) st := by
  intro d
  induction d with
  | zero => intro a st hd h; have := h.2.2.1; omega
  | succ d ih =>
    intro a ⟨s, pc⟩ hd h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact a247 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf a s h
      (fun st h' => ih (a + 1) st (by have := h.2.2.1; omega) h')
      (fun ⟨s', pc'⟩ h' => by
        have hpc' := h'.1
        simp only at hpc'
        subst hpc'
        exact f258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 hf s' h')

/-- **The final loop**: from index 236 to index 260. -/
theorem max_run (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (s : MachineData)
    (h : Ex t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 ⟨s, A 236⟩) :
    Eventually (step1 chunk052.toExecutable)
      (Fin260 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2) ⟨s, A 236⟩ :=
  a236 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf s h
    (fun st h' => am_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 hf _ 1 st rfl h')
    (fun ⟨s', pc'⟩ h' => by
      have hpc' := h'.1
      simp only at hpc'
      subst hpc'
      exact f258 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 hf s' h')

end

end Track4.Sp.Fn.TargetcellSg
