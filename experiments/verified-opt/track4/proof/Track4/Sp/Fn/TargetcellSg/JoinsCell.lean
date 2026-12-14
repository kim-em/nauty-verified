import Track4.Sp.Fn.TargetcellSg.JoinsCnt

/-!
# `targetcell_sg`: one cell of the joins and the joins loop (chunk 52 indices 190–235)

Index 190: `rax = START[i]`, `rdx = lab[rax]` (the cell's first vertex `v`), `rcx = d[v]`,
`rax = v[v]`; an empty row goes to the cell's tail (231), otherwise `rdx`/`rcx` bound the row
and the hit pass starts (202). Index 231: next cell or the exit (236). `joins_run`: from cell
0 to the exit with `COUNT[j] = countAt j` for all `j < k`.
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
open NautyVerified.Proofs.Sparse.Bestcell (cells countAt hitStep countStep joins Good)

theorem zero64 (x : Nat) : (BitVec.ofNat 64 x == BitVec.zero 64) = decide (BitVec.ofNat 64 x = 0#64) := by
  rfl

theorem ofNat64_eq0 {x : Nat} (h : x < 2 ^ 64) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rintro rfl; rfl

section
attribute [local instance] chunk052_layout

variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
  (k : Nat) (W1 W2 : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 190: the head of cell `i`. -/
theorem c190 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i : Nat) (s : MachineData)
    (h : Hd t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i ⟨s, A 190⟩)
    (KH : ∀ st, Hit t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i 0 st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 190⟩ := by
  obtain ⟨-, hi, hr, e11, e10, H, C, hH, hC, hm⟩ := h
  simp only at hr e11 e10 hm
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, ⟨FV, hV⟩, ⟨FD, hD⟩, -⟩ := jsg hm
  obtain ⟨hv, hrow, hdeg⟩ := cell_facts G hok hf.mi hi
  have hn := hsb.nlt
  have h40 := hsb.ndeLt
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  have hst : (cells n labv ptnv level).starts[i]! < n :=
    hf.mi.good.startLt i (by rw [hf.mi.size]; exact hi)
  obtain ⟨F1, h1⟩ := j1_ld hm (show i < n by omega)
  rw [hf.mi.starts i hi] at h1
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr
    rw [e11]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4S (Nat.lt_of_lt_of_le hst (show n ≤ 2 ^ 31 by omega))]
  obtain ⟨F2, h2⟩ := xlab_load hm hst
  simp only [arrInt] at h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h2 ?_
    kaddr
    rw [hr.r13, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4S (Nat.lt_of_lt_of_le hv (show n ≤ 2 ^ 31 by omega))]
  obtain ⟨F3, h3⟩ := CellsAt.load hD hv
  obtain ⟨F4, h4⟩ := CellsAt.load hV hv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h3 ?_
    kaddr
    rw [hr.r14, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4S (Nat.lt_of_le_of_lt hdeg (show n < 2 ^ 31 by omega))]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h4 ?_
    kaddr
    rw [hr.r9, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = BitVec.ofNat 64 (dJ G labv ptnv level i) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value va
  subst hva
  rw [zero64]
  sym =>
  kstep 1
  tactic =>
  refine all_ite (fun hle => ?_) (fun hle => ?_)
  · simp only [decide_eq_true_eq] at hle
    have hd0 : dJ G labv ptnv level i = 0 := (ofNat64_eq0 (Nat.lt_of_le_of_lt hdeg (show n < 2 ^ 64 by omega))).1 hle
    have hc0 := (cnt_done G (labv := labv) (ptnv := ptnv) (level := level) i).2
    rw [hd0, List.range'_zero, List.foldl_nil] at hc0
    sym => kstep 0; tactic =>
    refine KT _ ⟨rfl, hi, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, e11, e10, H, C, hH, ?_, hm⟩
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hC j hj, if_neg (Nat.lt_irrefl j), if_pos (Nat.lt_succ_self j), ← hc0]; rfl
    · rw [hC j hj]
      by_cases hlt : j < i
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · simp only [decide_eq_true_eq] at hle
    sym =>
    kstep 0
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hr.r8, mulcS]
    sym =>
    kstep 1
    tactic =>
    rename_i vb sb
    have hvb : vb = BitVec.ofNat 64 (oJ G labv ptnv level i + dJ G labv ptnv level i) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      rw [BitVec.ofNat_add, BitVec.add_comm]
    clear_value vb sb
    subst hvb
    sym =>
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hr.r8, mulcS]
    sym =>
    kstep 1
    kstep 1
    tactic =>
    refine KH _ ⟨rfl, hi, ?_, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, e11, e10, rfl, rfl, ?_, H, C, ?_, hC, hm⟩
    · exact Nat.pos_of_ne_zero (fun h => hle ((ofNat64_eq0 (by omega)).2 h))
    · simp only [Nat.add_zero, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro x hx
      rw [hH x hx, List.range'_zero, List.foldl_nil, (JP.hitsZ _ _ _ _).2 x]; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 231: the tail of cell `i`: the next cell or the exit. -/
theorem t231 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i : Nat) (s : MachineData)
    (h : Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i ⟨s, A 231⟩)
    (KH : ∀ st, Hd t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 (i + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KE : ∀ st, Ex t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 231⟩ := by
  obtain ⟨-, hi, hr, e11, e10, H, C, hH, hC, hm⟩ := h
  simp only at hr e11 e10 hm
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, -⟩ := jsg hm
  have hn := hsb.nlt
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, e11]
    rw [show 4 * (i + 1) = 4 * i + 4 by omega, BitVec.ofNat_add]
    ac_rfl
  clear_value sa va
  subst hva
  sym =>
  kstep 1
  tactic =>
  rename_i vb sb
  have hvb : vb = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * (i + 1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, e10]
    rw [show 4 * (i + 1) = 4 * i + 4 by omega, BitVec.ofNat_add]
    ac_rfl
  clear_value sb vb
  subst hvb
  obtain ⟨F1, g1⟩ := loc_load hm hf.bsLen (o := 8) (k := 8) (by omega)
  rw [hf.w8] at g1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' g1 ?_
    kaddr; rw [hr.rsp, show (8 : Int64).toInt = 8 by decide]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hz : st.zf = decide (4 * k = 4 * (i + 1)) := by
    rw [← hst]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ld8]
    rw [cond_z64, dec64e _ (by omega) (by omega)]
  sym => kstep 1; tactic =>
  simp only [hz]
  refine all_ite (fun hne => ?_) (fun hne => ?_)
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    sym => kstep 0; tactic =>
    exact KH _ ⟨rfl, by omega, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, rfl, rfl, H, C, hH, hC, hm⟩
  · simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne
    have hk : k = i + 1 := by omega
    subst hk
    sym => kstep 0; tactic =>
    exact KE _ ⟨rfl, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, H, C, hH, hC, hm⟩

/-- The hit pass of cell `i`. -/
theorem hit_run (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i : Nat)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i 0 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    ∀ d p st, dJ G labv ptnv level i - p = d →
      Hit t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i p st →
      Eventually (step1 chunk052.toExecutable) Q st := by
  intro d
  induction d with
  | zero => intro p st hd h; have := h.2.2.1; omega
  | succ d ih =>
    intro p ⟨s, pc⟩ hd h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact h202 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p s h
      (fun st h' => ih (p + 1) st (by have := h.2.2.1; omega) h') KC

/-- The count pass of cell `i`. -/
theorem cnt_run (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i : Nat)
    (KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    ∀ d p st, dJ G labv ptnv level i - p = d →
      Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i p st →
      Eventually (step1 chunk052.toExecutable) Q st := by
  intro d
  induction d with
  | zero => intro p st hd h; have := h.2.2.1; omega
  | succ d ih =>
    intro p ⟨s, pc⟩ hd h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact c213 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p s h
      (fun st h' => ih (p + 1) st (by have := h.2.2.1; omega) h') KT

/-- **The joins**: from cell `i` to the exit at index 236. -/
theorem joins_run (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) :
    ∀ d i st, k - i = d → Hd t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable)
        (Ex t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2) st := by
  intro d
  induction d with
  | zero => intro i st hd h; have := h.2.1; omega
  | succ d ih =>
    intro i ⟨s, pc⟩ hd h
    have hpc := h.1
    simp only at hpc
    subst hpc
    have hi := h.2.1
    have KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
        Eventually (step1 chunk052.toExecutable)
          (Ex t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2) st := by
      intro ⟨s', pc'⟩ h'
      have hpc' := h'.1
      simp only at hpc'
      subst hpc'
      exact t231 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf i s' h'
        (fun st h'' => ih (i + 1) st (by omega) h'') (fun st h'' => .done _ h'')
    exact c190 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf i s h
      (fun st h' => hit_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf i
        (fun st' h'' => cnt_run t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 _ hf i
          KT _ 0 st' rfl h'') _ 0 st rfl h')
      KT

end

end Track4.Sp.Fn.TargetcellSg
