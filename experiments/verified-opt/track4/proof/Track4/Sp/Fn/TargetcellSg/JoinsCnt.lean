import Track4.Sp.Fn.TargetcellSg.JoinsHit

/-!
# `targetcell_sg`: the count pass (chunk 52 indices 213–230)

One edge `j = off + p` of cell `i`'s row: `rax = nntcell[e[j]]`; unless it is `n`, with
`edi = HITS[rax]`: if `0 < edi < SIZE[rax]`, `COUNT[i] += 1`; then `HITS[rax] = 0`
(`countStep`, `JP.count_get1`/`JP.count_get2`).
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

/-! ## Model facts -/

section
variable {n : Nat} (G : Hex.SparseGraph n) {labv ptnv : Array Nat} {level k : Nat}

/-- The state during cell `i`'s second pass: `k` hits, each at most the degree; the count at
most the edges seen. -/
theorem cntJ_facts {i : Nat} (hk : (cells n labv ptnv level).starts.size = k) (p : Nat) :
    ((List.range' (oJ G labv ptnv level i) p).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0)).1.size = k ∧
    (∀ x : Nat, ((List.range' (oJ G labv ptnv level i) p).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0)).1[x]! ≤ dJ G labv ptnv level i) ∧
    ((List.range' (oJ G labv ptnv level i) p).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0)).2 ≤ p := by
  obtain ⟨c1, c2, c3⟩ := NautyVerified.Proofs.Sparse.Bestcell.count_bound (.ofGraph G)
    (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes
    (List.range' (oJ G labv ptnv level i) p) (hfJ G labv ptnv level i) 0
  obtain ⟨h1, h2⟩ := hitsJ_facts G (i := i) hk (oJ G labv ptnv level i) (dJ G labv ptnv level i)
  refine ⟨by rw [c1]; exact h1, fun x => Nat.le_trans (c2 x) (h2 x), ?_⟩
  rw [List.length_range'] at c3; omega

/-- After the whole row: the hits are all zero again and the count is `countAt i`. -/
theorem cnt_done (i : Nat) :
    (∀ x : Nat, ((List.range' (oJ G labv ptnv level i) (dJ G labv ptnv level i)).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0)).1[x]! = 0) ∧
    ((List.range' (oJ G labv ptnv level i) (dJ G labv ptnv level i)).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0)).2 = countAt (.ofGraph G) labv (cells n labv ptnv level) i := by
  have e : (List.range' (oJ G labv ptnv level i) (dJ G labv ptnv level i)).foldl
      (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
      (hfJ G labv ptnv level i, 0) = joins (.ofGraph G) (cells n labv ptnv level).nntcell
        (cells n labv ptnv level).sizes (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i)
        (vJ labv ptnv level (n := n) i) := rfl
  rw [e]
  refine ⟨fun x => ?_, (JP.countAt_eq _ _ _ _).symm⟩
  rw [← JP.hits_succ]
  exact (JP.hitsZ _ _ _ _).2 x

/-- A skipped edge (`nntcell = n`) leaves the hits and the count. -/
theorem cnt_skip {g : Hex.GraphIso.Nauty.Sparse.Graph n} {nnt sizes : Array Nat}
    {s : Array Nat × Nat} {j : Nat} {H : Nat → Int} (hc : nnt[g.neighbor j]! = n)
    (hH : ∀ x < k, H x = (s.1[x]! : Int)) :
    (∀ x < k, H x = ((countStep g nnt sizes s j).1[x]! : Int)) ∧
      (countStep g nnt sizes s j).2 = s.2 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [JP.count_get1 g nnt sizes s j x (fun h => absurd hc h), if_neg (fun h => h.1 hc)]
    exact hH x hx
  · rw [JP.count_get2, if_neg (fun h => h.1 hc)]

/-- A counted edge: `HITS[c]` cleared, the count by the hits' test. -/
theorem cnt_hit {g : Hex.GraphIso.Nauty.Sparse.Graph n} {nnt sizes : Array Nat}
    {s : Array Nat × Nat} {j : Nat} {H : Nat → Int} (hc : nnt[g.neighbor j]! ≠ n)
    (hck : nnt[g.neighbor j]! < k) (hs : s.1.size = k) (hH : ∀ x < k, H x = (s.1[x]! : Int)) :
    (∀ x < k, upd H nnt[g.neighbor j]! 0 x = ((countStep g nnt sizes s j).1[x]! : Int)) ∧
      (countStep g nnt sizes s j).2 = if 0 < s.1[nnt[g.neighbor j]!]! ∧
        s.1[nnt[g.neighbor j]!]! < sizes[nnt[g.neighbor j]!]! then s.2 + 1 else s.2 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [JP.count_get1 g nnt sizes s j x (fun _ => hs ▸ hck)]
    simp only [upd]
    by_cases hxc : x = nnt[g.neighbor j]!
    · subst hxc; simp only [ite_true, ne_eq, hc, not_false_eq_true, and_self]; rfl
    · rw [if_neg hxc, if_neg (fun h => hxc h.2.symm)]; exact hH x hx
  · rw [JP.count_get2]
    by_cases h : 0 < s.1[nnt[g.neighbor j]!]! ∧ s.1[nnt[g.neighbor j]!]! < sizes[nnt[g.neighbor j]!]!
    · rw [if_pos ⟨hc, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]

end

theorem msb32 {x : Nat} (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).msb = false := by
  rw [BitVec.msb_eq_decide]; simp; omega

theorem zero32 (x : Nat) : (BitVec.ofNat 32 x == BitVec.zero 32) = decide (BitVec.ofNat 32 x = 0#32) := by
  rfl

theorem ofNat32_eq0 {x : Nat} (h : x < 2 ^ 32) : BitVec.ofNat 32 x = 0#32 ↔ x = 0 := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · rintro rfl; rfl

theorem all_ite {α : Type} {P : Kraken.MachineState α → Prop} {c : Prop} [Decidable c]
    {A B : Kraken.Effects α}
    (h1 : c → Kraken.Effects.All P A) (h2 : ¬c → Kraken.Effects.All P B) :
    Kraken.Effects.All P (if c then A else B) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

/-! ## The count step -/

section
attribute [local instance] chunk052_layout

variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
  (k : Nat) (W1 W2 : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 227: the end of one edge of the count pass. -/
theorem c227 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i p : Nat) (s : MachineData)
    (hi : i < k) (hp : p < dJ G labv ptnv level i) (hr : JR (n := n) t L lab b s)
    (e11 : s.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i))
    (e10 : s.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i))
    (edx : s.regs.rdx.toBitVec = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + p)))
    (ecx : s.regs.rcx.toBitVec =
      L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)))
    (H C : Nat → Int)
    (hH : ∀ x < k, H x = (((List.range' (oJ G labv ptnv level i) (p + 1)).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).1[x]! : Int))
    (hCi : C i = (((List.range' (oJ G labv ptnv level i) (p + 1)).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).2 : Int))
    (hCo : ∀ j < k, j ≠ i → C j = if j < i then
        (countAt (.ofGraph G) labv (cells n labv ptnv level) j : Int) else 0)
    (hm : JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C s)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i (p + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 227⟩ := by
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, -⟩ := jsg hm
  obtain ⟨hv, hrow, hdeg⟩ := cell_facts G hok hf.mi hi
  have h40 := hsb.ndeLt
  sym =>
  kstep 1
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + (p + 1))) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, edx]
    rw [show 4 * (oJ G labv ptnv level i + (p + 1)) = 4 * (oJ G labv ptnv level i + p) + 4 by omega,
      BitVec.ofNat_add]
    ac_rfl
  clear_value sa va
  subst hva
  sym =>
  kstep 1
  tactic =>
  rename_i vb sb
  have hz : sb.zf = decide (4 * (oJ G labv ptnv level i + (p + 1)) =
      4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, ecx]
    rw [cond_z64, dec64e _ (by omega) (by omega)]
  clear_value sb vb
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  split
  · rename_i hne
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    sym => kstep 0; tactic =>
    refine KC _ ⟨rfl, hi, ?_, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14,
      hr.r8⟩, e11, e10, rfl, ecx, H, C, hH, hCi, hCo, hm⟩
    simp only [dJ, vJ, oJ] at hp ⊢
    omega
  · rename_i hne
    simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne
    have hd : p + 1 = dJ G labv ptnv level i :=
      Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hne)
    obtain ⟨d1, d2⟩ := cnt_done G (labv := labv) (ptnv := ptnv) (level := level) i
    sym => kstep 0; tactic =>
    refine KT _ ⟨rfl, hi, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, e11, e10, H, C, ?_, ?_, hm⟩
    · intro x hx
      rw [hH x hx, hd, d1 x]; rfl
    · intro j hj
      by_cases hji : j = i
      · subst hji; rw [hCi, hd, d2, if_pos (Nat.lt_succ_self j)]
      · rw [hCo j hj hji]
        by_cases hlt : j < i
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 225: `HITS[c] = 0`. -/
theorem c225 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i p : Nat) (s : MachineData)
    (hi : i < k) (hp : p < dJ G labv ptnv level i) (hr : JR (n := n) t L lab b s)
    (e11 : s.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i))
    (e10 : s.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i))
    (edx : s.regs.rdx.toBitVec = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + p)))
    (ecx : s.regs.rcx.toBitVec =
      L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)))
    (c : Nat) (hck : c < k)
    (esi : s.regs.rsi.toBitVec = cellAddr 4 (BitVec.ofInt 64 (b .work3)) c)
    (H C : Nat → Int)
    (hH : ∀ x < k, upd H c 0 x = (((List.range' (oJ G labv ptnv level i) (p + 1)).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).1[x]! : Int))
    (hCi : C i = (((List.range' (oJ G labv ptnv level i) (p + 1)).foldl
        (countStep (.ofGraph G) (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0)).2 : Int))
    (hCo : ∀ j < k, j ≠ i → C j = if j < i then
        (countAt (.ofGraph G) labv (cells n labv ptnv level) j : Int) else 0)
    (hm : JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C s)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i (p + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 225⟩ := by
  unfold JM at hm
  obtain ⟨F3, h3⟩ := jH_ld hm hck
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h3 ?_
    kaddr
    rw [esi]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  exact c227 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
    ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
    ecx (upd H c 0) C hH hCi hCo (jH_st hm hck (by kaddr; rw [esi]) rfl) KC KT

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 213: one edge of the count pass. -/
theorem c213 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i p : Nat) (s : MachineData)
    (h : Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i p ⟨s, A 213⟩)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i (p + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KT : ∀ st, Tl t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 213⟩ := by
  obtain ⟨-, hi, hp, hr, e11, e10, edx, ecx, H, C, hH, hCi, hCo, hm⟩ := h
  simp only at hr e11 e10 edx ecx hm
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, ⟨FE, hE⟩⟩ := jsg hm
  obtain ⟨hv, hrow, hdeg⟩ := cell_facts G hok hf.mi hi
  have hj : oJ G labv ptnv level i + p < G.neighbors.size := by omega
  have hnb := JP.nbLt G hj
  have hn := hsb.nlt
  have h40 := hsb.ndeLt
  obtain ⟨F1, h1⟩ := CellsAt.load hE hj
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr
    rw [edx]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hnb31 := Nat.lt_of_lt_of_le hnb (show n ≤ 2 ^ 31 by omega)
  simp only [sx4S hnb31]
  have hcn := hf.nnt _ hnb
  have hidx := hf.mi.good.idx _ hnb
  rw [hf.mi.size] at hidx
  have hkn : 2 * k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  have hcnle := hidx.elim (fun h => Nat.le_of_eq h) (fun h => Nat.le_of_lt (Nat.lt_of_lt_of_le h (by omega)))
  have hcn31 := Nat.lt_of_le_of_lt hcnle (show n < 2 ^ 31 by omega)
  obtain ⟨F2, h2⟩ := j2_ld hm hnb
  rw [hcn] at h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h2 ?_
    kaddr
    rw [hr.rbp, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [sx4S hcn31]
  sym =>
  kstep 1
  tactic =>
  rename_i va sa
  have hz : sa.zf = decide (n = (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, sw32, hr.rbx]
    rw [cond_z32, dec32 (by omega) (by omega)]
  clear_value sa va
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  have hfa := cntJ_facts G (i := i) hf.mi.size p
  by_cases hce : n = (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!
  · simp only [decide_eq_true hce, ↓reduceIte]
    obtain ⟨k1, k2⟩ := cnt_skip (k := k) (sizes := (cells n labv ptnv level).sizes) hce.symm hH
    sym => kstep 0; tactic =>
    refine c227 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
      ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
      ecx H C ?_ ?_ hCo hm KC KT
    · intro x hx; rw [fold_succ]; exact k1 x hx
    · rw [fold_succ, k2]; exact hCi
  · simp only [decide_eq_false hce, Bool.false_eq_true, ↓reduceIte]
    have hck : (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]! < k := by omega
    obtain ⟨F3, h3⟩ := jH_ld hm hck
    sym =>
    kstep 0
    kstep 1
    tactic =>
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero,
      BitVec.add_zero, hr.r12, mulcS]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' h3 ?_
      kaddr
      rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [ofInt_ofBytes_toBytes 32 4 rfl, hH _ hck]
    sym =>
    kstep 1
    tactic =>
    rename_i va2 sa2
    have hx := hfa.2.1 (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!
    have hx31 := Nat.lt_of_le_of_lt (Nat.le_trans hx hdeg) (show n < 2 ^ 31 by omega)
    have hva2 : va2 = BitVec.ofNat 32 (List.foldl (countStep (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G)
        (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0) (List.range' (oJ G labv ptnv level i) p)).1[(cells n labv ptnv
          level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
            (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!]! := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, setWidth_setWidth32, BitVec.ofInt_natCast, BitVec.and_self]
    clear_value va2
    subst hva2
    rw [msb32 hx31, zero32]
    obtain ⟨ch1, ch2⟩ := cnt_hit (k := k) (sizes := (cells n labv ptnv level).sizes)
      (Ne.symm hce) hck hfa.1 hH
    sym =>
    kstep 1
    tactic =>
    refine all_ite (fun hle => ?_) (fun hle => ?_)
    · simp only [Bool.false_or, decide_eq_true_eq] at hle
      have hx0 := (ofNat32_eq0 (by omega)).1 hle
      sym => kstep 0; tactic =>
      refine c225 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
        ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
        ecx _ hck rfl H C ?_ ?_ hCo hm KC KT
      · intro x hx; rw [fold_succ]; exact ch1 x hx
      · rw [fold_succ, ch2, if_neg (fun h => by omega)]; exact hCi
    · simp only [Bool.false_or, decide_eq_true_eq] at hle
      have hx0 : ¬ _ = 0 := fun h => hle ((ofNat32_eq0 (by omega)).2 h)
      have hsz : n / 2 + (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
          (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]! < n := by omega
      obtain ⟨F4, h4⟩ := j1_ld hm hsz
      rw [hf.mi.sizes _ hck] at h4
      have hsl := hf.mi.good.sizeLe _ (by rw [hf.mi.size]; exact hck)
      sym =>
      kstep 0
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' h4 ?_
        kaddr
        rw [hr.r15, mulcS]
        simp only [cellAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      refine gen_status _ _ fun st hst => ?_
      simp only at hst ⊢
      have hsl31 := Nat.lt_of_le_of_lt hsl (show n < 2 ^ 31 by omega)
      have hcnd : (st.sf == st.of) = decide ((cells n labv ptnv level).sizes[(cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
          (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!]! ≤ (List.foldl (countStep (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G)
        (cells n labv ptnv level).nntcell (cells n labv ptnv level).sizes)
        (hfJ G labv ptnv level i, 0) (List.range' (oJ G labv ptnv level i) p)).1[(cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
          (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!]!) := by
        rw [← hst]
        simp only
        rw [cond_ge32]
        simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32,
          BitVec.ofInt_natCast, ofInt_ofBytes_toBytes 32 4 rfl, toInt_ofNat32 hx31,
          toInt_ofNat32 hsl31, Int.ofNat_le]
      sym => kstep 1; tactic =>
      simp only [hcnd]
      refine all_ite (fun hge => ?_) (fun hge => ?_)
      · simp only [decide_eq_true_eq] at hge
        sym => kstep 0; tactic =>
        refine c225 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
          ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
          ecx _ hck rfl H C ?_ ?_ hCo hm KC KT
        · intro x hx; rw [fold_succ]; exact ch1 x hx
        · rw [fold_succ, ch2, if_neg (fun h => by omega)]; exact hCi
      · simp only [decide_eq_true_eq] at hge
        obtain ⟨F5, h5⟩ := jC_ld hm hi
        have hc2 := hfa.2.2
        sym =>
        kstep 0
        kstep 1
        case h_mem => tactic =>
          refine sep_at_eq' h5 ?_
          kaddr
          rw [e10]; rfl
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        case h_mem => tactic =>
          refine sep_at_eq' h5 ?_
          kaddr
          rw [e10]; rfl
        case h_len => exact Int.toBytes_length _ _
        kstep 0
        tactic =>
        rename_i v3 s3
        have hv3 : v3.toInt = C i + 1 := by
          simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl]
          exact inc32 (by rw [hCi]; exact Int.natCast_nonneg _)
            (by rw [hCi]; exact_mod_cast (show _ < 2 ^ 30 by omega))
        refine c225 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
          ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
          ecx _ hck rfl H (upd C i (C i + 1)) ?_ ?_ ?_ ?_ KC KT
        · intro x hx; rw [fold_succ]; exact ch1 x hx
        · rw [fold_succ, ch2, if_pos ⟨by omega, by omega⟩]; simp only [upd, ite_true, hCi]; push_cast; rfl
        · intro j hj hji; simp only [upd, if_neg hji]; exact hCo j hj hji
        · exact jC_st hm hi (by kaddr; rw [e10]; rfl) hv3

end

end Track4.Sp.Fn.TargetcellSg
