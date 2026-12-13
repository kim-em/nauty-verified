import Track4.Sp.Fn.TargetcellSg.JoinsMem

/-!
# `targetcell_sg`: the hit pass (chunk 52 indices 202–212)

One edge `j = off + p` of cell `i`'s row: `rax = e[j]` (a neighbour `< n`), `rax = nntcell[rax]`
(`n` or a cell `< k`), and unless it is `n`, `HITS[rax] += 1` (`hitStep`, `JP.hit_get`).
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
  {W1 W2 : Nat → Int}

/-- Cell `i`'s first vertex and row are in range. -/
theorem cell_facts (hok : PartOk n level labv ptnv)
    (hmi : MI n labv ptnv level n k W1 W2 (cells n labv ptnv level)) {i : Nat} (hi : i < k) :
    vJ labv ptnv level (n := n) i < n ∧
      oJ G labv ptnv level i + dJ G labv ptnv level i ≤ G.neighbors.size ∧
      dJ G labv ptnv level i ≤ n := by
  have hs : (cells n labv ptnv level).starts[i]! < n :=
    hmi.good.startLt i (by rw [hmi.size]; exact hi)
  have hv : vJ labv ptnv level (n := n) i < n := hok.labSmall _ hs
  refine ⟨hv, ?_, JP.degLe G hv⟩
  have h1 := JP.offLe G (i := vJ labv ptnv level (n := n) i)
    (j := vJ labv ptnv level (n := n) i + 1) (by omega) hv
  have h2 := JP.offLast G (i := vJ labv ptnv level (n := n) i + 1) hv
  show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).offsets[vJ labv ptnv level (n := n) i]! +
    ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).offsets[vJ labv ptnv level (n := n) i + 1]! -
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).offsets[vJ labv ptnv level (n := n) i]!) ≤ _
  omega

/-- The hits during cell `i`'s first pass: `k` of them, each at most the edges seen. -/
theorem hitsJ_facts {i k : Nat} (hk : (cells n labv ptnv level).starts.size = k) (o p : Nat) :
    ((List.range' o p).foldl (hitStep (.ofGraph G) (cells n labv ptnv level).nntcell)
      (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i)).size = k ∧
    ∀ x : Nat, ((List.range' o p).foldl (hitStep (.ofGraph G) (cells n labv ptnv level).nntcell)
      (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i))[x]! ≤ p := by
  obtain ⟨h1, h2, -⟩ := NautyVerified.Proofs.Sparse.Bestcell.hit_fold (.ofGraph G)
    (cells n labv ptnv level).nntcell (List.range' o p)
    (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i)
  have hz := JP.hitsZ (.ofGraph G) labv (cells n labv ptnv level) i
  refine ⟨by rw [h1, hz.1, hk], fun x => ?_⟩
  have := h2 x
  rw [hz.2 x, List.length_range'] at this
  omega

/-- A skipped edge (`nntcell = n`) leaves the hits. -/
theorem hit_skip {g : Hex.GraphIso.Nauty.Sparse.Graph n} {nnt arr : Array Nat} {j : Nat}
    {H : Nat → Int} (hc : nnt[g.neighbor j]! = n) (hH : ∀ x < k, H x = (arr[x]! : Int)) :
    ∀ x < k, H x = ((hitStep g nnt arr j)[x]! : Int) := by
  intro x hx
  rw [JP.hit_get g nnt arr j x (fun h => absurd hc h), if_neg (fun h => h.1 hc)]
  exact hH x hx

/-- A hit (`nntcell = c < k`) adds one to `HITS[c]`. -/
theorem hit_hit {g : Hex.GraphIso.Nauty.Sparse.Graph n} {nnt arr : Array Nat} {j : Nat}
    {H : Nat → Int} (hc : nnt[g.neighbor j]! ≠ n) (hck : nnt[g.neighbor j]! < k)
    (hs : arr.size = k) (hH : ∀ x < k, H x = (arr[x]! : Int)) :
    ∀ x < k, upd H nnt[g.neighbor j]! (H nnt[g.neighbor j]! + 1) x =
      ((hitStep g nnt arr j)[x]! : Int) := by
  intro x hx
  rw [JP.hit_get g nnt arr j x (fun _ => hs ▸ hck)]
  simp only [upd]
  by_cases hxc : x = nnt[g.neighbor j]!
  · subst hxc; simp only [ite_true, ne_eq, hc, not_false_eq_true, and_self]
    rw [hH _ hck]; push_cast; rfl
  · rw [if_neg hxc, if_neg (fun h => hxc h.2.symm)]; exact hH x hx

theorem fold_succ {α : Type} (f : α → Nat → α) (a : α) (o p : Nat) :
    (List.range' o (p + 1)).foldl f a = f ((List.range' o p).foldl f a) (o + p) := by
  rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]

end

theorem dec64e (e : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (e + BitVec.ofNat 64 a = e + BitVec.ofNat 64 b) = decide (a = b) := by
  congr 1; apply propext; constructor
  · intro h
    have h2 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := (BitVec.add_right_inj e).mp h
    have := congrArg BitVec.toNat h2; simp at this; omega
  · rintro rfl; rfl

theorem inc32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 30) : (1#32 + BitVec.ofInt 32 x).toInt = x + 1 := by
  rw [show (1#32) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add, BitVec.toInt_ofInt,
    Int.bmod_def]
  split <;> omega

theorem dec32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    decide (BitVec.ofNat 32 a = BitVec.ofNat 32 b) = decide (a = b) := by
  congr 1; apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; rfl

/-! ## The hit step -/

section
attribute [local instance] chunk052_layout

variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)
  (k : Nat) (W1 W2 : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 208: the end of one edge of the hit pass. -/
theorem h208 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i p : Nat) (s : MachineData)
    (hi : i < k) (hp : p < dJ G labv ptnv level i) (hr : JR (n := n) t L lab b s)
    (e11 : s.regs.r11.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * i))
    (e10 : s.regs.r10.toBitVec = BitVec.ofInt 64 (b .work4) + BitVec.ofNat 64 (4 * i))
    (edx : s.regs.rdx.toBitVec = L.e + BitVec.ofNat 64 (4 * oJ G labv ptnv level i))
    (ecx : s.regs.rcx.toBitVec =
      L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i)))
    (esi : s.regs.rsi.toBitVec = L.e + BitVec.ofNat 64 (4 * (oJ G labv ptnv level i + p)))
    (H C : Nat → Int)
    (hH : ∀ x < k, H x = (((List.range' (oJ G labv ptnv level i) (p + 1)).foldl
        (hitStep (.ofGraph G) (cells n labv ptnv level).nntcell)
        (JP.hitsAt (.ofGraph G) labv (cells n labv ptnv level) i))[x]! : Int))
    (hC : CpJ G labv ptnv level k i C)
    (hm : JM t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 H C s)
    (KH : ∀ st, Hit t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i (p + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i 0 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 208⟩ := by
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
      BitVec.setWidth_eq, esi]
    rw [show 4 * (oJ G labv ptnv level i + (p + 1)) = 4 * (oJ G labv ptnv level i + p) + 4 by omega,
      BitVec.ofNat_add]
    ac_rfl
  clear_value sa va
  subst hva
  sym =>
  kstep 1
  tactic =>
  rename_i vb sb
  have hz : sb.zf = decide (4 * (oJ G labv ptnv level i + dJ G labv ptnv level i) =
      4 * (oJ G labv ptnv level i + (p + 1))) := by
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
    refine KH _ ⟨rfl, hi, ?_, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14,
      hr.r8⟩, e11, e10, edx, ecx, rfl, H, C, hH, hC, hm⟩
    simp only [dJ, vJ, oJ] at hp ⊢
    omega
  · rename_i hne
    simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne
    have hd : dJ G labv ptnv level i = p + 1 :=
      Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hne)
    sym =>
    kstep 0
    kstep 1
    tactic =>
    refine KC _ ⟨rfl, hi, Nat.lt_of_le_of_lt (Nat.zero_le _) hp, ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9,
      hr.r14, hr.r8⟩, e11, e10, by rw [Nat.add_zero]; exact edx, ecx, H, C, ?_, ?_, ?_, hm⟩
    · intro x hx
      rw [hH x hx, List.range'_zero, List.foldl_nil, ← hd]
    · rw [List.range'_zero, List.foldl_nil, hC i hi, if_neg (Nat.lt_irrefl i)]; rfl
    · intro j hj _; exact hC j hj

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 202: one edge of the hit pass. -/
theorem h202 (Q : MachineState → Prop)
    (hf : JF (n := n) t labv ptnv level b bs vs k W1 W2) (i p : Nat) (s : MachineData)
    (h : Hit t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i p ⟨s, A 202⟩)
    (KH : ∀ st, Hit t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i (p + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KC : ∀ st, Cnt t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 i 0 st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 202⟩ := by
  obtain ⟨-, hi, hp, hr, e11, e10, edx, ecx, esi, H, C, hH, hC, hm⟩ := h
  simp only at hr e11 e10 edx ecx esi hm
  unfold JM at hm
  have hok := xpart_ok hm
  obtain ⟨hsb, -, -, ⟨FE, hE⟩⟩ := jsg hm
  obtain ⟨hv, hrow, hdeg⟩ := cell_facts G hok hf.mi hi
  have hj : oJ G labv ptnv level i + p < G.neighbors.size := by omega
  have hnb := JP.nbLt G hj
  have hn := hsb.nlt
  obtain ⟨F1, h1⟩ := CellsAt.load hE hj
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr
    rw [esi]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hnb31 := Nat.lt_of_lt_of_le hnb (show n ≤ 2 ^ 31 by omega)
  simp only [sx4S hnb31]
  have hcn := hf.nnt _ hnb
  have hidx := hf.mi.good.idx _ hnb
  rw [hf.mi.size] at hidx
  have hkn : k ≤ n := by
    have := hf.mi.good.half; rw [hf.mi.size, hf.mi.first] at this; omega
  have hcnle := hidx.elim (fun h => Nat.le_of_eq h) (fun h => Nat.le_of_lt (Nat.lt_of_lt_of_le h hkn))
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
  by_cases hce : n = (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!
  · simp only [decide_eq_true hce, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine h208 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
      ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
      ecx esi H C ?_ hC hm KH KC
    intro x hx
    rw [fold_succ]
    exact hit_skip hce.symm hH x hx
  · simp only [hce, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hck : (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]! < k := by omega
    obtain ⟨F3, h3⟩ := jH_ld hm hck
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' h3 ?_
      kaddr
      rw [hr.r12, mulcS]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    case h_mem => tactic =>
      refine sep_at_eq' h3 ?_
      kaddr
      rw [hr.r12, mulcS]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i v2 s2
    have hfa := hitsJ_facts G (i := i) hf.mi.size (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]!) p
    have hHc := hH _ hck
    have hb := hfa.2 (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
      (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!
    have hv2 : v2.toInt = H (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
        (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]! + 1 := by
      simp (config := { zetaDelta := true }) only [ofInt_ofBytes_toBytes 32 4 rfl]
      have hlt : (List.foldl (hitStep (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) (cells n labv ptnv level).nntcell)
          (JP.hitsAt (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G) labv (cells n labv ptnv level) i)
          (List.range' G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! p))[(cells n labv ptnv
            level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
              (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!]! < 2 ^ 30 := by omega
      exact inc32 (by rw [hHc]; exact Int.natCast_nonneg _) (by rw [hHc]; exact_mod_cast hlt)
    refine h208 t ra G sg L lab ptn labv ptnv level hint M R b bs vs k W1 W2 Q hf i p _ hi hp
      ⟨hr.rsp, hr.df, hr.r13, hr.rbx, hr.rbp, hr.r15, hr.r12, hr.r9, hr.r14, hr.r8⟩ e11 e10 edx
      ecx esi (upd H (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
        (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]!
        (H (cells n labv ptnv level).nntcell[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor
        (G.offsets[labv[(cells n labv ptnv level).starts[i]!]!]! + p)]! + 1)) C ?_ hC ?_ KH KC
    · intro x hx
      rw [fold_succ]
      exact hit_hit (Ne.symm hce) hck hfa.1 hH x hx
    · exact jH_st hm hck (by kaddr; rw [hr.r12, mulcS]; rfl) hv2

end

end Track4.Sp.Fn.TargetcellSg
