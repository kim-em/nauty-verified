import Track4.Sp.Fn.Distvals.Fill
import Track4.Sp.Fn.Distvals.Pure

/-!
# `distvals`: the search loop's segments

The loop head (index 71: `i = work4[head]`, `d[i]`, `v[i]`; `o72`), the row bounds (`o78`), one
edge (`i83`: `w = e[j]`, `dist[w] == n`?; `i88`: `dist[w] = dist[i] + 1`, `work4[tail++] = w`;
`i94`: the next edge), and the loop end (`e98`: continue iff `tail < n` and `head + 1 < tail`).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

attribute [local instance] chunk059_layout

theorem dv_sx4 {v : Nat} (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, signExtend_ofNat32' h]

theorem mul4 (k : Nat) : BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem addr72 (b : BitVec 64) (h : Nat) :
    b + BitVec.ofNat 64 (h + 1) * BitVec.ofInt 64 ((4 : Nat) : Int) + BitVec.ofInt 64 (Int64.toInt (-4)) =
      cellAddr 4 b h := by
  rw [mul4, show BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 from by decide, cellAddr,
    show 4 * (h + 1) = 4 * h + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 4 + -4#64 = 0#64 from rfl, BitVec.add_zero]

theorem dv_deg_pairwise : ∀ (l : List Nat) (lo hi : Nat), l.Pairwise (· < ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < hi) → l.length ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | a :: t, lo, hi, hp, hb => by
    rw [List.pairwise_cons] at hp
    have ha := hb a (List.mem_cons_self ..)
    have := dv_deg_pairwise t (a + 1) hi hp.2 fun x hx =>
      ⟨hp.1 x hx, (hb x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [List.length_cons]
    omega

/-- A row has at most `n` entries (copied from `Track4.Sp.Fn.IsautomSg.deg_le`). -/
theorem dv_deg_le {n : Nat} (G : Hex.SparseGraph n) {i : Nat} (hi : i < n) :
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i ≤ n := by
  have hd : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = (G.nbrs ⟨i, hi⟩).size :=
    G.degree_eq_size ⟨i, hi⟩
  rw [hd]
  have hs := G.sorted ⟨i, hi⟩
  have hl := dv_deg_pairwise ((G.nbrs ⟨i, hi⟩).toList.map Fin.val) 0 n
    (List.pairwise_map.2 hs) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨Nat.zero_le _, y.isLt⟩)
  simpa using hl

theorem idx8 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k * BitVec.ofInt 64 ((8 : Nat) : Int) = cellAddr 8 b k := by
  rw [cellAddr, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem o72 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (h i : Nat) (hh : h < qSz.toNat) (hi : i < n) (hqi : Qm h = i) (hn : n < 2 ^ 30)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1))
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.regs.r10 = s.regs.r10 → s'.regs.rdi = s.regs.rdi →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 i →
      s'.regs.rcx.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 G.offsets[i]! →
      s'.regs.r11.toBitVec = BitVec.ofNat 64 (4 * i) → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf
        (if (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0 then 98 else 78)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 72⟩ := by
  have hK : Hd _ := K
  clear K
  obtain ⟨F, hF⟩ := q_load hm hh
  rw [hqi] at hF
  have hr9 := hS.r9
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hr9, hr10, addr72]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show i < 2 ^ 31 by omega)]
  have hdi := dv_deg_le G hi
  obtain ⟨F2, hF2⟩ := d_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF2 ?_
    kaddr
    rw [hS.r14, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i < 2 ^ 31 by omega)]
  obtain ⟨F3, hF3⟩ := v_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF3 ?_
    kaddr
    rw [hS.r13, idx8]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  sym =>
  kstep 2
  tactic =>
  rename_i vb _
  have hvb : vb = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) := by
    vnorm <;> simp
  clear_value vb; subst hvb
  have hz : (BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) == BitVec.zero 64) =
      decide ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0) := by
    by_cases h0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0
    · rw [h0]; rfl
    · rw [decide_eq_false h0]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  have h11 : 0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 (BitVec.ofNat 64 i).toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * i) := by
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide, BitVec.add_zero, BitVec.zero_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact idx_addrK 4 i (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  by_cases h0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; exact h11) (by subst hs; rfl)
    rw [if_pos h0] at this; exact this
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; exact h11) (by subst hs; rfl)
    rw [if_neg h0] at this; exact this

/-- The inner loop's registers (index 82, edge `j` of `[.., E)`, row of `i`, head `h`, tail `t`). -/
structure IL (r sg pd : BitVec 64) (L : SgLoc) (n v0 : Nat) (q : Int) (h i j E t : Nat)
    (s : MachineData) : Prop where
  base : S31 r sg pd L n v0 q s
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1)
  rdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 t
  rax : s.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * j)
  r8 : s.regs.r8.toBitVec = L.e + BitVec.ofNat 64 (4 * E)
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 (4 * i)

theorem IL.of_regs' {r sg pd : BitVec 64} {L : SgLoc} {n v0 : Nat} {q : Int} {h i j E t : Nat}
    {s s' : MachineData} (hI : IL r sg pd L n v0 q h i j E t s)
    (e1 : s'.regs.rbx = s.regs.rbx) (e2 : s'.regs.rbp = s.regs.rbp)
    (e3 : s'.regs.rsp = s.regs.rsp) (e4 : s'.regs.r15 = s.regs.r15) (e5 : s'.regs.r13 = s.regs.r13)
    (e6 : s'.regs.r14 = s.regs.r14) (e7 : s'.regs.r12 = s.regs.r12) (e8 : s'.regs.r9 = s.regs.r9)
    (e9 : s'.df = s.df) (e10 : s'.regs.r10 = s.regs.r10) (e11 : s'.regs.rdi = s.regs.rdi)
    (e12 : s'.regs.rax = s.regs.rax) (e13 : s'.regs.r8 = s.regs.r8) (e14 : s'.regs.r11 = s.regs.r11) :
    IL r sg pd L n v0 q h i j E t s' :=
  ⟨hI.base.of_regs' e1 e2 e3 e4 e5 e6 e7 e8 e9, e10 ▸ hI.r10, e11 ▸ hI.rdi, e12 ▸ hI.rax,
    e13 ▸ hI.r8, e14 ▸ hI.r11⟩

theorem dv_sub_beq_zero {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
  by_cases h : a = c
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he; apply h
    have := congrArg BitVec.toNat he
    simp [BitVec.toNat_sub] at this; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 83 to 87: `w = e[j]`, `rcx = &dist[w]`, `dist[w] == n`? (to 88, else to 94). -/
theorem i83 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (h i j E t : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hj : j < G.neighbors.size)
    (hw : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < n)
    (dw : Nat) (hdw : Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) = dw) (hdwn : dw ≤ n)
    (s : MachineData) (hI : IL r sg pd L n v0 q h i j E t s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', IL r sg pd L n v0 q h i j E t s' →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) →
      s'.regs.rcx.toBitVec = cellAddr 4 pd ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) →
      s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf
        (if dw = n then 88 else 94)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 82⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hI.base
  obtain ⟨F, hF⟩ := e_load hm hj
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hI.rax]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < 2 ^ 31 by omega)]
  clear hF F
  sym =>
  kstep 2
  tactic =>
  obtain ⟨F, hF⟩ := dist_load hm (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (by omega)
  rw [hdw] at hF
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS.rbx, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vt st
  have hvt : vt = BitVec.ofNat 32 dw - BitVec.ofNat 32 n := by
    vnorm
    rw [BitVec.ofInt_natCast, hS.rbp, sw32 (by omega)]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  have hz := dv_sub_beq_zero (a := dw) (c := n) (by omega) (by omega)
  simp only [hz]
  by_cases h0 : dw = n
  · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; vnorm) (by subst hs; kaddr; rw [hS.rbx, idx4]) (by subst hs; rfl)
    rw [if_pos h0] at this; exact this
  · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; vnorm) (by subst hs; kaddr; rw [hS.rbx, idx4]) (by subst hs; rfl)
    rw [if_neg h0] at this; exact this


theorem idx1 (b x : BitVec 64) : b + x * BitVec.ofInt 64 ((1 : Nat) : Int) = b + x := by
  rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 88 to 93: `dist[w] = dist[i] + 1`, `work4[t] = w`, `t + 1`. -/
theorem i88 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (v0 : Nat) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (Q : MachineState → Prop) (vs : Nat → Int)
    (h i j E t w c : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hi : i < n) (hw : w < n)
    (hc : Dm i = c) (hcn : c < n) (ht : t < n) (htq : t < qSz.toNat)
    (s : MachineData) (hI : IL r sg pd L n v0 q h i j E t s)
    (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 w) (hrcx : s.regs.rcx.toBitVec = cellAddr 4 pd w)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', IL r sg pd L n v0 q h i j E (t + 1) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm w ((c + 1 : Nat) : Int)) dcap qSz q
        (upd Qm t w) R)) →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 94⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 88⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hI.base
  obtain ⟨F, hF⟩ := dist_load hm (i := i) (by omega)
  rw [hc] at hF
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS.rbx, hI.r11, idx1]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hF F
  sym =>
  kstep 1
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (c + 1) := by
    vnorm
    rw [BitVec.ofInt_natCast, setWidth_setWidth32, one_add_ofNat32]
  clear_value va; subst hva
  obtain ⟨F, hF⟩ := dist_load hm (i := w) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrcx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm w ((c + 1 : Nat) : Int)) dcap qSz q Qm R) := by
    rw [← hm3]
    refine dist_store' hm (by omega) ?_ ?_
    · kaddr; rw [hrcx]
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32]
      exact toInt_ofNat32 (by omega)
  clear hm3 hF F
  sym =>
  kstep 2
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 32 (t + 1) := by
    vnorm
    rw [hI.rdi, one_add_ofNat32]
  clear_value vd; subst hvd
  have hcx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdi.toNat) = BitVec.ofNat 64 t := by
    rw [u64_ofNat', hI.rdi, signExtend_ofNat32' (by omega)]
  simp only [hcx]
  obtain ⟨F, hF⟩ := q_load hm3' (i := t) htq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS.r9, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm4 : Mem.storeInt _ _ _ _ = m4
  have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd (upd Dm w ((c + 1 : Nat) : Int)) dcap qSz q
      (upd Qm t w) R) := by
    rw [← hm4]
    refine q_store' hm3' htq ?_ ?_
    · kaddr; rw [hS.r9, idx4]
    · vnorm
      rw [hrdx, sw32 (by omega)]
      exact toInt_ofNat32 (by omega)
  clear hm4 hF F
  refine ckpt' fun s' hs => ?_
  refine hK s' ⟨hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl), by subst hs; exact hI.r10, by subst hs; simp, by subst hs; exact hI.rax,
      by subst hs; exact hI.r8, by subst hs; exact hI.r11⟩ (by subst hs; exact hm4')


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 94 to 97: `rax += 4`; `cmp %rax, %r8; jne` (to 82 while `j + 1 < E`, else to 98). -/
theorem i94 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (h i j E t : Nat) (hjE : j < E) (hE : 4 * E < 2 ^ 60)
    (s : MachineData) (hI : IL r sg pd L n v0 q h i j E t s)
    (K : ∀ s', IL r sg pd L n v0 q h i (j + 1) E t s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf
        (if j + 1 < E then 82 else 98)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 94⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hI.base
  sym =>
  kstep 4
  tactic =>
  rename_i x _ v _
  have hx' : x = L.e + BitVec.ofNat 64 (4 * (j + 1)) := by
    vnorm
    rw [hI.rax, show 4 * (j + 1) = 4 * j + 4 by omega, BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
  clear_value x; subst hx'
  have hv : v = L.e + BitVec.ofNat 64 (4 * E) - (L.e + BitVec.ofNat 64 (4 * (j + 1))) := by
    vnorm; rw [hI.r8]
  clear_value v; subst hv
  simp only [cond_z64, addNat_inj (show 4 * E < 2 ^ 64 by omega)
    (show 4 * (j + 1) < 2 ^ 64 by omega)]
  have hI' : ∀ s3 : MachineData, s3.regs.rbx = s.regs.rbx → s3.regs.rbp = s.regs.rbp →
      s3.regs.rsp = s.regs.rsp → s3.regs.r15 = s.regs.r15 → s3.regs.r13 = s.regs.r13 →
      s3.regs.r14 = s.regs.r14 → s3.regs.r12 = s.regs.r12 → s3.regs.r9 = s.regs.r9 →
      s3.df = s.df → s3.regs.r10 = s.regs.r10 → s3.regs.rdi = s.regs.rdi →
      s3.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * (j + 1)) → s3.regs.r8 = s.regs.r8 →
      s3.regs.r11 = s.regs.r11 → IL r sg pd L n v0 q h i (j + 1) E t s3 := by
    intro s3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    exact ⟨hS.of_regs' e1 e2 e3 e4 e5 e6 e7 e8 e9, e10 ▸ hI.r10, e11 ▸ hI.rdi, e12,
      e13 ▸ hI.r8, e14 ▸ hI.r11⟩
  by_cases hlt : j + 1 < E
  · simp only [decide_eq_false (show ¬4 * E = 4 * (j + 1) by omega), Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' _ (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; rfl)
    rw [if_pos hlt] at this; exact this
  · simp only [decide_eq_true (show 4 * E = 4 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' _ (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; rfl)
    rw [if_neg hlt] at this; exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 78 to 81: `rax = &e[v[i]]`, `r8 = &e[v[i] + d[i]]`. -/
theorem o78 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (h i o dg t : Nat) (hE : 4 * (o + dg) < 2 ^ 60)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1))
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 dg) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 o)
    (hr11 : s.regs.r11.toBitVec = BitVec.ofNat 64 (4 * i))
    (K : ∀ s', IL r sg pd L n v0 q h i o (o + dg) t s' → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf 82⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 78⟩ := by
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 4
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 (o + dg) := by
    vnorm; rw [hrdx, hrcx, BitVec.ofNat_add, BitVec.add_comm]
  clear_value vd; subst hvd
  refine ckpt' fun s' hs => ?_
  refine hK s' ⟨hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl), by subst hs; exact hr10, by subst hs; exact hrdi, ?_, ?_,
      by subst hs; exact hr11⟩ (by subst hs; rfl)
  · subst hs; kaddr; rw [hS.r12, hrdx, idx4]; rfl
  · subst hs; kaddr; rw [hS.r12, idx4]; rfl


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 98 to 105: continue (to 71, `r10 = h + 2`) iff `t < n` and `h + 1 < t`, else to 106. -/
theorem e98 (r sg pd : BitVec 64) (L : SgLoc) {n : Nat} (v0 : Nat) (q : Int)
    (Q : MachineState → Prop) (h t : Nat) (hn : n < 2 ^ 30) (ht : t ≤ n)
    (s : MachineData) (hS : S31 r sg pd L n v0 q s)
    (hr10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1)) (hh : h + 1 ≤ n)
    (hrdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 t)
    (K : ∀ s', S31 r sg pd L n v0 q s' → s'.regs.r10.toBitVec = BitVec.ofNat 64 (h + 2) →
      s'.regs.rdi = s.regs.rdi → s'.dmem = s.dmem →
      Eventually (step1 chunk059.toExecutable) Q ⟨s', chunk059.toExecutable.addrOf
        (if t < n ∧ h + 1 < t then 71 else 106)⟩) :
    Eventually (step1 chunk059.toExecutable) Q ⟨s, chunk059.toExecutable.addrOf 98⟩ := by
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n - BitVec.ofNat 32 t := by
    vnorm; rw [hS.rbp, sw32 (by omega), hrdi]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  have hg1 := cond_g32 (BitVec.ofNat 32 n) (BitVec.ofNat 32 t)
  rw [toInt_ofNat32 (show n < 2 ^ 31 by omega), toInt_ofNat32 (show t < 2 ^ 31 by omega)] at hg1
  simp only [u64_ofNat', hS.rbp, hrdi, sw32 (show n < 2 ^ 32 by omega),
    toInt_ofNat32 (show n < 2 ^ 31 by omega), toInt_ofNat32 (show t < 2 ^ 31 by omega), hg1]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 t - BitVec.ofNat 32 (h + 1) := by
    vnorm; rw [hr10, sw32 (by omega), hrdi]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  have hg2 := cond_g32 (BitVec.ofNat 32 t) (BitVec.ofNat 32 (h + 1))
  rw [toInt_ofNat32 (show h + 1 < 2 ^ 31 by omega), toInt_ofNat32 (show t < 2 ^ 31 by omega)] at hg2
  simp only [u64_ofNat', hr10, hrdi, sw32 (show h + 1 < 2 ^ 32 by omega),
    toInt_ofNat32 (show h + 1 < 2 ^ 31 by omega), toInt_ofNat32 (show t < 2 ^ 31 by omega), hg2]
  generalize hb1 : decide ((t : Int) < (n : Int)) = b1
  generalize hb2 : decide (((h + 1 : Nat) : Int) < (t : Int)) = b2
  sym =>
  kstep 2
  tactic =>
  rename_i x _ vb _
  have hx : x = BitVec.ofNat 64 (h + 2) := by
    vnorm; rw [hr10, one_add_ofNat64]
  have hvb : vb = BitVec.ofNat 8 (b1 && b2).toNat := by
    vnorm
    rw [setWidth_replaceLow (w := 64) (n := 8) _ _ (by decide),
      setWidth_replaceLow (w := 64) (n := 8) _ _ (by decide)]
    cases b1 <;> cases b2 <;> rfl
  clear_value x vb; subst hx hvb
  have hc : (t < n ∧ h + 1 < t) ↔ (b1 && b2) = true := by
    rw [← hb1, ← hb2]; simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  have hz : (!(BitVec.ofNat 8 (b1 && b2).toNat == BitVec.zero 8)) = (b1 && b2) := by
    cases b1 <;> cases b2 <;> rfl
  simp only [hz]
  by_cases hb : (b1 && b2) = true
  · simp only [hb, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    rw [if_pos (hc.2 hb)] at this; exact this
  · simp only [Bool.not_eq_true] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl)) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    rw [if_neg (fun h' => by have := hc.1 h'; rw [hb] at this; exact absurd this (by decide))] at this
    exact this

end Track4.Sp.Fn.Distvals
