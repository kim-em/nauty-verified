import Track4.Sp.Fn.T3Distvals.Seg

/-!
# `t3s_distvals`: the two edge steps (any layout)

`b59`: the branchless step (`QUEUE[t] = k`, `dist[k] = (dist[k] = n ? next : dist[k])` and `t += (dist[k] = n)` unconditionally). `j75`: gcc's branchy step. Both stop at `t = n` (to 89) and end in the same form: `dist` updated at `k` to `if dist[k] = n then next else dist[k]`, the new tail, the queue kept below the old tail and holding `k` at it for a new vertex. `e70`, `e83`, `e85`: the step tails.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

variable [WellFormedLayout dvProg]
theorem sw_sw (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem rl1 : (0#64).replaceLow (BitVec.ofNat 8 1) = 1#64 := by decide
theorem rl0 : (0#64).replaceLow (BitVec.ofNat 8 0) = 0#64 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 70 to 74 (and 83 to 88 of the branchy step: the same code shape): `t ≥ n` to 89,
else `rax ≠ r8` to the loop at `L` (59), else to 39. -/
theorem e70 (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64)
    (Q : MachineState → Prop) (h j E t next : Nat) (hn : n < 2 ^ 30) (hjE : j < E)
    (hE : 4 * E < 2 ^ 60) (ht : t ≤ n)
    (s : MachineData) (hI : IL r pd L n q r15 h (j + 1) E t next s)
    (K : ∀ s', IL r pd L n q r15 h (j + 1) E t next s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ t then 89 else if j + 1 < E then 59 else 39)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 70⟩ := by
  have hK : Hd _ := K
  clear K
  have hrdi := hI.rdi
  have hrbp := hI.base.rbp
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have e1 : BitVec.ofNat 32 s.regs.rdi.toNat = BitVec.ofNat 32 t := by rw [u64_ofNat', hrdi, sw32 (by omega)]
  have e2 : BitVec.ofNat 32 s.regs.rbp.toNat = BitVec.ofNat 32 n := by rw [u64_ofNat', hrbp, sw32 (by omega)]
  have hvt : vt = BitVec.ofNat 32 t - BitVec.ofNat 32 n := by
    vnorm; rw [hrdi, hrbp, sw32 (by omega), sw32 (by omega)]
  clear_value vt; subst hvt
  simp only [e1, e2]
  rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  have hI' : ∀ s' : MachineData, s'.regs = s.regs → s'.df = s.df → IL r pd L n q r15 h (j + 1) E t next s' := by
    intro s' e1 e2
    exact ⟨hI.base.of_regs' (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
      (by rw [e1]) (by rw [e1]) (by rw [e1]) e2, by rw [e1]; exact hI.r10, by rw [e1]; exact hI.rdi,
      by rw [e1]; exact hI.rax, by rw [e1]; exact hI.r8, by rw [e1]; exact hI.r11⟩
  by_cases h1 : n ≤ t
  · simp only [decide_eq_true (show (n : Int) ≤ t by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_pos h1] at this; exact this
  · simp only [decide_eq_false (show ¬ (n : Int) ≤ t by omega), Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 2
    tactic =>
    rename_i v _
    have hv : v = L.e + BitVec.ofNat 64 (4 * E) - (L.e + BitVec.ofNat 64 (4 * (j + 1))) := by
      vnorm; rw [hI.r8, hI.rax]
    clear_value v; subst hv
    simp only [cond_z64, addNat_inj (show 4 * E < 2 ^ 64 by omega)
      (show 4 * (j + 1) < 2 ^ 64 by omega)]
    by_cases hlt : j + 1 < E
    · simp only [decide_eq_false (show ¬4 * E = 4 * (j + 1) by omega), Bool.not_false, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt' fun s' hs => ?_
      have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
      rw [if_neg h1, if_pos hlt] at this; exact this
    · simp only [decide_eq_true (show 4 * E = 4 * (j + 1) by omega), Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      refine ckpt' fun s' hs => ?_
      have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
      rw [if_neg h1, if_neg hlt] at this; exact this

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Indices 59 to 74, the branchless edge step: `k = e[j]`, `QUEUE[t] = k`,
`dist[k] = (dist[k] = n ? next : dist[k])`, `t += (dist[k] = n)`; then `t ≥ n` to 89, the next
edge (59) or the loop head (39). -/
theorem b59 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (Q : MachineState → Prop) (vs : Nat → Int)
    (h j E t next dw : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hj : j < G.neighbors.size)
    (hjE : j < E) (hE : 4 * E < 2 ^ 60)
    (hw : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < n)
    (hdw : Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) = dw) (hdwn : dw ≤ n)
    (ht : t < n) (htq : t < qSz.toNat) (hnext : next < 2 ^ 31)
    (s : MachineData) (hI : IL r pd L n q r15 h j E t next s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s' Qm', IL r pd L n q r15 h (j + 1) E (if dw = n then t + 1 else t) next s' →
      (∀ p < t, Qm' p = Qm p) →
      (dw = n → Qm' t = ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)) →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)
          ((if dw = n then next else dw : Nat) : Int)) dcap qSz q Qm' R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ (if dw = n then t + 1 else t) then 89 else if j + 1 < E then 59 else 39)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 59⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hI.base
  have hrax := hI.rax
  have hrdi := hI.rdi
  obtain ⟨F, hF⟩ := e_load hm hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < 2 ^ 31 by omega)]
  clear hF F
  sym =>
  kstep 1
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
  clear hF F
  obtain ⟨F, hF⟩ := q_load hm (i := t) htq
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS.r9, hrdi, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q
      (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by
    rw [← hm3]
    refine q_store' hm htq ?_ ?_
    · kaddr; rw [hS.r9, hrdi, idx4]
    · vnorm; rw [sw32 (by omega)]; exact toInt_ofNat32 (by omega)
  clear hm3 hF F
  rename_i x _
  have hx : x = L.e + BitVec.ofNat 64 (4 * (j + 1)) := by
    vnorm
    rw [hrax, show 4 * (j + 1) = 4 * j + 4 by omega, BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
  clear_value x; subst hx
  refine ckpt' fun s1 hs1 => ?_
  have hS1 : B r pd L n q r15 s1 := by
    subst hs1; exact hS.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hra1 : s1.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * (j + 1)) := by subst hs1; rfl
  have hrc1 : s1.regs.rcx.toBitVec =
      BitVec.ofNat 64 ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) := by subst hs1; rfl
  have hrd1 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 dw := by
    subst hs1; show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 ↑dw)))) = _
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp
  have hrdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 t := by subst hs1; exact hrdi
  have hr81 : s1.regs.r8 = s.regs.r8 := by subst hs1; rfl
  have hr101 : s1.regs.r10 = s.regs.r10 := by subst hs1; rfl
  have hr111 : s1.regs.r11 = s.regs.r11 := by subst hs1; rfl
  have hm1 : s1.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q
      (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by subst hs1; exact hm3'
  clear hs1 hm3' hm
  sym =>
  kstep 3
  tactic =>
  rename_i vsi _ vc st vd
  have hvsi : vsi = 0#32 := by vnorm; simp
  have hvc : vc = BitVec.ofNat 32 dw - BitVec.ofNat 32 n := by
    vnorm; rw [hrd1, hS1.rbp, sw32 (by omega)]
  have hz := dv_sub_beq_zero (a := dw) (c := n) (by omega) (by omega)
  have hvd : vd = BitVec.ofNat 32 (if dw = n then next else dw) := by
    simp (config := { zetaDelta := true }) only [hvc, hz]
    vnorm
    rw [hrd1]
    by_cases h0 : dw = n
    · simp only [decide_eq_true h0, ↓reduceIte, if_pos h0]; rw [hr111]; exact hI.r11
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, if_neg h0]
  clear_value vsi vc vd; subst hvsi hvc hvd
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  obtain ⟨F, hF⟩ := dist_load hm1 (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS1.rbx, hrc1, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm4 : Mem.storeInt _ _ _ _ = m4
  have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd
      (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)
        ((if dw = n then next else dw : Nat) : Int)) dcap qSz q
      (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by
    rw [← hm4]
    refine dist_store' hm1 (by omega) ?_ ?_
    · kaddr; rw [hS1.rbx, hrc1, idx4]
    · vnorm
      have : (if dw = n then next else dw) < 2 ^ 31 := by split <;> omega
      rw [sw_sw]; exact toInt_ofNat32 this
  clear hm4 hF F
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 64 (if dw = n then t + 1 else t) := by
    vnorm
    rw [hrdi1]
    by_cases h0 : dw = n
    · simp only [decide_eq_true h0, if_pos h0, Bool.toNat_true, rl1]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · simp only [decide_eq_false h0, if_neg h0, Bool.toNat_false, rl0]
      apply BitVec.eq_of_toNat_eq; simp
  clear_value vt; subst hvt
  have ht' : (if dw = n then t + 1 else t) ≤ n := by split <;> omega
  refine ckpt' fun s2 hs2 => ?_
  have hI2 : IL r pd L n q r15 h (j + 1) E (if dw = n then t + 1 else t) next s2 := by
    subst hs2
    exact ⟨hS1.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl, by rw [hr101]; exact hI.r10, rfl,
      hra1, by rw [hr81]; exact hI.r8, by rw [hr111]; exact hI.r11⟩
  have hm2 : s2.dmem =⋆ BodyMem r vs ra (DX G sg L pd
      (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)
        ((if dw = n then next else dw : Nat) : Int)) dcap qSz q
      (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by
    subst hs2; exact hm4'
  have hkeep : ∀ p < t, upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) p = Qm p := by
    intro p hp; simp only [upd]; rw [if_neg (by omega)]
  have hnew : dw = n → upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) t =
      ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int) := fun _ => by simp [upd]
  clear hs2 hm4' hm1
  exact e70 r pd L q r15 Q h j E _ next hn hjE hE ht' s2 hI2 fun s3 hI3 e3 =>
    hK s3 _ hI3 hkeep hnew (e3 ▸ hm2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 85 to 88: `rax ≠ r8` to 75, else to 39. -/
theorem e85 (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64)
    (Q : MachineState → Prop) (h j E t next : Nat) (hjE : j < E) (hE : 4 * E < 2 ^ 60)
    (s : MachineData) (hI : IL r pd L n q r15 h (j + 1) E t next s)
    (K : ∀ s', IL r pd L n q r15 h (j + 1) E t next s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if j + 1 < E then 75 else 39)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 85⟩ := by
  have hK : Hd _ := K
  clear K
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = L.e + BitVec.ofNat 64 (4 * E) - (L.e + BitVec.ofNat 64 (4 * (j + 1))) := by
    vnorm; rw [hI.r8, hI.rax]
  clear_value v; subst hv
  simp only [cond_z64, addNat_inj (show 4 * E < 2 ^ 64 by omega)
    (show 4 * (j + 1) < 2 ^ 64 by omega)]
  have hI' : ∀ s' : MachineData, s'.regs = s.regs → s'.df = s.df → IL r pd L n q r15 h (j + 1) E t next s' := by
    intro s' e1 e2
    exact ⟨hI.base.of_regs' (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
      (by rw [e1]) (by rw [e1]) (by rw [e1]) e2, by rw [e1]; exact hI.r10, by rw [e1]; exact hI.rdi,
      by rw [e1]; exact hI.rax, by rw [e1]; exact hI.r8, by rw [e1]; exact hI.r11⟩
  by_cases hlt : j + 1 < E
  · simp only [decide_eq_false (show ¬4 * E = 4 * (j + 1) by omega), Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_pos hlt] at this; exact this
  · simp only [decide_eq_true (show 4 * E = 4 * (j + 1) by omega), Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_neg hlt] at this; exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 83 and 84: `t ≥ n` to 89, else to 85. -/
theorem e83 (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64)
    (Q : MachineState → Prop) (h j E t next : Nat) (hn : n < 2 ^ 30) (ht : t ≤ n)
    (s : MachineData) (hI : IL r pd L n q r15 h (j + 1) E t next s)
    (K : ∀ s', IL r pd L n q r15 h (j + 1) E t next s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ t then 89 else 85)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 83⟩ := by
  have hK : Hd _ := K
  clear K
  have hrdi := hI.rdi
  have hrbp := hI.base.rbp
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have e1 : BitVec.ofNat 32 s.regs.rdi.toNat = BitVec.ofNat 32 t := by rw [u64_ofNat', hrdi, sw32 (by omega)]
  have e2 : BitVec.ofNat 32 s.regs.rbp.toNat = BitVec.ofNat 32 n := by rw [u64_ofNat', hrbp, sw32 (by omega)]
  have hvt : vt = BitVec.ofNat 32 t - BitVec.ofNat 32 n := by
    vnorm; rw [hrdi, hrbp, sw32 (by omega), sw32 (by omega)]
  clear_value vt; subst hvt
  simp only [e1, e2]
  rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  have hI' : ∀ s' : MachineData, s'.regs = s.regs → s'.df = s.df → IL r pd L n q r15 h (j + 1) E t next s' := by
    intro s' e1 e2
    exact ⟨hI.base.of_regs' (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
      (by rw [e1]) (by rw [e1]) (by rw [e1]) e2, by rw [e1]; exact hI.r10, by rw [e1]; exact hI.rdi,
      by rw [e1]; exact hI.rax, by rw [e1]; exact hI.r8, by rw [e1]; exact hI.r11⟩
  by_cases h1 : n ≤ t
  · simp only [decide_eq_true (show (n : Int) ≤ t by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_pos h1] at this; exact this
  · simp only [decide_eq_false (show ¬ (n : Int) ≤ t by omega), Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hI' s' (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_neg h1] at this; exact this

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Indices 75 to 88, the branchy edge step (gcc's): `k = e[j]`; if `dist[k] = n`:
`dist[k] = next`, `QUEUE[t] = k`, `t + 1` and `t ≥ n` to 89; then the next edge (75) or the loop
head (39). -/
theorem j75 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (Q : MachineState → Prop) (vs : Nat → Int)
    (h j E t next dw : Nat) (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hj : j < G.neighbors.size)
    (hjE : j < E) (hE : 4 * E < 2 ^ 60)
    (hw : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < n)
    (hdw : Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) = dw) (hdwn : dw ≤ n)
    (ht : t < n) (htq : t < qSz.toNat) (hnext : next < 2 ^ 31)
    (s : MachineData) (hI : IL r pd L n q r15 h j E t next s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s' Qm', IL r pd L n q r15 h (j + 1) E (if dw = n then t + 1 else t) next s' →
      (∀ p < t, Qm' p = Qm p) →
      (dw = n → Qm' t = ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j : Int)) →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)
          ((if dw = n then next else dw : Nat) : Int)) dcap qSz q Qm' R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ (if dw = n then t + 1 else t) then 89 else if j + 1 < E then 75 else 39)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 75⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hI.base
  have hrax := hI.rax
  have hrdi := hI.rdi
  obtain ⟨F, hF⟩ := e_load hm hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrax]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j < 2 ^ 31 by omega)]
  clear hF F
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hx : x = L.e + BitVec.ofNat 64 (4 * (j + 1)) := by
    vnorm
    rw [hrax, show 4 * (j + 1) = 4 * j + 4 by omega, BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
  clear_value x; subst hx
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
  clear hF F
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 dw - BitVec.ofNat 32 n := by
    vnorm
    rw [BitVec.ofInt_natCast, hS.rbp, sw32 (by omega)]
  clear_value vt; subst hvt
  sym =>
  kstep 1
  tactic =>
  have hz := dv_sub_beq_zero (a := dw) (c := n) (by omega) (by omega)
  simp only [hz]
  have hIa : ∀ s' : MachineData, s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.rsp = s.regs.rsp → s'.regs.r15 = s.regs.r15 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r12 = s.regs.r12 → s'.regs.r9 = s.regs.r9 →
      s'.df = s.df → s'.regs.r10 = s.regs.r10 → s'.regs.rdi = s.regs.rdi →
      s'.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * (j + 1)) → s'.regs.r8 = s.regs.r8 →
      s'.regs.r11 = s.regs.r11 → IL r pd L n q r15 h (j + 1) E t next s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    exact ⟨hS.of_regs' e1 e2 e3 e4 e5 e6 e7 e8 e9, e10 ▸ hI.r10, e11 ▸ hI.rdi, e12,
      e13 ▸ hI.r8, e14 ▸ hI.r11⟩
  by_cases h0 : dw = n
  · simp only [decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    subst h0
    obtain ⟨F, hF⟩ := dist_load hm (i := (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      rw [hS.rbx, idx4]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hm3 : Mem.storeInt _ _ _ _ = m3
    have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (next : Int)) dcap qSz q Qm R) := by
      rw [← hm3]
      refine dist_store' hm (by omega) ?_ ?_
      · kaddr; rw [hS.rbx, idx4]
      · vnorm; rw [hI.r11]; exact toInt_ofNat32 hnext
    clear hm3 hF F
    obtain ⟨F, hF⟩ := q_load hm3' (i := t) htq
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      rw [hS.r9, hrdi, idx4]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hm4 : Mem.storeInt _ _ _ _ = m4
    have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (next : Int)) dcap qSz q
        (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by
      rw [← hm4]
      refine q_store' hm3' htq ?_ ?_
      · kaddr; rw [hS.r9, hrdi, idx4]
      · vnorm; rw [sw32 (by omega)]; exact toInt_ofNat32 (by omega)
    clear hm4 hF F hm3'
    sym =>
    kstep 1
    tactic =>
    refine ckpt' fun s2 hs2 => ?_
    have hI2 : IL r pd L dw q r15 h (j + 1) E (t + 1) next s2 := by
      subst hs2
      exact ⟨hS.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl, hI.r10,
        by vnorm; rw [hrdi]; apply BitVec.eq_of_toNat_eq; simp; omega, rfl, hI.r8, hI.r11⟩
    have hm2 : s2.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (upd Dm ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j) (next : Int)) dcap qSz q
        (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) R) := by
      subst hs2; exact hm4'
    clear hs2 hm4'
    refine e83 r pd L q r15 Q h j E (t + 1) next hn (by omega) s2 hI2 fun s3 hI3 e3 => ?_
    have hK' := hK s3 (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j))
      (by rw [if_pos rfl]; exact hI3) (fun p hp => by simp only [upd]; rw [if_neg (by omega)])
      (fun _ => by simp [upd]) (by rw [if_pos rfl]; exact e3 ▸ hm2)
    simp only [if_pos rfl, ite_true] at hK'
    by_cases hnt : dw ≤ t + 1
    · rw [if_pos hnt] at hK' ⊢; exact hK'
    · rw [if_neg hnt] at hK' ⊢
      exact e85 r pd L q r15 Q h j E (t + 1) next hjE hE s3 hI3 fun s4 hI4 e4 => by
        have := hK s4 (upd Qm t ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j))
          (by rw [if_pos rfl]; exact hI4) (fun p hp => by simp only [upd]; rw [if_neg (by omega)])
          (fun _ => by simp [upd]) (by rw [if_pos rfl]; exact e4 ▸ e3 ▸ hm2)
        simp only [if_pos rfl, ite_true, if_neg hnt] at this
        exact this
  · simp only [decide_eq_false h0, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s2 hs2 => ?_
    have hI2 := hIa s2 (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl)
      (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl)
      (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl)
    have e2 : s2.dmem = s.dmem := by subst hs2; rfl
    clear hs2
    refine e85 r pd L q r15 Q h j E t next hjE hE s2 hI2 fun s3 hI3 e3 => ?_
    have := hK s3 Qm (by rw [if_neg h0]; exact hI3) (fun _ _ => rfl) (fun h' => absurd h' h0)
      (by rw [if_neg h0, upd_same hdw]; exact e3 ▸ e2 ▸ hm)
    simp only [if_neg h0, if_neg (show ¬ n ≤ t by omega)] at this
    exact this

end Track4.Sp.Fn.Distvals.T3
