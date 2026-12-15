import Track4.Sp.Fn.T3Distvals.Fill

/-!
# `t3s_distvals`: the loop head and the row setup (any layout)

`o39` (the loop test: stop iff `n ≤ tail` or `tail ≤ head`), `o44` (dequeue `i`, `next = dist[i] + 1`, the row bounds), `m55` (the mode: `tail - head < 8` to the branchy step at 75, else the branchless one at 59).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

variable [WellFormedLayout dvProg]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 39 to 43: stop (to 89) iff `n ≤ t` or `t ≤ h`, else to 44. -/
theorem o39 (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64)
    (Q : MachineState → Prop) (h t : Nat) (hn : n < 2 ^ 30) (ht : t ≤ n) (hh : h ≤ n)
    (s : MachineData) (hH : H r pd L n q r15 h t s)
    (K : ∀ s', H r pd L n q r15 h t s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ t ∨ t ≤ h then 89 else 44)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 39⟩ := by
  have hK : Hd _ := K
  clear K
  have hrdi := hH.rdi
  have hr10 := hH.r10
  have hrbp := hH.base.rbp
  sym =>
  kstep 2
  tactic =>
  have hI : ∀ s' : MachineData, s'.regs = s.regs → s'.df = s.df → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if n ≤ t ∨ t ≤ h then 89 else 44)⟩ := by
    intro s' e1 e2 e3
    exact hK s' ⟨hH.base.of_regs' (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
      (by rw [e1]) (by rw [e1]) (by rw [e1]) e2, by rw [e1]; exact hr10, by rw [e1]; exact hrdi⟩ e3
  rename_i vt _
  have e1 : BitVec.ofNat 32 s.regs.rdi.toNat = BitVec.ofNat 32 t := by rw [u64_ofNat', hrdi, sw32 (by omega)]
  have e2 : BitVec.ofNat 32 s.regs.rbp.toNat = BitVec.ofNat 32 n := by rw [u64_ofNat', hrbp, sw32 (by omega)]
  have e3 : BitVec.ofNat 32 s.regs.r10.toNat = BitVec.ofNat 32 h := by rw [u64_ofNat', hr10, sw32 (by omega)]
  have hvt : vt = BitVec.ofNat 32 t - BitVec.ofNat 32 n := by
    vnorm; rw [hrdi, hrbp, sw32 (by omega), sw32 (by omega)]
  clear_value vt; subst hvt
  simp only [e1, e2]
  rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  by_cases h1 : n ≤ t
  · simp only [decide_eq_true (show (n : Int) ≤ t by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hI s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    rw [if_pos (Or.inl h1)] at this; exact this
  · simp only [decide_eq_false (show ¬ (n : Int) ≤ t by omega), Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 2
    tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 h - BitVec.ofNat 32 t := by
      vnorm; rw [hrdi, hr10, sw32 (by omega), sw32 (by omega)]
    clear_value vt; subst hvt
    simp only [e1, e3]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    by_cases h2 : t ≤ h
    · simp only [decide_eq_true (show (t : Int) ≤ h by omega), ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt' fun s' hs => ?_
      have := hI s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      rw [if_pos (Or.inr h2)] at this; exact this
    · simp only [decide_eq_false (show ¬ (t : Int) ≤ h by omega), Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt' fun s' hs => ?_
      have := hI s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      rw [if_neg (by omega)] at this; exact this
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 44 to 54: `i = QUEUE[h]`, `h + 1`, `r11d = dist[i] + 1`, `rax = &e[v[i]]`,
`r8 = &e[v[i] + d[i]]`; an empty row goes back to 39, else to 55. -/
theorem o44 (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (Dm : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (Q : MachineState → Prop) (vs : Nat → Int)
    (h t i c : Nat) (hh : h < qSz.toNat) (hi : i < n) (hqi : Qm h = i) (hci : Dm i = c) (hc : c < n)
    (hn : n < 2 ^ 30) (hnd : n ≤ dcap) (hnde : 4 * G.neighbors.size ≤ 2 ^ 40)
    (s : MachineData) (hH : H r pd L n q r15 h t s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd Dm dcap qSz q Qm R))
    (K : ∀ s', B r pd L n q r15 s' → s'.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1) →
      s'.regs.rdi = s.regs.rdi →
      s'.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * G.offsets[i]!) →
      s'.regs.r8.toBitVec = L.e + BitVec.ofNat 64
        (4 * (G.offsets[i]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i)) →
      s'.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (c + 1) → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf
        (if (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0 then 39 else 55)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 44⟩ := by
  have hK : Hd _ := K
  clear K
  have hS := hH.base
  have hr10 := hH.r10
  have hdi := dv_deg_le G hi
  have hoff : G.offsets[i]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i ≤
      G.neighbors.size := by
    have hm1 := G.offset_mono (i := i) (j := i + 1) (by omega) (by omega)
    have hl1 := G.offset_le (i := i + 1) (by omega)
    show G.offsets[i]! + (G.offsets[i + 1]! - G.offsets[i]!) ≤ _
    omega
  obtain ⟨F, hF⟩ := q_load hm hh
  rw [hqi] at hF
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hS.r9, hr10, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [dv_sx4 (show i < 2 ^ 31 by omega)]
  clear hF F
  sym =>
  kstep 1
  tactic =>
  rename_i x10 _
  have hx10 : x10 = BitVec.ofNat 64 (h + 1) := by
    vnorm; rw [hr10]; apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value x10; subst hx10
  obtain ⟨F, hF⟩ := dist_load hm (i := i) (by omega)
  rw [hci] at hF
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
  sym =>
  kstep 1
  tactic =>
  rename_i v11 _
  have hv11 : v11 = BitVec.ofNat 32 (c + 1) := by
    vnorm
    rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value v11; subst hv11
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
  clear hF3 F3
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
  clear hF2 F2
  sym =>
  kstep 3
  tactic =>
  rename_i vd _
  have hvd : vd = BitVec.ofNat 64 (G.offsets[i]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) := by
    vnorm; rw [BitVec.ofNat_add, BitVec.add_comm]
  clear_value vd; subst hvd
  refine ckpt' fun s1 hs1 => ?_
  have hS1 : B r pd L n q r15 s1 := by
    subst hs1; exact hS.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hra1 : s1.regs.rax.toBitVec = L.e + BitVec.ofNat 64 (4 * G.offsets[i]!) := by
    subst hs1; kaddr; rw [hS.r12, idx4, cellAddr]
  have hr81 : s1.regs.r8.toBitVec = L.e + BitVec.ofNat 64
      (4 * (G.offsets[i]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i)) := by
    subst hs1; kaddr; rw [hS.r12, idx4, cellAddr]
  have hr101 : s1.regs.r10.toBitVec = BitVec.ofNat 64 (h + 1) := by subst hs1; rfl
  have hr111 : s1.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (c + 1) := by
    subst hs1; apply BitVec.eq_of_toNat_eq; simp
  have hrdi1 : s1.regs.rdi = s.regs.rdi := by subst hs1; rfl
  have hdm1 : s1.dmem = s.dmem := by subst hs1; rfl
  clear hs1
  sym =>
  kstep 2
  tactic =>
  rename_i v _
  have hv : v = L.e + BitVec.ofNat 64
      (4 * (G.offsets[i]! + (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i)) -
      (L.e + BitVec.ofNat 64 (4 * G.offsets[i]!)) := by
    vnorm; rw [hr81, hra1]
  clear_value v; subst hv
  simp only [cond_z64, addNat_inj (show 4 * (G.offsets[i]! +
    (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) < 2 ^ 64 by omega)
    (show 4 * G.offsets[i]! < 2 ^ 64 by omega)]
  by_cases h0 : (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i = 0
  · simp only [decide_eq_true (show 4 * (G.offsets[i]! +
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) = 4 * G.offsets[i]! by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS1.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; exact hr101) (by subst hs; exact hrdi1) (by subst hs; exact hra1)
      (by subst hs; exact hr81) (by subst hs; exact hr111) (by subst hs; exact hdm1)
    rw [if_pos h0] at this; exact this
  · simp only [decide_eq_false (show ¬ 4 * (G.offsets[i]! +
      (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree i) = 4 * G.offsets[i]! by omega),
      Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hS1.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; exact hr101) (by subst hs; exact hrdi1) (by subst hs; exact hra1)
      (by subst hs; exact hr81) (by subst hs; exact hr111) (by subst hs; exact hdm1)
    rw [if_neg h0] at this; exact this
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 55 to 58: `tail - head < 8` (signed) to the branchy step (75), else to the
branchless one (59). -/
theorem m55 (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64)
    (Q : MachineState → Prop) (h j E t next : Nat)
    (s : MachineData) (hI : IL r pd L n q r15 h j E t next s)
    (K59 : ∀ s', IL r pd L n q r15 h j E t next s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 59⟩)
    (K75 : ∀ s', IL r pd L n q r15 h j E t next s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 75⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 55⟩ := by
  have hK59 : Hd _ := K59
  have hK75 : Hd _ := K75
  clear K59 K75
  sym =>
  kstep 4
  tactic =>
  have hI' : ∀ s' : MachineData, s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.rsp = s.regs.rsp → s'.regs.r15 = s.regs.r15 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r12 = s.regs.r12 → s'.regs.r9 = s.regs.r9 →
      s'.df = s.df → s'.regs.r10 = s.regs.r10 → s'.regs.rdi = s.regs.rdi →
      s'.regs.rax = s.regs.rax → s'.regs.r8 = s.regs.r8 → s'.regs.r11 = s.regs.r11 →
      IL r pd L n q r15 h j E t next s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    exact ⟨hI.base.of_regs' e1 e2 e3 e4 e5 e6 e7 e8 e9, e10 ▸ hI.r10, e11 ▸ hI.rdi, e12 ▸ hI.rax,
      e13 ▸ hI.r8, e14 ▸ hI.r11⟩
  split
  · sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK75 s' (hI' s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; rfl)
    exact this
  · sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK59 s' (hI' s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl))
      (by subst hs; rfl)
    exact this
end Track4.Sp.Fn.Distvals.T3
