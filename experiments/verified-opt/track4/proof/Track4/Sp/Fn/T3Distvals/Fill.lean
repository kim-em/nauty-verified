import Track4.Sp.Fn.T3Distvals.Base

/-!
# `t3s_distvals`: the fill and the queue's start (indices 16 to 38, any layout)

`splat_spec` (16 to 21: `xmm0` = four copies of `n`, `ecx = n & ~3`), `qstep`/`qloop` (the
`movdqu` loop at 22: four cells per iteration), `tstep`/`tloop` (the scalar loop at 27),
`init_spec` (33 to 38: `QUEUE[0] = v0`, `dist[v0] = 0`, head 0, tail 1). `fill_spec`: from 16 to
the loop head (39) with `dist` holding the start state's distances.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Distvals.T3
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn

variable [WellFormedLayout dvProg]
/-- The SSE fill loop (index 22) after `j` blocks of four. -/
structure QL (r pd : BitVec 64) (L : SgLoc) (n : Nat) (q : Int) (r15 : UInt64) (v0 j : Nat)
    (s : MachineData) : Prop where
  base : B r pd L n q r15 s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (4 * j)
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (n / 4))
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0
  xmm : Int.toBytes 16 (BitVec.ofNat 128 s.zmms.zmm0.toNat).toInt = quadB (fun _ => (n : Int)) 0

theorem low32 (z : BitVec 512) (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 128 (BitVec.replaceLow z (BitVec.setWidth 128 x))) = x := by
  rw [setWidth_replaceLow (w := 512) (n := 128) _ _ (by decide)]
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 16 to 21: the splat of `n` into `xmm0`, `eax = 0`, `ecx = n & ~3`, `je` (to 27 if
`n < 4`). -/
theorem splat_spec (r pd : BitVec 64) (L : SgLoc) {n : Nat} (q : Int) (r15 : UInt64) (v0 : Nat)
    (Q : MachineState → Prop) (s : MachineData) (hS : B r pd L n q r15 s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0) (hn : n < 2 ^ 30)
    (K : ∀ s', QL r pd L n q r15 v0 0 s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q
        ⟨s', dvProg.toExecutable.addrOf (if n / 4 = 0 then 27 else 22)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 16⟩ := by
  have hK : Hd _ := K
  clear K
  have hrbp := hS.rbp
  sym =>
  kstep 2
  tactic =>
  sym =>
  kstep 3
  tactic =>
  rename_i v3 _ v1 _
  have hv3 : v3 = 0#32 := by
    vnorm; simp
  have hv1 : v1 = BitVec.ofNat 32 (4 * (n / 4)) := by
    vnorm
    rw [hrbp, show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))) =
      BitVec.ofNat 32 n by apply BitVec.eq_of_toNat_eq; simp <;> omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^32)]
    rw [show 4294967292 % 2 ^ 32 = 4294967292 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * (n / 4) < 2^32)]
    exact and_mask n (by omega)
  clear_value v3 v1; subst hv3 hv1
  sym =>
  kstep 1
  tactic =>
  have hz : (BitVec.ofNat 32 (4 * (n / 4)) == BitVec.zero 32) = decide (n / 4 = 0) := by
    by_cases h0 : n / 4 = 0
    · rw [h0]; rfl
    · rw [decide_eq_false h0]; simp only [beq_eq_false_iff_ne, ne_eq]
      intro he; have := congrArg BitVec.toNat he; simp at this; omega
  have hQ : ∀ s' : MachineData, s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp →
      s'.regs.rsp = s.regs.rsp → s'.regs.r15 = s.regs.r15 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r12 = s.regs.r12 → s'.regs.r9 = s.regs.r9 →
      s'.df = s.df → s'.regs.rsi = s.regs.rsi →
      s'.regs.rax.toBitVec = BitVec.setWidth 64 0#32 →
      s'.regs.rcx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 (4 * (n / 4))) →
      s'.zmms.zmm0 = (BitVec.replaceLow s.zmms.zmm0 (BitVec.setWidth 128 (BitVec.ofNat 32 s.regs.rcx.toNat))).replaceLow
                  ((BitVec.ofNat 128
                        (BitVec.replaceLow s.zmms.zmm0
                            (BitVec.setWidth 128 (BitVec.ofNat 32 s.regs.rcx.toNat))).toNat).shuffleDwords
                    0#8) → QL r pd L n q r15 v0 0 s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    refine ⟨hS.of_regs' e1 e2 e3 e4 e5 e6 e7 e8 e9, ?_, ?_, by rw [e10]; exact hrsi, ?_⟩
    · rw [e11]; rfl
    · rw [e12]; apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [e13]
      vnorm
      rw [setWidth_replaceLow (w := 512) (n := 128) _ _ (by decide)]
      refine splat_bytes _ n (by omega) ?_
      exact (low32 _ _).trans hrcx
  simp only [hz]
  by_cases h0 : n / 4 = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hQ s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_pos h0] at this; exact this
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK s' (hQ s' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)) (by subst hs; rfl)
    rw [if_neg h0] at this; exact this
theorem cf64 (a b : BitVec 64) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  simp only [BitVec.unsigned]; exact cond_b64 a b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- One iteration of the SSE loop (index 22). -/
theorem qstep (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (v0 : Nat) (Q : MachineState → Prop)
    (vs : Nat → Int) (j : Nat) (hj : j < n / 4) (hnd : n ≤ dcap) (hn : n < 2 ^ 30)
    (s : MachineData) (hQ : QL r pd L n q r15 v0 j s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * j) D) dcap qSz q Qm R))
    (K : ∀ s', QL r pd L n q r15 v0 (j + 1) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (j + 1)) D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q
        ⟨s', dvProg.toExecutable.addrOf (if j + 1 < n / 4 then 22 else 27)⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 22⟩ := by
  have hK : Hd _ := K
  clear K
  have hi : 4 * j + 4 ≤ dcap := by omega
  obtain ⟨F, hF⟩ := dist_load16 hm hi
  have hrax := hQ.rax
  have hrcx := hQ.rcx
  have hxmm := hQ.xmm
  have hrbx := hQ.base.rbx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr; rw [hrax, hrbx, idx4]
  case h_len => exact quadB_length _ _
  kstep 0
  tactic =>
  refine ckpt' fun s' hs => ?_
  have hm1 : s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (j + 1)) D) dcap qSz q Qm R) := by
    subst hs
    rw [← fillD_quad]
    refine dist_store16 hm hi (fun _ => (n : Int)) ?_ rfl _ ?_
    · kaddr; rw [hrax, hrbx, idx4]
    · rw [hxmm]; rfl
  have hS' : B r pd L n q r15 s' := by
    subst hs; exact hQ.base.of_regs' rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hra : s'.regs.rax.toBitVec = BitVec.ofNat 64 (4 * j) := by subst hs; exact hrax
  have hrc : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * (n / 4)) := by subst hs; exact hrcx
  have hrs : s'.regs.rsi = s.regs.rsi := by subst hs; rfl
  have hx : Int.toBytes 16 (BitVec.ofNat 128 s'.zmms.zmm0.toNat).toInt = quadB (fun _ => (n : Int)) 0 := by
    subst hs; exact hxmm
  clear hs hm hF
  sym =>
  kstep 2
  tactic =>
  rename_i x _ v _
  have hx' : x = BitVec.ofNat 64 (4 * (j + 1)) := by
    vnorm
    rw [hra]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear_value x; subst hx'
  have hv : v = BitVec.ofNat 64 (4 * (j + 1)) - BitVec.ofNat 64 (4 * (n / 4)) := by
    vnorm; rw [hrc]
  clear_value v; subst hv
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat_toNat_bv, hrc, cf64]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * (j + 1) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 4 * (n / 4) < 2 ^ 64 by omega)]
  have hQ' : ∀ s3 : MachineData, B r pd L n q r15 s3 →
      s3.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (j + 1)) → s3.regs.rcx = s'.regs.rcx →
      s3.regs.rsi = s'.regs.rsi → s3.zmms.zmm0 = s'.zmms.zmm0 → QL r pd L n q r15 v0 (j + 1) s3 := by
    intro s3 e1 e2 e3 e4 e5
    exact ⟨e1, e2, by rw [e3]; exact hrc, by rw [e4, hrs]; exact hQ.rsi, by rw [e5]; exact hx⟩
  by_cases hlt : j + 1 < n / 4
  · simp only [decide_eq_true (show 4 * (j + 1) < 4 * (n / 4) by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s3 hs3 => ?_
    have := hK s3 (hQ' s3 (hS'.of_regs' (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl)
      (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl)
      (by subst hs3; rfl)) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl))
      (by subst hs3; exact hm1)
    rw [if_pos hlt] at this; exact this
  · simp only [decide_eq_false (show ¬ 4 * (j + 1) < 4 * (n / 4) by omega), Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s3 hs3 => ?_
    have := hK s3 (hQ' s3 (hS'.of_regs' (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl)
      (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl)
      (by subst hs3; rfl)) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl) (by subst hs3; rfl))
      (by subst hs3; exact hm1)
    rw [if_neg hlt] at this; exact this
/-- The scalar fill loop (index 27) at `k`. -/
structure TL (r pd : BitVec 64) (L : SgLoc) (n : Nat) (q : Int) (r15 : UInt64) (v0 k : Nat)
    (s : MachineData) : Prop where
  base : B r pd L n q r15 s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 k
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 27 to 32: `k < n`: `dist[k] = n`, back to 27; else to 33. -/
theorem tstep (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (v0 : Nat) (Q : MachineState → Prop)
    (vs : Nat → Int) (k : Nat) (hk : k ≤ n) (hnd : n ≤ dcap) (hn : n < 2 ^ 30)
    (s : MachineData) (hT : TL r pd L n q r15 v0 k s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n k D) dcap qSz q Qm R))
    (K27 : k < n → ∀ s', TL r pd L n q r15 v0 (k + 1) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 1) D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 27⟩)
    (K33 : k = n → ∀ s', TL r pd L n q r15 v0 k s' → s'.dmem = s.dmem →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 33⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 27⟩ := by
  have hK27 : Hd _ := K27
  have hK33 : Hd _ := K33
  clear K27 K33
  have hrax := hT.rax
  have hrbp := hT.base.rbp
  have hrbx := hT.base.rbx
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have e1 : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 k := by rw [u64_ofNat', hrax, sw32 (by omega)]
  have e2 : BitVec.ofNat 32 s.regs.rbp.toNat = BitVec.ofNat 32 n := by rw [u64_ofNat', hrbp, sw32 (by omega)]
  have hvt : vt = BitVec.ofNat 32 k - BitVec.ofNat 32 n := by
    vnorm; rw [hrax, hrbp, sw32 (by omega), sw32 (by omega)]
  clear_value vt; subst hvt
  simp only [e1, e2]
  rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
  by_cases hkn : k = n
  · simp only [decide_eq_true (show (n : Int) ≤ k by omega), ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK33 hkn s' ⟨hT.base.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl), by subst hs; exact hrax, by subst hs; exact hT.rsi⟩ (by subst hs; rfl)
    exact this
  · simp only [decide_eq_false (show ¬ (n : Int) ≤ k by omega), Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F, hF⟩ := dist_load hm (i := k) (by omega)
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq hF ?_
      kaddr
      rw [hrbx, hrax, idx4]
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hm3 : Mem.storeInt _ _ _ _ = m3
    have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (k + 1) D) dcap qSz q Qm R) := by
      rw [← hm3, ← fillD_succ]
      refine dist_store' hm (by omega) ?_ ?_
      · kaddr; rw [hrbx, hrax, idx4]
      · vnorm; rw [hrbp, sw32 (by omega), toInt_ofNat32 (by omega)]
    clear hm3
    sym =>
    kstep 2
    tactic =>
    refine ckpt' fun s' hs => ?_
    have := hK27 (by omega) s' ⟨hT.base.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
      (by subst hs; rfl), ?_, by subst hs; exact hT.rsi⟩ (by subst hs; exact hm3')
    · exact this
    · subst hs; vnorm; rw [hrax]; apply BitVec.eq_of_toNat_eq; simp; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Indices 33 to 38: `work4[0] = v0`, `dist[v0] = 0`, `r10 = 0` (head), `edi = 1` (tail). -/
theorem init_spec (r : BitVec 64) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (pd : BitVec 64) (D : Nat → Int) (dcap : Nat) (qSz q : Int)
    (Qm : Nat → Int) (R : Mem 64 → Prop) (r15 : UInt64) (v0 : Nat) (Q : MachineState → Prop)
    (vs : Nat → Int) (hv0 : v0 < n) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat) (hn : n < 2 ^ 30)
    (s : MachineData) (hT : TL r pd L n q r15 v0 n s)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R))
    (K : ∀ s', H r pd L n q r15 0 1 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (upd (fillD n n D) v0 0) dcap qSz q
        (upd Qm 0 v0) R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 39⟩) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 33⟩ := by
  have hK : Hd _ := K
  clear K
  have hrsi := hT.rsi
  have hrbx := hT.base.rbx
  have hr9 := hT.base.r9
  sym =>
  kstep 1
  tactic =>
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rsi.toNat) = BitVec.ofNat 64 v0 := by
    rw [u64_ofNat', hrsi, signExtend_ofNat32' (by omega)]
  simp only [e1]
  obtain ⟨F, hF⟩ := q_load hm (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hr9]; simp [cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm3 : Mem.storeInt _ _ _ _ = m3
  have hm3' : m3 =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q (upd Qm 0 v0) R) := by
    rw [← hm3]
    refine q_store' hm (i := 0) (show 0 < qSz.toNat by omega) ?_ ?_
    · kaddr; rw [hr9]; simp [cellAddr]
    · vnorm; rw [sw32 (by omega)]; exact toInt_ofNat32 (by omega)
  clear hm3 hF F
  obtain ⟨F, hF⟩ := dist_load hm3' (i := v0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hF ?_
    kaddr
    rw [hrbx, idx4]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hm4 : Mem.storeInt _ _ _ _ = m4
  have hm4' : m4 =⋆ BodyMem r vs ra (DX G sg L pd (upd (fillD n n D) v0 0) dcap qSz q
      (upd Qm 0 v0) R) := by
    rw [← hm4]
    refine dist_store' hm3' (by omega) ?_ ?_
    · kaddr; rw [hrbx, idx4]
    · vnorm
  clear hm4 hF F
  sym =>
  kstep 2
  tactic =>
  refine ckpt' fun s' hs => ?_
  have := hK s' ⟨hT.base.of_regs' (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl) (by subst hs; rfl)
    (by subst hs; rfl), by subst hs; vnorm; simp, by subst hs; vnorm⟩ (by subst hs; exact hm4')
  exact this

section Comp
variable {r : BitVec 64} {ra : Int64} {n : Nat} {G : Hex.SparseGraph n} {sg : BitVec 64}
  {L : SgLoc} {pd : BitVec 64} {D : Nat → Int} {dcap : Nat} {qSz q : Int} {Qm : Nat → Int}
  {R : Mem 64 → Prop} {r15 : UInt64} {v0 : Nat} {Q : MachineState → Prop} {vs : Nat → Int}

/-- The scalar loop from `k` to its exit at 33 (`k = n`). -/
theorem tloop (hnd : n ≤ dcap) (hn : n < 2 ^ 30)
    (K : ∀ s', TL r pd L n q r15 v0 n s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 33⟩) :
    ∀ d k (s : MachineData), n - k = d → k ≤ n → TL r pd L n q r15 v0 k s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n k D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 27⟩ := by
  intro d
  induction d with
  | zero =>
    intro k s hd hk hT hm
    refine tstep r ra G sg L pd D dcap qSz q Qm R r15 v0 Q vs k hk hnd hn s hT hm
      (fun h => by omega) fun hkn s' hT' e' => ?_
    subst hkn
    exact K s' hT' (e' ▸ hm)
  | succ d ih =>
    intro k s hd hk hT hm
    refine tstep r ra G sg L pd D dcap qSz q Qm R r15 v0 Q vs k hk hnd hn s hT hm
      (fun hlt s' hT' hm' => ih (k + 1) s' (by omega) (by omega) hT' hm') fun hkn => by omega

/-- The SSE loop from block `j` to the scalar loop at 27. -/
theorem qloop (hnd : n ≤ dcap) (hn : n < 2 ^ 30)
    (K : ∀ s', TL r pd L n q r15 v0 (4 * (n / 4)) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (n / 4)) D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 27⟩) :
    ∀ d j (s : MachineData), n / 4 - j = d → j < n / 4 → QL r pd L n q r15 v0 j s →
      (s.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * j) D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 22⟩ := by
  intro d
  induction d with
  | zero => intro j s hd hj; omega
  | succ d ih =>
    intro j s hd hj hQ hm
    refine qstep r ra G sg L pd D dcap qSz q Qm R r15 v0 Q vs j hj hnd hn s hQ hm fun s' hQ' hm' => ?_
    by_cases hlt : j + 1 < n / 4
    · rw [if_pos hlt]; exact ih (j + 1) s' (by omega) hlt hQ' hm'
    · rw [if_neg hlt]
      have e : j + 1 = n / 4 := by omega
      rw [e] at hQ' hm'
      exact K s' ⟨hQ'.base, hQ'.rax, hQ'.rsi⟩ hm'

/-- **The fill and the queue's start**: from 16 to the loop head (39), head 0, tail 1, `dist` the
start state's distances, the queue's first cell `v0`. -/
theorem fill_spec (hv0 : v0 < n) (hnd : n ≤ dcap) (hnq : n ≤ qSz.toNat) (hn : n < 2 ^ 30)
    (K : ∀ s' Qm', H r pd L n q r15 0 1 s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd
        (distF n (NautyVerified.Proofs.Sparse.Distvals.start n v0).dist D) dcap qSz q Qm' R)) →
      QOk Qm' (NautyVerified.Proofs.Sparse.Distvals.start n v0).queue
        (NautyVerified.Proofs.Sparse.Distvals.start n v0).tail →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 39⟩)
    (s : MachineData) (hS : B r pd L n q r15 s)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 v0)
    (hm : s.dmem =⋆ BodyMem r vs ra (DX G sg L pd D dcap qSz q Qm R)) :
    Eventually (step1 dvProg.toExecutable) Q ⟨s, dvProg.toExecutable.addrOf 16⟩ := by
  have k33 : ∀ s', TL r pd L n q r15 v0 n s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n n D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 33⟩ :=
    fun s' hT hm' => init_spec r ra G sg L pd D dcap qSz q Qm R r15 v0 Q vs hv0 hnd hnq hn s' hT hm'
      fun s2 hH hm2 => K s2 _ hH (by rw [← init_dist hv0]; exact hm2) (init_q (by omega) Qm)
  have k27 : ∀ s', TL r pd L n q r15 v0 (4 * (n / 4)) s' →
      (s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (n / 4)) D) dcap qSz q Qm R)) →
      Eventually (step1 dvProg.toExecutable) Q ⟨s', dvProg.toExecutable.addrOf 27⟩ :=
    fun s' hT hm' => tloop hnd hn k33 _ _ s' rfl (by omega) hT hm'
  refine splat_spec r pd L q r15 v0 Q s hS hrcx hrsi hn fun s' hQ e' => ?_
  by_cases h0 : n / 4 = 0
  · rw [if_pos h0]
    have hm' : s'.dmem =⋆ BodyMem r vs ra (DX G sg L pd (fillD n (4 * (n / 4)) D) dcap qSz q Qm R) := by
      rw [h0, Nat.mul_zero, fillD_zero, e']; exact hm
    exact k27 s' ⟨hQ.base, by rw [hQ.rax, h0], hQ.rsi⟩ hm'
  · rw [if_neg h0]
    exact qloop hnd hn k27 _ 0 s' rfl (by omega) hQ (by rw [Nat.mul_zero, fillD_zero, e']; exact hm)

end Comp

end Track4.Sp.Fn.Distvals.T3
