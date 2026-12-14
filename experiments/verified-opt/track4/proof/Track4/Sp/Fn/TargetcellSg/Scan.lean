import Track4.Sp.Fn.TargetcellSg.ScanPure

/-!
# `targetcell_sg`: the cell scan (chunk 52 indices 124–148)

From `L4097d0` (index 130, position `i < n`, `k` cells) to `L409807` (index 149): a trivial
cell (`level ≥ ptn[i]`, indices 124–129) sets `nntcell[lab[i]] = n`; a nontrivial one
(134–148) stores `START[k] = i`, runs the inner loop (136–141) setting `nntcell[lab[j]] = k`
while `level < ptn[j]`, then `SIZE[k] = j + 1 - i`. `MI` follows Bestcell.Model's `cellRun`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (SgLoc HeapS NausparseF nausparseR)
open Track4.Targetcell (sep_at_eq')
open NautyVerified.Proofs.Sparse.Bestcell (Cells cellStep)

section
attribute [local instance] chunk052_layout

variable {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
  (M : Nat) (R : Mem 64 → Prop) (b : NausparseF → Int) (bs : List UInt8) (vs : Nat → Int)

/-- The memory in the scan. -/
def SMem (W1 W2 : Nat → Int) (s : MachineData) : Prop :=
  s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
    (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) (HeapS ⋆ R))

/-- The registers in the scan, with `k` cells found. -/
structure SR (k : Nat) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  r13 : s.regs.r13.toBitVec = lab
  r12 : s.regs.r12.toBitVec = ptn
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  rbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  r8 : s.regs.r8.toBitVec = BitVec.ofInt 64 (b .work1)
  rbp : s.regs.rbp.toBitVec = BitVec.ofInt 64 (b .work2)
  r15 : s.regs.r15.toBitVec = BitVec.ofInt 64 (b .work1) + BitVec.ofNat 64 (4 * (n / 2))
  r14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 k

theorem sx4S {v : Nat} (h : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (v : Int)))) =
      BitVec.ofNat 64 v := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, Track4.Fn.signExtend_ofNat32 h]

theorem sw32 (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem dm4S : BitVec.ofInt 64 (Int64.toInt (-4)) = -4#64 := by decide

theorem mulcS (c k : Nat) : BitVec.ofNat 64 c * BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 (k * c) := by
  rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_comm]

theorem st1V {m m' : Mem 64} {r : BitVec 64} {F : Mem 64 → Prop} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) {a : BitVec 64} {v v' : Int} (hV : m.storeInt a 4 v = m')
    (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work1)) i) (hv : v = v') :
    m' =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n (upd W1 i v') W2) F) :=
  hV ▸ sm_st1 h hi ha hv

theorem st2V {m m' : Mem 64} {r : BitVec 64} {F : Mem 64 → Prop} {W1 W2 : Nat → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F))
    {i : Nat} (hi : i < n) {a : BitVec 64} {v v' : Int} (hV : m.storeInt a 4 v = m')
    (ha : a = cellAddr 4 (BitVec.ofInt 64 (b .work2)) i) (hv : v = v') :
    m' =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 (upd W2 i v')) F) :=
  hV ▸ sm_st2 h hi ha hv

/-- `L4097d0` (index 130): position `i < n`, `k` cells. -/
def Head (i k : Nat) (st : MachineState) : Prop :=
  st.pc = A 130 ∧ i < n ∧ SR (n := n) t lab ptn level b k st.data ∧
    st.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 i ∧
    ∃ W1 W2 c, MI n labv ptnv level i k W1 W2 c ∧
      SMem t ra G sg L lab ptn labv ptnv level hint M R b bs vs W1 W2 st.data

/-- `L4097e0` (index 136): position `j` of the nontrivial cell from `i`, the `k`-th. -/
def Inner (i k j : Nat) (st : MachineState) : Prop :=
  st.pc = A 136 ∧ i ≤ j ∧ j < n ∧ (∀ l, i ≤ l → l < j → level < ptnv[l]!) ∧
    level < ptnv[i]! ∧ SR (n := n) t lab ptn level b k st.data ∧
    st.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 i ∧
    st.data.regs.rdi.toBitVec = BitVec.ofNat 64 k ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 j ∧
    ∃ W1 W2 c, MI n labv ptnv level i k W1 W2 c ∧ W1 k = i ∧
      (∀ p, i ≤ p → p < j → W2 labv[p]! = k) ∧
      SMem t ra G sg L lab ptn labv ptnv level hint M R b bs vs W1 W2 st.data

/-- `L409807` (index 149): the scan done, `k` cells. -/
def Exit (st : MachineState) : Prop :=
  st.pc = A 149 ∧ ∃ k, SR (n := n) t lab ptn level b k st.data ∧
    ∃ W1 W2 c, MI n labv ptnv level n k W1 W2 c ∧
      SMem t ra G sg L lab ptn labv ptnv level hint M R b bs vs W1 W2 st.data

theorem mi_cast {i i' k : Nat} {W1 W2 : Nat → Int} {c : Cells} (e : i = i')
    (h : MI n labv ptnv level i k W1 W2 c) : MI n labv ptnv level i' k W1 W2 c := e ▸ h

/-- A `START` write at `k` keeps `MI`. -/
theorem mi_upd1 {i k : Nat} {W1 W2 : Nat → Int} {c : Cells} {v : Int}
    (h : MI n labv ptnv level i k W1 W2 c) (hk : k < n / 2) :
    MI n labv ptnv level i k (upd W1 k v) W2 c :=
  ⟨h.good, h.run, h.first, h.size, fun j hj => by simp only [upd]; rw [if_neg (by omega)]; exact h.starts j hj,
    fun j hj => by simp only [upd]; rw [if_neg (by omega)]; exact h.sizes j hj, h.nnt⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 130: `ptn[i]` against `level`; a trivial cell (indices 124–129) or the start of a
nontrivial one (134–135). -/
theorem h130 (Q : MachineState → Prop) (i k : Nat) (s : MachineData)
    (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (h : Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k ⟨s, A 130⟩)
    (KH : ∀ st, Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs (i + 1) k st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KE : ∀ st, Exit t ra G sg L lab ptn labv ptnv level hint M R b bs vs st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KI : ∀ st, Inner t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k i st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 130⟩ := by
  obtain ⟨-, hi, hr, hsi, W1, W2, c, hmi, hm⟩ := h
  have hok := xpart_ok hm
  have hps := hok.ptnSmall i hi
  have hls := hok.labSmall i hi
  obtain ⟨Fp, hp⟩ := xptn_load hm hi
  obtain ⟨Fl, hl⟩ := xlab_load hm hi
  sym =>
  kstep 2
  tactic =>
  simp only [ofNat32_toNat', hsi, Track4.Fn.signExtend_ofNat32 (show i < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [hr.r12, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : (st.sf == st.of) = decide (ptnv[i]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat', hr.rdx, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      toInt_ofInt32_nat hps, toInt_ofNat32 hlv, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : ptnv[i]! ≤ level
  · simp only [hle, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    kstep 2
    case h_mem => tactic =>
      refine sep_at_eq' hl ?_
      kaddr
      rw [hr.r13, mulcS]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    simp only [arrInt, sx4S (show labv[i]! < 2 ^ 31 by omega)]
    sym =>
    kstep 1
    tactic =>
    rename_i va sa
    have hva : va = BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat]
      bv_omega
    clear_value va; subst hva
    obtain ⟨F2, h2⟩ := sm_ld2 hm (i := labv[i]!) hls
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' h2 ?_
      kaddr
      rw [hr.rbp, mulcS]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hV : Mem.storeInt _ _ _ _ = dm
    have hm2 := st2V (h := hm) (i := labv[i]!) (hi := hls) (hV := hV)
      (ha := by kaddr; rw [hr.rbp, mulcS]; rfl)
      (v' := (n : Int)) (hv := by rw [ofNat32_toNat', hr.rbx, toInt_ofNat32 (by omega)])
    clear hV h2 F2 hp Fp hl Fl
    have hmi2 := mi_single hok hmi hi hle
    sym =>
    kstep 1
    tactic =>
    refine gen_status _ _ fun st2 hst2 => ?_
    simp only at hst2 ⊢
    have hcnd2 : ((st2.sf != st2.of) || st2.zf) = decide (n ≤ i + 1) := by
      rw [← hst2]
      try simp only
      rw [cond_le32]
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32,
        hr.rbx, toInt_ofNat32 (show n < 2 ^ 31 by omega),
        toInt_ofNat32 (show i + 1 < 2 ^ 31 by omega), Int.ofNat_le]
    sym => kstep 1; tactic =>
    simp only [hcnd2]
    by_cases hin : n ≤ i + 1
    · simp only [hin, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      have e : i + 1 = n := by omega
      rw [e] at hmi2
      exact KE _ ⟨rfl, k, ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp, hr.r15,
        hr.r14⟩, _, _, _, hmi2, hm2⟩
    · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine KH _ ⟨rfl, by omega, ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp,
        hr.r15, hr.r14⟩, ?_, _, _, _, hmi2, hm2⟩
      simp
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hkn : k < n / 2 := by
      have h1 := hmi.good.half; rw [hmi.size, hmi.first] at h1
      have h2 : i ≠ n - 1 := fun e => hle (e ▸ hok.ptnLast)
      omega
    sym =>
    kstep 1
    tactic =>
    simp only [ofNat32_toNat', hr.r14, Track4.Fn.signExtend_ofNat32 (show k < 2 ^ 31 by omega)]
    obtain ⟨F1, h1⟩ := sm_ld1 hm (i := k) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq' h1 ?_
      kaddr
      rw [hr.r8, mulcS]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hV : Mem.storeInt _ _ _ _ = dm
    have hm1 := st1V (h := hm) (i := k) (hi := by omega) (hV := hV)
      (ha := by kaddr; rw [hr.r8, mulcS]; rfl)
      (v' := (i : Int)) (hv := by rw [ofNat32_toNat', hsi, toInt_ofNat32 (by omega)])
    refine KI _ ⟨rfl, Nat.le_refl _, hi, fun l h1 h2 => absurd h2 (by omega), by omega,
      ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp, hr.r15, hr.r14⟩, hsi, rfl, rfl,
      upd W1 k i, W2, c, mi_upd1 (h := hmi) (hk := by omega), by simp [upd], fun p h1 h2 => absurd h2 (by omega),
      hm1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 142: the end `j` of the nontrivial cell from `i`: `SIZE[k] = j + 1 - i`, `k + 1`
cells, position `j + 1`. -/
theorem e142 (Q : MachineState → Prop) (i k j : Nat) (s : MachineData)
    (hn : n < 2 ^ 30) (hij : i < j) (hj : j < n)
    (hlt : ∀ l, i ≤ l → l < j → level < ptnv[l]!) (hle : ptnv[j]! ≤ level)
    (hr : SR (n := n) t lab ptn level b k s)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 k)
    (hax : s.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1))
    (W1 W2 : Nat → Int) (c : Cells) (hmi : MI n labv ptnv level i k W1 W2 c) (hw1 : W1 k = i)
    (hw2 : ∀ p, i ≤ p → p ≤ j → W2 labv[p]! = k)
    (hm : SMem t ra G sg L lab ptn labv ptnv level hint M R b bs vs W1 W2 s)
    (KH : ∀ st, Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs (j + 1) (k + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KE : ∀ st, Exit t ra G sg L lab ptn labv ptnv level hint M R b bs vs st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 142⟩ := by
  have hok := xpart_ok hm
  have hmi2 := mi_nontriv hok hmi hij hj hlt hle hw1 hw2 (fun _ _ => rfl)
  have hkn : n / 2 + k < n := by
    have h1 := hmi.good.half; rw [hmi.size, hmi.first] at h1
    omega
  obtain ⟨F1, h1⟩ := sm_ld1 hm (i := n / 2 + k) hkn
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat32_toNat', hax, sw32]
  sym =>
  kstep 1
  tactic =>
  rename_i v14 s14
  have h14 : v14 = BitVec.ofNat 32 (k + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr.r14]
    bv_omega
  clear_value v14; subst h14
  sym =>
  kstep 1
  tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 (j + 1 - i) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, setWidth_setWidth32, hsi]
    bv_omega
  clear_value vc; subst hvc
  sym =>
  kstep 1
  tactic =>
  simp only [ofNat32_toNat', hax, sw32]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h1 ?_
    kaddr
    rw [hr.r15, hdi, mulcS]; simp only [cellAddr]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm3 := st1V (h := hm) (i := n / 2 + k) (hi := hkn) (hV := hV)
    (ha := by kaddr; rw [hr.r15, hdi, mulcS]; simp only [cellAddr]; bv_omega)
    (v' := ((j + 1 - i : Nat) : Int))
    (hv := by
      simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32,
        ofNat32_toNat']
      exact toInt_ofNat32 (by omega))
  clear hV h1 F1
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st2 hst2 => ?_
  simp only at hst2 ⊢
  have hcnd2 : (!st2.zf && (st2.sf == st2.of)) = decide (j + 1 < n) := by
    rw [← hst2]
    try simp only
    rw [cond_g32]
    simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32,
      ofNat32_toNat', hr.rbx, toInt_ofNat32 (show n < 2 ^ 31 by omega),
      toInt_ofNat32 (show j + 1 < 2 ^ 31 by omega), Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd2]
  have hr2 : SR (n := n) t lab ptn level b (k + 1) ⟨⟨s.regs.rax, s.regs.rbx, s.regs.rcx, s.regs.rdx,
      s.regs.rsi, s.regs.rdi, s.regs.rsp, s.regs.rbp, s.regs.r8, s.regs.r9, s.regs.r10, s.regs.r11,
      s.regs.r12, s.regs.r13, ⟨BitVec.setWidth 64 (BitVec.ofNat 32 (k + 1))⟩, s.regs.r15⟩,
      s.zmms, s.status, s.df, s.dmem, s.rom⟩ :=
    ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp, hr.r15, setWidth_setWidth32 _⟩
  by_cases hjn : j + 1 < n
  · simp only [hjn, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact KH _ ⟨rfl, hjn, ⟨hr2.rsp, hr2.df, hr2.r13, hr2.r12, hr2.rdx, hr2.rbx, hr2.r8, hr2.rbp,
      hr2.r15, hr2.r14⟩, setWidth_setWidth32 _, _, _, _, hmi2, hm3⟩
  · simp only [hjn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : j + 1 = n := by omega
    have hmi3 := mi_cast (e := e) (h := hmi2)
    exact KE _ ⟨rfl, k + 1, ⟨hr2.rsp, hr2.df, hr2.r13, hr2.r12, hr2.rdx, hr2.rbx, hr2.r8, hr2.rbp,
      hr2.r15, hr2.r14⟩, _, _, _, hmi3, hm3⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Index 136: `nntcell[lab[j]] = k`, then `ptn[j]` against `level`. -/
theorem i136 (Q : MachineState → Prop) (i k j : Nat) (s : MachineData)
    (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (h : Inner t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k j ⟨s, A 136⟩)
    (KI : ∀ st, Inner t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k (j + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KH : ∀ st, Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs (j + 1) (k + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KE : ∀ st, Exit t ra G sg L lab ptn labv ptnv level hint M R b bs vs st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 136⟩ := by
  obtain ⟨-, hij, hj, hlt, hpi, hr, hsi, hdi, hax, W1, W2, c, hmi, hw1, hw2, hm⟩ := h
  have hok := xpart_ok hm
  have hps := hok.ptnSmall j hj
  have hls := hok.labSmall j hj
  have hkn : k < n / 2 := by
    have h1 := hmi.good.half; rw [hmi.size, hmi.first] at h1
    have h2 : i ≠ n - 1 := fun e => by have := hok.ptnLast; rw [← e] at this; omega
    omega
  obtain ⟨Fl, hl⟩ := xlab_load hm hj
  obtain ⟨F2, h2⟩ := sm_ld2 hm (i := labv[j]!) hls
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    kaddr
    rw [hr.r13, hax, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [arrInt, sx4S (show labv[j]! < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i va sa
  have hva : va = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hax]
    bv_omega
  clear_value va; subst hva
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h2 ?_
    kaddr
    rw [hr.rbp, mulcS]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hV : Mem.storeInt _ _ _ _ = dm
  have hm2 := st2V (h := hm) (i := labv[j]!) (hi := hls) (hV := hV)
    (ha := by kaddr; rw [hr.rbp, mulcS]; rfl)
    (v' := (k : Int)) (hv := by rw [ofNat32_toNat', hr.r14, toInt_ofNat32 (by omega)])
  clear hV h2 F2 hl Fl
  obtain ⟨Fp, hp⟩ := xptn_load hm2 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [hr.r12, mulcS, dm4S]; simp only [cellAddr]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hcnd : (st.sf != st.of) = decide (level < ptnv[j]!) := by
    rw [← hst]
    try simp only
    rw [cond_l32]
    simp only [ofNat32_toNat', hr.rdx, ofInt_ofBytes_toBytes 32 4 rfl, arrInt,
      toInt_ofInt32_nat hps, toInt_ofNat32 hlv, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hw2n : ∀ p, i ≤ p → p < j + 1 → upd W2 labv[j]! k labv[p]! = k := by
    intro p h1 h2
    simp only [upd]
    by_cases hpj : p = j
    · subst hpj; simp
    · rw [if_neg (fun e => hpj (lab_inj hok p j (by omega) hj e))]; exact hw2 p h1 (by omega)
  have hmi2 := mi_upd2 hok hmi hij hj (k : Int)
  by_cases hlj : level < ptnv[j]!
  · simp only [hlj, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hj1 : j + 1 < n := by
      have h3 : j ≠ n - 1 := fun e => by have := hok.ptnLast; rw [← e] at this; omega
      omega
    exact KI _ ⟨rfl, by omega, hj1, fun l h1 h2 => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | h2
        · exact hlt l h1 h2
        · subst h2; exact hlj, hpi,
      ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp, hr.r15, hr.r14⟩, hsi, hdi, rfl,
      W1, _, c, hmi2, hw1, hw2n, hm2⟩
  · simp only [hlj, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hij' : i < j := by
      rcases Nat.lt_or_eq_of_le hij with h | h
      · exact h
      · subst h; exact absurd hpi hlj
    exact e142 t ra G sg L lab ptn labv ptnv level hint M R b bs vs Q i k j _ hn hij' hj hlt
      (by omega) ⟨hr.rsp, hr.df, hr.r13, hr.r12, hr.rdx, hr.rbx, hr.r8, hr.rbp, hr.r15, hr.r14⟩
      hsi hdi rfl W1 _ c hmi2 hw1 (fun p h1 h2 => hw2n p h1 (by omega)) hm2 KH KE

/-- The inner loop of the nontrivial cell from `i`. -/
theorem inner_loop (Q : MachineState → Prop) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31) (i k : Nat)
    (KH : ∀ j, i ≤ j → ∀ st,
      Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs (j + 1) (k + 1) st →
      Eventually (step1 chunk052.toExecutable) Q st)
    (KE : ∀ st, Exit t ra G sg L lab ptn labv ptnv level hint M R b bs vs st →
      Eventually (step1 chunk052.toExecutable) Q st) :
    ∀ d j st, n - j = d → Inner t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k j st →
      Eventually (step1 chunk052.toExecutable) Q st := by
  intro d
  induction d with
  | zero => intro j st hd h; have := h.2.2.1; omega
  | succ d ih =>
    intro j ⟨s, pc⟩ hd h
    have hpc := h.1
    simp only at hpc
    subst hpc
    exact i136 t ra G sg L lab ptn labv ptnv level hint M R b bs vs Q i k j s hn hlv h
      (fun st h' => ih (j + 1) st (by have := h.2.2.1; omega) h') (KH j h.2.1) KE

/-- The cell scan from `L4097d0` to `L409807`. -/
theorem scan_run (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31) :
    ∀ d i k st, n - i = d → Head t ra G sg L lab ptn labv ptnv level hint M R b bs vs i k st →
      Eventually (step1 chunk052.toExecutable)
        (Exit t ra G sg L lab ptn labv ptnv level hint M R b bs vs) st := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i k ⟨s, pc⟩ hd h
  have hpc := h.1
  simp only at hpc
  subst hpc
  have hi := h.2.1
  exact h130 t ra G sg L lab ptn labv ptnv level hint M R b bs vs _ i k s hn hlv h
    (fun st h' => ih (n - (i + 1)) (by omega) (i + 1) k st rfl h')
    (fun st h' => .done _ h')
    (fun st' h'' => inner_loop t ra G sg L lab ptn labv ptnv level hint M R b bs vs _ hn hlv i k
      (fun j hj st h' => ih (n - (j + 1)) (by omega) (j + 1) (k + 1) st rfl h')
      (fun st h' => .done _ h') (n - i) i st' rfl h'')

end

/-! ## Opening and closing `work1`/`work2` in the frame -/

theorem open_sm {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NausparseF → Int}
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b) F))
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz) (hn : 0 < n) :
    WB b n ∧ ∃ W1 W2,
      m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F) := by
  rw [TFr.pull (xargs_pullS ..)] at h
  obtain ⟨m1, m2, hu, hd, hG, hR⟩ := h
  obtain ⟨wb, W1, W2, hS⟩ := snopen_sm hG h1 h2 hn
  refine ⟨wb, W1, W2, ?_⟩
  rw [TFr.pull (xargs_pullS ..)]
  exact ⟨m1, m2, hu, hd, hS, hR⟩

theorem close_sm {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {F : Mem 64 → Prop} {b : NausparseF → Int} {W1 W2 : Nat → Int} (hw : WB b n)
    (h : m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SM b n W1 W2) F)) :
    m =⋆ TFr r bs vs ra (XArgsS r G sg L lab ptn labv ptnv level hint M (SnOpen b) F) :=
  xs_mono (fun _ h' => sm_snopen hw h') h

end Track4.Sp.Fn.TargetcellSg
