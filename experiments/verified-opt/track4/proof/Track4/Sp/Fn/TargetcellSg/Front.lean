import Track4.Sp.Fn.TargetcellSg.Frame

/-!
# `targetcell_sg`: the prologue, the hint test and the first-nontrivial-cell scan

Chunk 52 indices: prologue 0–9; `L409649` (18) the `tc_level` test; `L40964e` (21) the scan
from 0; `L409660` (27), `L40966f` (32) the scan loop; `L409675` (35) the return of `eax`;
`L409688` (45) the hint's second test; `L4096a0` (53) `bestcell_sg`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc NausparseAt HeapS targetcellSgD)
open Track4.Targetcell (sep_at_eq' slots_regs)

theorem ofNat32_toNat' (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem ite_True'' {α : Sort _} {h : Decidable True} (a b : α) : @ite α True h a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse h => exact absurd trivial h

theorem ite_False'' {α : Sort _} {h : Decidable False} (a b : α) : @ite α False h a b = b := by
  cases h with
  | isTrue h => exact absurd h id
  | isFalse _ => rfl

section Front
attribute [local instance] chunk052_layout

noncomputable abbrev A (k : Nat) : Int64 := chunk052.toExecutable.addrOf k

set_option maxHeartbeats 4000000 in
/-- The prologue: six pushes, `r13 = lab`, `r12 = ptn`, `edx = level`, `sub $0x48`. -/
theorem push_spec (t : MachineData) (ra : Int64) (Ar : Mem 64 → Prop)
    (hcall : SysV.Call 152 Ar ra t) {P : MachineState → Prop}
    (hK : ∀ s bs vs, bs.length = 72 → NautyState.SavedOk t vs →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 → s.df = false →
      (s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra Ar) →
      s.regs.rdi = t.regs.rdi → s.regs.r13 = t.regs.rsi → s.regs.r12 = t.regs.rdx →
      s.regs.rdx.toBitVec.setWidth 32 = t.regs.rcx.toBitVec.setWidth 32 → s.regs.r8 = t.regs.r8 →
      Eventually (step1 chunk052.toExecutable) P ⟨s, A 10⟩) :
    Eventually (step1 chunk052.toExecutable) P ⟨t, A 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  obtain ⟨bs, vs0, hbl, hm0⟩ := entry_mem hmem
  obtain ⟨F5, hF5⟩ := saved_load hm0 (i := 5) (by omega)
  -- push %r15
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm1 := saved_store hm0 (i := 5) (by omega) rfl t.regs.r15.toBitVec.toInt
  generalize hdm1 : Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  obtain ⟨F4, hF4⟩ := saved_load hm1 (i := 4) (by omega)
  -- push %r14
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm2 := saved_store hm1 (i := 4) (by omega) rfl t.regs.r14.toBitVec.toInt
  generalize hdm2 : Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  obtain ⟨F3, hF3⟩ := saved_load hm2 (i := 3) (by omega)
  -- push %r13
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm3 := saved_store hm2 (i := 3) (by omega) rfl t.regs.r13.toBitVec.toInt
  generalize hdm3 : Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  obtain ⟨F2, hF2⟩ := saved_load hm3 (i := 2) (by omega)
  -- mov %rsi,%r13; push %r12
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm4 := saved_store hm3 (i := 2) (by omega) rfl t.regs.r12.toBitVec.toInt
  generalize hdm4 : Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  obtain ⟨F1, hF1⟩ := saved_load hm4 (i := 1) (by omega)
  -- mov %rdx,%r12; mov %ecx,%edx; push %rbp
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' hF1 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 1 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a1; subst ha1
  have hm5 := saved_store hm4 (i := 1) (by omega) rfl t.regs.rbp.toBitVec.toInt
  generalize hdm5 : Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  obtain ⟨F0, hF0⟩ := saved_load hm5 (i := 0) (by omega)
  -- push %rbx
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hF0 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have ha0 : a0 = cellAddr 8 (t.regs.rsp.toBitVec - 48) 0 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a0; subst ha0
  have hm6 := saved_store hm5 (i := 0) (by omega) rfl t.regs.rbx.toBitVec.toInt
  generalize hdm6 : Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  -- sub $0x48,%rsp
  sym =>
  kstep 1
  tactic =>
  rename_i v _
  have hv : v = t.regs.rsp.toBitVec - 120 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', cellAddr]; bv_omega
  clear_value v; subst hv
  refine hK _ bs _ hbl ?_ rfl hdf hm6 rfl rfl rfl ?_ rfl
  · simp [NautyState.SavedOk, upd]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 t.regs.rcx.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, ofNat32_toNat']

set_option maxHeartbeats 4000000 in
/-- `L409998`: `add $0x48, %rsp; xor %eax, %eax`, the `pop`s and `ret`: returns 0. -/
theorem exit0_spec (t : MachineData) (ra : Int64) (Ar : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra Ar) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = ra ∧
      SysV.Ret 152 Ar ra t st.data ∧ st.data.regs.rax.toBitVec.setWidth 32 = 0#32)
      ⟨s, A 269⟩ := by
  obtain ⟨F0, h0⟩ := saved_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := saved_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := saved_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := saved_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := saved_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := saved_load hmem (i := 5) (by omega)
  obtain ⟨Fr, hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  sym =>
  kstep 4
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by
      simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hbl hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']; bv_omega
  · simp (config := { zetaDelta := true })

set_option maxHeartbeats 4000000 in
/-- `L409675`: `add $0x48, %rsp`, the `pop`s and `ret`: returns `eax`. -/
theorem exitv_spec (t : MachineData) (ra : Int64) (Ar : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (s : MachineData) (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra Ar) :
    Eventually (step1 chunk052.toExecutable) (fun st => st.pc = ra ∧
      SysV.Ret 152 Ar ra t st.data ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, A 35⟩ := by
  obtain ⟨F0, h0⟩ := saved_load hmem (i := 0) (by omega)
  obtain ⟨F1, h1⟩ := saved_load hmem (i := 1) (by omega)
  obtain ⟨F2, h2⟩ := saved_load hmem (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := saved_load hmem (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := saved_load hmem (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := saved_load hmem (i := 5) (by omega)
  obtain ⟨Fr, hr⟩ := ret_load hmem
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq' h0 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by
      simp (config := { zetaDelta := true }) only [cellAddr, hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by
      simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']
      bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e0, e1, e2, e3, e4, e5⟩, ret_mem hbl hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp, ofNat_toNat_shr0']; bv_omega
  · rfl

/-! ## The scan loop -/

/-- `TArgsS` with the partition first. -/
theorem targs_part {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) :
    TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R =
      PartAt lab ptn n level labv ptnv ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (ArgInt (r + 24) n ⋆ (SgAt sg L G ⋆ (NausparseAt snSz sn ⋆ (HeapS ⋆ R)))))) := by
  unfold TArgsS; ac_rfl

/-- A load of `ptn[i]` in the front part. -/
theorem ptn_load {n : Nat} {m : Mem 64} {r : BitVec 64} {bs : List UInt8} {vs : Nat → Int}
    {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64} {L : SgLoc}
    {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int} {M : Nat}
    {snSz sn : Int} {R : Mem 64 → Prop}
    (h : m =⋆ TFr r bs vs ra (TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R))
    {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt ptnv i)).At (cellAddr 4 ptn i)) ⋆ F := by
  rw [TFr.pull (targs_part ..)] at h
  obtain ⟨-, h⟩ := PartAt.elim h
  rw [sep_assoc, sep_comm_l (CellsAt 4 lab (arrInt labv) n)] at h
  exact CellsAt.load h hi

/-- The scan's result: returned with `eax` the first position `k ≥ i` with `ptn[k] > level`, or
0 when there is none. -/
def ScanDone {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (i : Nat) (st : MachineState) : Prop :=
  ∃ k, i ≤ k ∧ k ≤ n ∧ (∀ y, i ≤ y → y < k → ptnv[y]! ≤ level) ∧ (k < n → level < ptnv[k]!) ∧
    st.pc = ra ∧
    SysV.Ret 152 (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t
      st.data ∧
    st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (if k < n then k else 0)

set_option maxHeartbeats 4000000 in
/-- The scan loop at `L40966f` (index 32) from position `i`. -/
theorem scan_loop {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (hn : n < 2 ^ 30) (hlev : level < 2 ^ 31) (hps : ∀ x < n, ptnv[x]! < 2 ^ 31) :
    ∀ d i (s : MachineData), n - i = d → i < n →
      s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120 → s.df = false →
      (s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
        (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R)) →
      s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      s.regs.r12.toBitVec = cellAddr 4 ptn i →
      s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n →
      s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level →
      Eventually (step1 chunk052.toExecutable)
        (ScanDone t ra G sg L lab ptn labv ptnv level hint M snSz sn R i) ⟨s, A 32⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i s hd hi hrsp hdf hmem hrax hr12 hrbx hrdx
  obtain ⟨Fp, hp⟩ := ptn_load hmem hi
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hp ?_
    kaddr
    rw [hr12]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hps i hi
  have hcnd : (st.sf == st.of) = decide (ptnv[i]! ≤ level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat32_toNat', hrdx, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : ptnv[i]! ≤ level
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    sym => kstep 3; tactic =>
    rename_i va sa vr sr
    have hva : va = BitVec.ofNat 32 (i+1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', Nat.shiftRight_zero,
        BitVec.ofNat_toNat, hrax]
      bv_omega
    have hvr : vr = cellAddr 4 ptn (i+1) := by
      simp (config := { zetaDelta := true }) only [cellAddr, ofNat_toNat_shr0', hr12]
      bv_omega
    clear_value va vr; subst hva hvr
    sym => kstep 1; tactic =>
    rename_i vc sc
    have hz : (vc == BitVec.zero 32) = decide (i + 1 = n) := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, hrbx]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, BitVec.setWidth_eq, setWidth_setWidth32, hrbx,
        BitVec.zero_eq]
      constructor <;> intro h <;> bv_omega
    sym => kstep 1; tactic =>
    simp only [hz]
    by_cases hin : i + 1 = n
    · simp only [hin, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (exit0_spec t ra _ bs vs hbl hsl _ hrsp hdf hmem)
      rintro st' ⟨hpc, hret, hrax'⟩
      refine ⟨n, by omega, Nat.le_refl _, fun y h1 h2 => by
          obtain rfl : y = i := by omega
          exact hle, fun h => absurd h (Nat.lt_irrefl _), hpc, hret, ?_⟩
      rw [hrax', if_neg (Nat.lt_irrefl _)]
    · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (ih (n - (i+1)) (by omega) (i+1) _ rfl (by omega)
        hrsp hdf hmem (by simp only [setWidth_setWidth32]) rfl hrbx hrdx)
      rintro st' ⟨k, hk1, hk2, hk3, hk4, hk5⟩
      refine ⟨k, by omega, hk2, fun y h1 h2 => ?_, hk4, hk5⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hle
      · exact hk3 y h1 h2
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (exitv_spec t ra _ bs vs hbl hsl _ hrsp hdf hmem)
    rintro st' ⟨hpc, hret, hrax'⟩
    refine ⟨i, Nat.le_refl _, Nat.le_of_lt hi, fun y h1 h2 => absurd h2 (by omega), fun _ => by omega,
      hpc, hret, ?_⟩
    rw [hrax', if_pos hi]; exact hrax

/-! ## The state after the prologue, and the scan from 0 -/

/-- In the body before `bestcell_sg`, with entry state `t`: the frame, the arguments, and the
registers holding `g` (`rdi`), `lab` (`r13`), `ptn` (`r12`), `level` (`edx`), `tc_level`
(`r8d`). -/
structure FAt {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120
  df : s.df = false
  bsLen : bs.length = 72
  saved : NautyState.SavedOk t vs
  mem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
    (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R)
  rdi : s.regs.rdi.toBitVec = sg
  r13 : s.regs.r13.toBitVec = lab
  r12 : s.regs.r12.toBitVec = ptn
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel

theorem FAt.partOk {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n}
    {sg : BitVec 64} {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat}
    {level tcLevel : Nat} {hint : Int} {M : Nat} {snSz sn : Int} {R : Mem 64 → Prop}
    {bs : List UInt8} {vs : Nat → Int} {s : MachineData}
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs s) :
    PartOk n level labv ptnv := by
  have h := hf.mem
  rw [TFr.pull (targs_part ..)] at h
  exact (PartAt.elim h).1

/-- Returned with `v` in `eax` and the caller's memory as it was. -/
def TFin {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (v : Nat) (st : MachineState) : Prop :=
  st.pc = ra ∧
  SysV.Ret 152 (TArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M snSz sn R) ra t
    st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 v

set_option maxHeartbeats 4000000 in
/-- `L40964e` (index 21; `level > tc_level`, no usable hint): the scan from 0 returns
`targetcell`. The `jmp L409675` at index 25 (`n ≤ 0`) is unreached: `0 < n`. -/
theorem scan_start {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hh : ¬ HintOK ptnv level hint) (hl : tcLevel < level) :
    Eventually (step1 chunk052.toExecutable)
      (TFin t ra G sg L lab ptn labv ptnv level hint M snSz sn R
        (Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint))
      ⟨s, A 21⟩ := by
  have hpo := hf.partOk
  have hn0 := hb.n0
  have hnl := hb.nlt
  sym => kstep 3; tactic =>
  rename_i v0 _ vt _
  have hv0 : v0 = 0#32 := by simp (config := { zetaDelta := true })
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx, BitVec.and_self]
  clear_value v0 vt; subst hv0 hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [BitVec.zero_eq, beq_eq_false_iff_ne, ne_eq]; bv_omega
  have hs : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp only [BitVec.toNat_ofNat]; omega
  simp only [hz, hs]
  sym => kstep 1; tactic =>
  simp only [ite_True'']
  sym => kstep 0; tactic =>
  refine eventually_weaken _ _ _ _ ?_ (scan_loop t ra G sg L lab ptn labv ptnv level hint M snSz
    sn R bs vs hf.bsLen hf.saved hnl hb.levlt hpo.ptnSmall n 0 _ (Nat.sub_zero n) hn0 hf.rsp hf.df
    hf.mem rfl (by rw [hf.r12]; simp [cellAddr]) hrbx hf.rdx)
  rintro st ⟨k, -, hk2, hk3, hk4, hk5⟩
  rwa [targetcell_scan (.ofGraph G) labv ptnv level tcLevel hint hh hl k hk2
    (fun y hy => hk3 y (Nat.zero_le _) hy) hk4]

/-- The front's outcomes: returned with `targetcell`, or at `L4096a0` (index 53, `bestcell_sg`)
with `targetcell = bestcell`. -/
def FrontPost {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int)
    (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (bs : List UInt8) (vs : Nat → Int)
    (st : MachineState) : Prop :=
  TFin t ra G sg L lab ptn labv ptnv level hint M snSz sn R
    (Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint) st ∨
  (st.pc = A 53 ∧
    FAt t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs st.data ∧
    st.data.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
    Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph G) labv ptnv level tcLevel hint =
      Hex.GraphIso.Nauty.Sparse.bestcell (.ofGraph G) labv ptnv level)

set_option maxHeartbeats 4000000 in
/-- `L409649` (index 18): no usable hint; `level ≤ tc_level` goes to `bestcell_sg`, else the
scan. -/
theorem from18 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hh : ¬ HintOK ptnv level hint) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs) ⟨s, A 18⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  sym => kstep 2; tactic =>
  rename_i vc sc
  have hvc : vc = BitVec.ofNat 32 level - BitVec.ofNat 32 tcLevel := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat', hf.rdx,
      hf.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  sym => kstep 1; tactic =>
  simp only [ofNat32_toNat', hf.rdx, hf.r8]
  rw [cond_le32]
  simp only [toInt_ofNat32 hlv, toInt_ofNat32 htc, Int.ofNat_le]
  by_cases hl : level ≤ tcLevel
  · simp only [hl, decide_true, ite_True'']
    exact .done _ (.inr ⟨rfl, ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem, hf.rdi, hf.r13, hf.r12,
      hf.rdx, hf.r8⟩, hrbx, targetcell_best (.ofGraph G) labv ptnv level tcLevel hint hh hl⟩)
  · simp only [hl, decide_false, ite_False'']
    sym => kstep 0; tactic =>
    exact eventually_weaken _ _ _ _ (fun _ h => .inl h) (scan_start t ra G sg L lab ptn labv
      ptnv level tcLevel hint M snSz sn R bs vs _ hb ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem,
      hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩ hrbx hh (by omega))

end Front

end Track4.Sp.Fn.TargetcellSg
