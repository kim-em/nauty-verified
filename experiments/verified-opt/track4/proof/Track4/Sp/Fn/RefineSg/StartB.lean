import Track4.Sp.Fn.RefineSg.StartA

/-!
# `refine_sg`'s start, part 3: `CELLSTART` (directives 145-175)

`for (i = 0; i < n; ++i) { if (ptn[i] <= level) CELLSTART[lab[i]] = n; else { j = i; do
CELLSTART[lab[j]] = i; while (ptn[j++] > level); i = j - 1; } }` as gcc emits it: the outer head
`L40acda` (157, `edx = i`, `OutH`), the inner loop `L40acf0` (165, `rax = k`, the stores done for
`[i, k - 1)`, `InH`). `work1` holds `starts` at every vertex written so far (`W1`); the model is
`StartPure.IxInv`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## `work1` against the model -/

theorem set!_getElem! (a : Array Nat) (i c v : Nat) (hi : i < a.size) :
    (a.set! i c)[v]! = if v = i then c else a[v]! := by
  by_cases h : v = i
  · subst h
    rw [if_pos rfl, getElem!_pos (a.set! v c) v (by simp; omega)]
    simp
  · rw [if_neg h]
    by_cases hv : v < a.size
    · rw [getElem!_pos (a.set! i c) v (by simp; omega), getElem!_pos a v hv]
      simp only [Array.set!]; exact Array.getElem_setIfInBounds_ne hv (Ne.symm h)
    · rw [getElem!_neg (a.set! i c) v (by simp; omega), getElem!_neg a v hv]

theorem foldl_size (lab starts : Array Nat) (l : List Nat) (c : Nat) :
    (l.foldl (fun s x => s.set! lab[x]! c) starts).size = starts.size := by
  induction l generalizing starts with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ih]; simp

/-- `work1` holds `starts` at every `lab[x]`, `x < m`. -/
def W1 (P : RP) (V : BV) (lab starts : Array Nat) (m : Nat) : Prop :=
  ∀ v < P.n, (∃ x < m, lab[x]! = v) → V.w1 v = (starts[v]! : Int)

theorem w1_zero (P : RP) (V : BV) (lab starts : Array Nat) : W1 P V lab starts 0 :=
  fun _ _ ⟨_, hx, _⟩ => absurd hx (Nat.not_lt_zero _)

/-- The store `CELLSTART[lab[m]] = c`. -/
theorem w1_step {P : RP} {V : BV} {lab starts : Array Nat} {m : Nat} (h : W1 P V lab starts m)
    (hs : starts.size = P.n) (hl : lab[m]! < P.n) (c : Nat) :
    W1 P { V with w1 := upd V.w1 lab[m]! c } lab (starts.set! lab[m]! c) (m + 1) := by
  intro v hv ⟨x, hx, hxv⟩
  show upd V.w1 lab[m]! c v = _
  rw [set!_getElem! _ _ _ _ (by omega)]
  unfold upd
  by_cases h1 : v = lab[m]!
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    refine h v hv ⟨x, ?_, hxv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact hx
    · exact absurd hxv.symm h1

/-! ## The states -/

/-- The registers and values of the `CELLSTART` loop. -/
structure CsC (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) : Prop where
  at_ : At t P V s
  sv : SV P lab ptn active numcells V
  r11 : s.regs.r11.toBitVec = P.pl
  r14 : s.regs.r14.toBitVec = P.pp
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  rsi : s.regs.rsi.toBitVec = P.p1
  rdi : s.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 numcells
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 q.size
  q : ∀ i < q.size, V.w2 i = (q[i]! : Int)
  r12 : s.regs.r12.toBitVec = P.sg

/-- **The outer head `L40acda` (157)**: `edx = i`, a cell start below `n`. -/
structure OutH (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData) : Prop where
  c : CsC t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i
  lt : i < P.n
  w1 : W1 P V lab starts i
  ix : IxInv (n := P.n) P.level lab ptn starts i
  ssz : starts.size = P.n

/-- **At `L40ad0b` (175)**: `CELLSTART` holds `startIdx`'s `cellstart` at every vertex. -/
structure S175 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData) : Prop where
  c : CsC t P lab ptn active numcells V q s
  w1 : W1 P V lab (Hex.GraphIso.Nauty.Sparse.indexCells P.n lab ptn P.level
    (Array.replicate P.n P.n) (Array.replicate P.n 0)).1 P.n

/-- **The inner head `L40acf0` (165)**: `rax = k`, the stores of the cell `[i, …]` done below
`k - 1`. -/
structure InH (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i k : Nat) (s : MachineData) : Prop where
  c : CsC t P lab ptn active numcells V q s
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 i
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 k
  ik : i + 1 ≤ k
  kn : k ≤ P.n
  pi : P.level < ptn[i]!
  hlt : ∀ x, i ≤ x → x < k - 1 → P.level < ptn[x]!
  w1 : W1 P V lab ((List.range' i (k - 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts) (k - 1)
  ix : IxInv (n := P.n) P.level lab ptn starts i
  ssz : starts.size = P.n

/-- The outer loop's exits from 157. -/
def OutOut (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q starts : Array Nat) (i : Nat) (A : Nat → Int64) (m : MachineState) :
    Prop :=
  (m.pc = A 157 ∧ ∃ V', OutH t P lab ptn active numcells V' q (starts.set! lab[i]! P.n) (i + 1)
    m.data) ∨
  (m.pc = A 175 ∧ ∃ V', S175 t P lab ptn active numcells V' q m.data) ∨
  (m.pc = A 165 ∧ ∃ V', InH t P lab ptn active numcells V' q starts i (i + 1) m.data)

/-- The inner loop's exits from 165. -/
def InOut (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q starts : Array Nat) (i k : Nat) (A : Nat → Int64) (m : MachineState) :
    Prop :=
  (m.pc = A 165 ∧ ∃ V', InH t P lab ptn active numcells V' q starts i (k + 1) m.data) ∨
  (m.pc = A 157 ∧ ∃ V', OutH t P lab ptn active numcells V' q
    ((List.range' i (k - i)).foldl (fun s x => s.set! lab[x]! i) starts) k m.data) ∨
  (m.pc = A 175 ∧ ∃ V', S175 t P lab ptn active numcells V' q m.data)

theorem csc_w1 {t : MachineData} {P : RP} {lab ptn : Array Nat} {active : VSet P.n}
    {numcells : Nat} {V : BV} {q : Array Nat} {s s' : MachineData}
    (h : CsC t P lab ptn active numcells V q s) (x : Nat → Int)
    (hat : At t P { V with w1 := x } s') (hr11 : s'.regs.r11 = s.regs.r11)
    (hr14 : s'.regs.r14 = s.regs.r14) (hr15 : s'.regs.r15 = s.regs.r15)
    (hrsi : s'.regs.rsi = s.regs.rsi) (hrdi : s'.regs.rdi = s.regs.rdi)
    (hr12 : s'.regs.r12 = s.regs.r12) :
    CsC t P lab ptn active numcells { V with w1 := x } q s' :=
  ⟨hat, h.sv.setw1 x, hr11 ▸ h.r11, hr14 ▸ h.r14, hr15 ▸ h.r15, hrsi ▸ h.rsi, hrdi ▸ h.rdi,
    h.s08, h.s24, h.q, hr12 ▸ h.r12⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- 145-150: `rsi = work1`, `r10d = edi = n`, `edx = 0`, `n > 0`: to the outer head. -/
theorem cs_entry (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData)
    (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hS : S145 t P lab ptn active numcells V q s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 157 1555) ∧
        OutH t P lab ptn active numcells V q (Array.replicate P.n P.n) 0 m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 145⟩ := by
  have hm := hS.at_.mem
  have hrsp := hS.at_.mach.rsp
  have r145 := hA.ripB.r145
  obtain ⟨Fw, hw⟩ := b_load hm .work1
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r145]
    exact at_eq hw rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  rename_i vx vxa vt va
  have hn0 := hF.nm.n0
  have hn1 := hF.nm.nlt
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have hvx : vx = 0#32 := by
    simp (config := { zetaDelta := true }) only [vx, BitVec.xor_self]
  have hvt : vt = BitVec.ofNat 32 P.n := by
    simp (config := { zetaDelta := true }) only [vt, BitVec.and_self, ofNat_toNat_bv,
      BitVec.ofNat_toNat, Nat.shiftRight_zero, BitVec.setWidth_eq, hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear_value vx vt
  subst hvx hvt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = true := by
    rw [← hsf]
    have hz : (BitVec.ofNat 32 P.n == BitVec.zero 32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact absurd this (by show P.n ≠ 0; omega)
    simp only [hz, Track4.Sp.Fn.msb_ofNat32 (show P.n < 2 ^ 31 by omega)]
    rfl
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, ↓reduceIte]
  sym =>
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨⟨⟨hrsp, hS.at_.mach.df, hS.at_.mach.rom⟩, hS.at_.fr, hm⟩, hS.sv, hS.r11,
    hS.r14, hS.r15, ?_, ?_, hS.s08, hS.s24, hS.q, hS.r12⟩, ?_, hn0, w1_zero _ _ _ _, ix_init _ _ _,
    by simp⟩⟩
  · exact ofInt_ofBytes_toBytes 64 8 rfl _
  · show BitVec.setWidth 32 (BitVec.setWidth 64 _) = _
    rw [hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rfl


set_option maxHeartbeats 4000000 in
/-- 157-163 and the singleton store 152-156. -/
theorem cs_outer (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : OutH t P lab ptn active numcells V q starts i s) :
    Eventually (step1 refineSgProg.toExecutable)
      (OutOut t P lab ptn active numcells q starts i
        fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 157⟩ := by
  have hC := hH.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hi := hH.lt
  have hn1 := hF.nm.nlt
  have hli := hR.labSmall i hi
  have hpi := hR.ptnSmall i hi
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  have hrdx : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdx.toNat) = BitVec.ofNat 64 i := by
    show BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat) = _
    rw [BitVec.ofNat_toNat, hH.rdx]; exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn i))) = BitVec.ofNat 32 ptn[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn i hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab i)))) =
      BitVec.ofNat 64 lab[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab i hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla, hrdx]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (ptn[i]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_le32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : ptn[i]! ≤ P.level
  · simp only [hcnd, hle, decide_true, ↓reduceIte]
    have hl1 : lab[i]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    rename_i vd _
    have hvd : vd = BitVec.ofNat 32 (i + 1) := by
      simp (config := { zetaDelta := true }) only [vd, BitVec.ofNat_toNat, ofNat_toNat_bv]
      have hX : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = i := by
        have := congrArg BitVec.toNat hH.rdx
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_zero]
      omega
    clear_value vd
    subst hvd
    sym =>
    kstep 1
    tactic =>
    have hdi' : BitVec.ofNat 32 s.regs.rdi.toNat = BitVec.ofNat 32 P.n := by
      show BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat, hC.rdi]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : (sf2.sf == sf2.of) = decide (P.n ≤ i + 1) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hC.rdi, Track4.Fn.RefineP.pk_sw3264]
      rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_le]
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    have hrdx' : (BitVec.setWidth 64 (BitVec.ofNat 32 (i + 1))).setWidth 32 =
        BitVec.ofNat 32 (i + 1) := Track4.Fn.RefineP.pk_sw3264 _
    sym =>
    kstep 1
    tactic =>
    by_cases hend : P.n ≤ i + 1
    · simp only [hcnd2, hend, decide_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inl ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
        by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, ?_⟩⟩))
      rw [ix_done hix hend]
      have h2 := hw1
      rw [show i + 1 = P.n by omega] at h2
      exact h2
    · simp only [hcnd2, hend, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inl ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
        by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hrdx', by omega, hw1, hix,
        by simp [hH.ssz]⟩⟩)
  · simp only [hcnd, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i va
    have hva : BitVec.signExtend 64 (BitVec.setWidth 32 va) = BitVec.ofNat 64 (i + 1) := by
      have h1 : BitVec.setWidth 32 va = BitVec.ofNat 32 (i + 1) := by
        have hX : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = i := by
          have := congrArg BitVec.toNat hH.rdx
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
          omega
        have e : s.regs.rdx.toNat = s.regs.rdx.toBitVec.toNat := rfl
        simp (config := { zetaDelta := true }) only [va, e, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.ofInt_toInt, Nat.shiftRight_zero, ofInt_disp_zero, BitVec.add_zero,
          show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl,
          show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl]
        have hX' : s.regs.rdx.toNat % 2 ^ 32 = i := hX
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
        omega
      rw [h1]; exact Track4.signExtend_ofNat32' (by omega)
    simp only [hva]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inr (Or.inr ⟨rfl, V, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom⟩, hC.at_.fr,
      hm⟩, hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hH.rdx, rfl,
      Nat.le_refl _, hi, by omega, fun x h1 h2 => absurd h2 (by omega), ?_, hH.ix, hH.ssz⟩⟩))
    rw [show i + 1 - 1 - i = 0 by omega, show i + 1 - 1 = i by omega]
    exact hH.w1


set_option maxHeartbeats 4000000 in
/-- 165-174: `CELLSTART[lab[k - 1]] = i`, then `ptn[k - 1] > level` (loop) or the cell ends. -/
theorem cs_inner (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i k : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : InH t P lab ptn active numcells V q starts i k s) :
    Eventually (step1 refineSgProg.toExecutable)
      (InOut t P lab ptn active numcells q starts i k
        fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 165⟩ := by
  have hC := hH.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hk1 := hH.ik
  have hkn := hH.kn
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hj : k - 1 < P.n := by omega
  have hlj := hR.labSmall (k - 1) hj
  have hpj := hR.ptnSmall (k - 1) hj
  have hl1 : lab[k - 1]! < P.c1 := by have := hF.c1; omega
  obtain ⟨F1, hF1⟩ := lab_load hm hj
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (k - 1))))) =
      BitVec.ofNat 64 lab[k - 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hj, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  have hd8 : BitVec.ofInt 64 (Int64.toInt (-8)) = BitVec.ofNat 64 (2 ^ 64 - 8) := rfl
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hH.rax, hd4, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hH.rdx, toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  sym =>
  kstep 2
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [va, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Nat.shiftRight_zero, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    rw [hH.rax]; bv_omega
  clear_value va
  subst hva
  have hcx : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = BitVec.ofNat 64 k := by
    show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toBitVec.toNat) = _
    rw [BitVec.ofNat_toNat, hH.rax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [hcx]
  obtain ⟨F2, hF2⟩ := ptn_load hm1 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hd8, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (k - 1)))) =
      BitVec.ofNat 32 ptn[k - 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hj, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  simp only [hpa, hlv]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[k - 1]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpj, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  have hsz : ((List.range' i (k - 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts).size = P.n := by
    rw [foldl_size, hH.ssz]
  have hw1 := w1_step hH.w1 hsz hlj i
  rw [← fold_snoc lab starts i (k - 1) (by omega), show k - 1 + 1 = k by omega] at hw1
  have hsz' : ((List.range' i (k - i)).foldl (fun s x => s.set! lab[x]! i) starts).size = P.n := by
    rw [foldl_size, hH.ssz]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[k - 1]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    have hkn' : k < P.n := by
      rcases Nat.lt_or_ge k P.n with h | h
      · exact h
      · have := hR.ptnLast; rw [show P.n - 1 = k - 1 by omega] at this; omega
    refine .done _ (Or.inl ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.rdx, rfl, by omega, by omega, hH.pi,
      fun x h1 h2 => ?_, ?_, hH.ix, hH.ssz⟩⟩)
    · rcases Nat.lt_or_ge x (k - 1) with h | h
      · exact hH.hlt x h1 h
      · rw [show x = k - 1 by omega]; exact hgt
    · rw [show k + 1 - 1 - i = k - i by omega, show k + 1 - 1 = k by omega]
      exact hw1
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hik : i < k - 1 := by
      rcases Nat.lt_or_ge i (k - 1) with h | h
      · exact h
      · have := hH.pi; rw [show i = k - 1 by omega] at this; omega
    have hix := ix_cell hH.ix hik hj hR.ptnSize hH.hlt (by omega)
    rw [show k - 1 + 1 - i = k - i by omega, show k - 1 + 1 = k by omega] at hix
    sym =>
    kstep 2
    tactic =>
    have hk64 : (BitVec.ofNat 64 (BitVec.ofNat 64 k).toNat).toNat = k := by
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hk64]
    have hdi' : BitVec.ofNat 32 s.regs.rdi.toNat = BitVec.ofNat 32 P.n := by
      show BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat, hC.rdi]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : (sf2.sf != sf2.of) = decide (k < P.n) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, hC.rdi, Track4.Fn.RefineP.pk_sw3264]
      have e32 : BitVec.setWidth 32 (BitVec.ofNat 64 k) = BitVec.ofNat 32 k := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [e32, cond_l32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_lt]
    have hrdx' : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).setWidth 32 = BitVec.ofNat 32 k :=
      Track4.Fn.RefineP.pk_sw3264 _
    sym =>
    kstep 1
    tactic =>
    by_cases hend : k < P.n
    · simp only [hcnd2, hend, decide_true, ↓reduceIte]
      exact .done _ (Or.inr (Or.inl ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
        by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hrdx', hend, hw1, hix, hsz'⟩⟩))
    · simp only [hcnd2, hend, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inr ⟨rfl, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
        by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, ?_⟩⟩))
      rw [ix_done hix (by omega)]
      have e : k = P.n := by omega
      rw [e] at hw1 ⊢
      exact hw1


/-- The CELLSTART loop's target: 175 with `S175`. -/
def T175 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (A : Nat → Int64) (m : MachineState) : Prop :=
  m.pc = A 175 ∧ ∃ V', S175 t P lab ptn active numcells V' q m.data

theorem cs_inner_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q starts : Array Nat) (i : Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (k157 : ∀ j, i < j → ∀ starts' V' s', OutH t P lab ptn active numcells V' q starts' j s' →
      Eventually (step1 refineSgProg.toExecutable)
        (T175 t P lab ptn active numcells q fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨s', refineSgProg.toExecutable.addrOf 157⟩) :
    ∀ (g k : Nat) (V : BV) (s : MachineData), P.n - k ≤ g →
      InH t P lab ptn active numcells V q starts i k s →
      Eventually (step1 refineSgProg.toExecutable)
        (T175 t P lab ptn active numcells q fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨s, refineSgProg.toExecutable.addrOf 165⟩ := by
  intro g
  induction g with
  | zero =>
    intro k V s hg hH
    refine eventually_trans _ _ _ _ (cs_inner t P lab ptn active numcells V q starts i k s hF hR hH)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨-, V', hH'⟩ | ⟨hpc, V', hO'⟩ | h
    · have := hH'.kn; have := hH.kn; omega
    · simp only at hpc; subst hpc
      exact k157 k (by have := hH.ik; omega) _ V' d hO'
    · exact .done _ h
  | succ g ih =>
    intro k V s hg hH
    refine eventually_trans _ _ _ _ (cs_inner t P lab ptn active numcells V q starts i k s hF hR hH)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V', hH'⟩ | ⟨hpc, V', hO'⟩ | h
    · simp only at hpc; subst hpc
      exact ih (k + 1) V' d (by have := hH.kn; omega) hH'
    · simp only at hpc; subst hpc
      exact k157 k (by have := hH.ik; omega) _ V' d hO'
    · exact .done _ h

theorem cs_outer_loop (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells) :
    ∀ (f i : Nat) (starts : Array Nat) (V : BV) (s : MachineData), P.n - i ≤ f →
      OutH t P lab ptn active numcells V q starts i s →
      Eventually (step1 refineSgProg.toExecutable)
        (T175 t P lab ptn active numcells q fun j => refineSgProg.toExecutable.addrOf (min j 1555))
        ⟨s, refineSgProg.toExecutable.addrOf 157⟩ := by
  intro f
  induction f with
  | zero =>
    intro i starts V s hf hH
    have := hH.lt; omega
  | succ f ih =>
    intro i starts V s hf hH
    refine eventually_trans _ _ _ _ (cs_outer t P lab ptn active numcells V q starts i s hF hR hH)
      fun ⟨d, pc⟩ hO => ?_
    rcases hO with ⟨hpc, V', hO'⟩ | h | ⟨hpc, V', hH'⟩
    · simp only at hpc; subst hpc
      exact ih (i + 1) _ V' d (by have := hH.lt; omega) hO'
    · exact .done _ h
    · simp only at hpc; subst hpc
      exact cs_inner_loop t P lab ptn active numcells q starts i hF hR
        (fun j hj starts' V'' s' hO => ih j starts' V'' s' (by omega) hO) P.n (i + 1) V' d
        (by omega) hH'

/-- **CELLSTART, 145 to 175.** -/
theorem cs_run (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData)
    (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hS : S145 t P lab ptn active numcells V q s) :
    Eventually (step1 refineSgProg.toExecutable)
      (T175 t P lab ptn active numcells q fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 145⟩ :=
  eventually_trans _ _ _ _ (cs_entry t P lab ptn active numcells V q s hA hF hS)
    fun ⟨d, pc⟩ ⟨hpc, hO⟩ => by
      simp only at hpc; subst hpc
      exact cs_outer_loop t P lab ptn active numcells q hF hR P.n 0 _ V d (by omega) hO

end

end Track4.Sp.Fn.RefineSg
