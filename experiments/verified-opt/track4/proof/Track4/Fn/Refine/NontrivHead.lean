import Track4.Fn.Refine.NontrivCount

/-!
# The nontrivial pass: a cell's head

`L407fa0` to the first member's popcount loop: the cell's end `cell2` (the `ptn` scan
`L407fd0`), the first member's row, and the trivial-cell exit to `L408420`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt popCount)
open Track4.NautyState (setF)

/-! ## Frame stores -/

/-- A store into frame slot `f`: the body with the slot's new value, and `bit[]` still absent. -/
theorem nt_fst {m : Mem 64} {P : RP} {V : BV} (hm : m =⋆ Body P V)
    (habs : Absent bitTbl 512 m) (f : RF) {a : BitVec 64}
    (ha : a = P.r - 248#64 + BitVec.ofNat 64 f.off) {k : Nat} (hk : k = f.width) (v : Int) :
    (m.storeInt a k v =⋆ Body P { V with fr := setF V.fr f v }) ∧
      Absent bitTbl 512 (m.storeInt a k v) := by
  subst ha hk
  obtain ⟨F, hF⟩ := fr_load hm f
  exact ⟨fr_store hm f v, habs.store hF (Int.toBytes_length _ _) v⟩

theorem nt_sext (c : Nat) (hc : c < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 c) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem nt_shl2 (c : Nat) : BitVec.ofNat 64 c <<< 2 = BitVec.ofNat 64 (4 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]; congr 1; omega

theorem nt_cell4_succ (a : BitVec 64) (j : Nat) : 4#64 + cellAddr 4 a j = cellAddr 4 a (j + 1) := by
  simp only [cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem nt_sw32 (j : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem nt_u32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem nt_sw64 {k : Nat} (h : k < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := k % 2 ^ 32) (by omega), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem nt_row_addr (g : BitVec 64) (M v : Nat) :
    g + BitVec.ofNat 64 v * BitVec.ofNat 64 (8 * M) = cellAddr 8 g (M * v) := by
  simp only [cellAddr]
  rw [← BitVec.ofNat_mul]
  congr 2
  rw [Nat.mul_comm, Nat.mul_assoc]

section
variable [WellFormedLayout refineProg]

/-- The registers other than `l` are unchanged. -/
def RegK (l : List Reg64) (s s' : MachineData) : Prop :=
  ∀ r : Reg64, r ∉ l → s'.regs.get64 r = s.regs.get64 r

theorem RegK.trans {l : List Reg64} {a b c : MachineData} (h1 : RegK l a b) (h2 : RegK l b c) :
    RegK l a c := fun r hr => (h2 r hr).trans (h1 r hr)

theorem RegK.mono {l l' : List Reg64} {a b : MachineData} (h : RegK l a b) (hl : ∀ r ∈ l, r ∈ l') :
    RegK l' a b := fun r hr => h r fun h' => hr (hl r h')

macro "regk" : tactic => `(tactic| (intro r hr; cases r <;> first | rfl | (exfalso; exact hr (by simp))))

/-- The frame after `L407fa0`'s two stores (`0x68 = cell1`, `0x40 = 4 cell1`). -/
def ntV1 (V : BV) (c1 : Nat) : BV :=
  { V with fr := setF (setF V.fr .s68 (BitVec.ofNat 64 c1).toInt) .s40 (BitVec.ofNat 64 (4 * c1)).toInt }

/-- A wrapper hiding a continuation hypothesis from `kstep`. -/
structure Wrap (p : Prop) : Prop where
  out : p

/-- What `L407fa0` leaves. -/
structure H1Out (P : RP) (V : BV) (c1 : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P (ntV1 V c1)
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rcx, .rdx, .r14] s s1
  rax : s1.regs.rax.toBitVec = cellAddr 4 P.pp c1
  r14 : s1.regs.r14.toBitVec = BitVec.ofNat 64 c1
  rdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

set_option maxHeartbeats 2000000 in
/-- `L407fa0`: `cell1`'s `ptn` entry against `level`; to `L408420` for a singleton cell, else to
the scan `L407fd0`. -/
theorem nt_h1 (P : RP) (V : BV) (c1 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1) (hc1 : c1 < P.n)
    (hnlt : P.n < 1073741824)
    (hpp : BitVec.ofInt 64 (V.fr .s60) = P.pp)
    (hlev : BitVec.ofInt 32 (V.fr .s58) = BitVec.ofNat 32 P.level) (hlevlt : P.level < 2 ^ 31)
    (p : Nat) (hp : V.ptn c1 = (p : Int)) (hplt : p < 2 ^ 31)
    (hk : ∀ s1 : MachineData, H1Out P V c1 s s1 →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if p ≤ P.level then 453 else 156)⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 143⟩ := by
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  obtain ⟨F60, hF60⟩ := fr_load hm .s60
  obtain ⟨F68, hF68⟩ := fr_load hm .s68
  generalize hA : refineProg.toExecutable.addrOf (if p ≤ P.level then 453 else 156) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF60 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF68 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm
  simp only [RF.width, ofInt_ofBytes_toBytes 32 4 rfl, ofInt_ofBytes_toBytes 64 8 rfl, h18, hpp,
    nt_sext c1 (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at hdm ⊢
  obtain ⟨hm1, habs1⟩ : (dm =⋆ Body P { V with fr := setF V.fr .s68 (BitVec.ofNat 64 c1).toInt }) ∧
      Absent bitTbl 512 dm := by
    rw [← hdm]
    exact nt_fst hm habs .s68 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, ofNat_toNat_bv]
  intro af
  intro ofl
  rw [nt_shl2]
  obtain ⟨F40, hF40⟩ := fr_load hm1 .s40
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [ofNat_toNat_bv] at hdm ⊢
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P
        { V with fr := setF (setF V.fr .s68 (BitVec.ofNat 64 c1).toInt) .s40 (BitVec.ofNat 64 (4 * c1)).toInt }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s40 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  rename_i vrcx st1
  have hvrcx : vrcx = cellAddr 4 P.pp c1 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, cellAddr, Nat.shiftRight_zero]
    rw [BitVec.add_comm]
  clear_value vrcx st1
  subst hvrcx
  obtain ⟨F58, hF58⟩ := fr_load hm2 .s58
  have hpl : c1 < P.n := hc1
  obtain ⟨Fp, hFp⟩ := ptn_load hm2 hpl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF58 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only [RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 32 4 rfl,
    hlev, hp, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by omega),
    BitVec.setWidth_eq] at hst ⊢
  sym =>
  kstep 1
  tactic =>
  have hc : (st.sf == st.of) = decide (p ≤ P.level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
      BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show P.level < 2 ^ 32 by omega), Int.ofNat_le]
  simp only [hc]
  have hdx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 P.level)) =
      BitVec.ofNat 32 P.level := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  by_cases h : p ≤ P.level
  · simp only [h, decide_true, ↓reduceIte] at hA ⊢
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ ⟨hm2, habs2, rfl, rfl, by regk, rfl, rfl, hdx⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ ⟨hm2, habs2, rfl, rfl, by regk, rfl, rfl, hdx⟩

/-- What the `ptn` scan `L407fd0` leaves at `L407fdf`: the cell's end `e`. -/
structure H2Out (P : RP) (s s1 : MachineData) (e : Nat) : Prop where
  dmem : s1.dmem = s.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rcx, .r14] s s1
  r14 : s1.regs.r14.toBitVec = BitVec.ofNat 64 e
  rcx : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1)

set_option maxHeartbeats 2000000 in
/-- One step of the `ptn` scan `L407fd0` at position `j` (`ptn[j] > level`). -/
theorem nt_h2_it (P : RP) (V : BV) (j : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hj : j + 1 < P.n) (hnlt : P.n < 1073741824)
    (hlevlt : P.level < 2 ^ 31) (q : Nat) (hq : V.ptn (j + 1) = (q : Int)) (hqlt : q < 2 ^ 31)
    (hrax : s.regs.rax.toBitVec = cellAddr 4 P.pp j)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 j)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level)
    (hk : ∀ s1 : MachineData, H2Out P s s1 (j + 1) → s1.regs.rax.toBitVec = cellAddr 4 P.pp (j + 1) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if P.level < q then 157 else 163)⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 157⟩ := by
  obtain ⟨Fp, hFp⟩ := ptn_load hm hj
  generalize hA : refineProg.toExecutable.addrOf (if P.level < q then 157 else 163) = A at hk
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 3
  tactic =>
  rename_i v1 st1 v2 st2
  have hv1 : v1 = cellAddr 4 P.pp (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax]
    exact nt_cell4_succ _ _
  have hv2 : v2 = BitVec.ofNat 32 (j + 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr14, nt_sw32]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  clear_value v1 st1 v2 st2
  subst hv1 hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hq, BitVec.ofInt_natCast, nt_u32, hrdx, hr14,
    nt_sw64 (show j < 2 ^ 32 by omega), nt_sw64 (show j + 1 < 2 ^ 32 by omega)] at hst ⊢
  sym =>
  kstep 1
  tactic =>
  have hc : (!st.zf && st.sf == st.of) = decide (P.level < q) := by
    rw [← hst]
    simp only
    rw [cond_g32]
    rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
      BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show P.level < 2 ^ 32 by omega)]
    simp
  simp only [hc]
  have hcx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j))) =
      BitVec.ofNat 32 (j + 1 - 1) := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, nt_sw32]; rfl
  by_cases h : P.level < q
  · simp only [h, decide_true, ↓reduceIte] at hA ⊢
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ ⟨rfl, rfl, rfl, by regk, rfl, hcx⟩ rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    subst hA
    sym => kstep 0; tactic =>
    exact hk'.out _ ⟨rfl, rfl, rfl, by regk, rfl, hcx⟩ rfl

/-- **The `ptn` scan `L407fd0`** from position `j` of the cell starting at `c1`: to `L407fdf`
with the cell's end `e` (`ptn[k] > level` on `[c1, e)`, `ptn[e] ≤ level`). -/
theorem nt_h2 (P : RP) (V : BV) (c1 : Nat) (pt : Nat → Nat) (s0 : MachineData) (Q : MachineState → Prop)
    (hm : s0.dmem =⋆ Body P V) (hnlt : P.n < 1073741824) (hlevlt : P.level < 2 ^ 31)
    (hpv : ∀ k < P.n, V.ptn k = (pt k : Int)) (hsm : ∀ k < P.n, pt k < 2 ^ 31)
    (hlast : pt (P.n - 1) ≤ P.level)
    (hrdx : s0.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level)
    (hk : ∀ (s1 : MachineData) (e : Nat), H2Out P s0 s1 e → c1 < e → e < P.n →
      (∀ k, c1 ≤ k → k < e → P.level < pt k) → pt e ≤ P.level →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 163⟩) :
    ∀ d j (s : MachineData), P.n - j = d → c1 ≤ j → j < P.n →
      (∀ k, c1 ≤ k → k ≤ j → P.level < pt k) → s.dmem = s0.dmem → s.rom = s0.rom → s.df = s0.df →
      RegK [.rax, .rcx, .r14] s0 s →
      s.regs.rax.toBitVec = cellAddr 4 P.pp j → s.regs.r14.toBitVec = BitVec.ofNat 64 j →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 157⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hc1 hjn hgt hdm hrom hdf hrk hrax hr14
  have hj1 : j + 1 < P.n := by
    rcases Nat.lt_or_ge (j + 1) P.n with h | h
    · exact h
    · have : j = P.n - 1 := by omega
      have := hgt j hc1 (Nat.le_refl _); rw [‹j = P.n - 1›] at this; omega
  have hrdx' : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level := by
    have := hrk .rdx (by simp); simp only [Reg64s.get64] at this
    rw [show s.regs.rdx.toBitVec = s0.regs.rdx.toBitVec from this, hrdx]
  refine nt_h2_it P V j s Q (hdm ▸ hm) hj1 hnlt hlevlt (pt (j + 1)) (hpv _ hj1) (hsm _ hj1) hrax hr14
    hrdx' fun s1 ho hrax1 => ?_
  have hrk1 := hrk.trans ho.regs
  by_cases h : P.level < pt (j + 1)
  · simp only [h, ↓reduceIte]
    refine ih (P.n - (j + 1)) (by omega) (j + 1) s1 rfl (by omega) hj1 (fun k hk1 hk2 => ?_)
      (ho.dmem.trans hdm) (ho.rom.trans hrom) (ho.df.trans hdf) hrk1 hrax1 ho.r14
    rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
    · exact hgt k hk1 (by omega)
    · rw [show k = j + 1 by omega]; exact h
  · simp only [h, ↓reduceIte]
    exact hk s1 (j + 1) ⟨ho.dmem.trans hdm, ho.rom.trans hrom, ho.df.trans hdf, hrk1, ho.r14, ho.rcx⟩
      (by omega) hj1 (fun k hk1 hk2 => hgt k hk1 (by omega)) (by omega)

/-- `cellEnd` from the scan's facts. -/
theorem nt_cellEnd_go (ptn : Array Nat) (level e : Nat) :
    ∀ f j, (∀ k, j ≤ k → k < e → level < ptn[k]!) → ptn[e]! ≤ level → j ≤ e → e < j + f →
      Hex.GraphIso.Nauty.cellEnd.go ptn level f j = e
  | 0, j, _, _, h1, h2 => by omega
  | f + 1, j, hgt, hle, h1, h2 => by
    rw [Hex.GraphIso.Nauty.cellEnd.go]
    by_cases hj : j = e
    · subst hj; rw [if_neg (by omega)]
    · rw [if_pos (hgt j (Nat.le_refl _) (by omega))]
      exact nt_cellEnd_go ptn level e f (j + 1) (fun k h1 h2 => hgt k (by omega) h2) hle (by omega)
        (by omega)

theorem nt_cellEnd (ptn : Array Nat) (level c1 e : Nat) (he : e < ptn.size) (h1 : c1 ≤ e)
    (hgt : ∀ k, c1 ≤ k → k < e → level < ptn[k]!) (hle : ptn[e]! ≤ level) :
    Hex.GraphIso.Nauty.cellEnd ptn level c1 = e := by
  unfold Hex.GraphIso.Nauty.cellEnd
  exact nt_cellEnd_go ptn level e _ c1 hgt hle h1 (by omega)

/-- The frame after `L407fdf`'s stores (`0x5c = cell2 - 1`, `0x88 = &lab[cell1]`). -/
def ntV3 (V : BV) (P : RP) (c1 e : Nat) : BV :=
  { V with fr := setF (setF V.fr .s5c (BitVec.ofNat 32 (e - 1)).toInt) .s88 (cellAddr 4 P.pl c1).toInt }

/-- What `L407fdf` leaves at `L408020`. -/
structure H3Out (P : RP) (V : BV) (c1 e v0 : Nat) (s s1 : MachineData) : Prop where
  mem : s1.dmem =⋆ Body P (ntV3 V P c1 e)
  abs : Absent bitTbl 512 s1.dmem
  rom : s1.rom = s.rom
  df : s1.df = s.df
  regs : RegK [.rax, .rsi, .rbp] s s1
  rax : s1.regs.rax.toBitVec = BitVec.ofNat 64 0
  rbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 0
  rsi : s1.regs.rsi.toBitVec = cellAddr 8 P.g (P.M * v0)

set_option maxHeartbeats 4000000 in
/-- `L407fdf`: store `cell2 - 1` (the cell is not a singleton: `je` not taken); the first
member's row address; `m - 1 ≥ 0` (`js` not taken); to the popcount loop `L408020`. -/
theorem nt_h3 (P : RP) (V : BV) (c1 e v0 : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1) (hc1e : c1 < e) (hen : e < P.n)
    (hnlt : P.n < 1073741824)
    (hr14 : s.regs.r14.toBitVec = BitVec.ofNat 64 e)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (e - 1))
    (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl) (h40 : BitVec.ofInt 64 (V.fr .s40) = BitVec.ofNat 64 (4 * c1))
    (h28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (8 * P.M))
    (h30 : BitVec.ofInt 64 (V.fr .s30) = P.g) (hMlt : P.M < 33554432)
    (hv0 : V.lab c1 = (v0 : Int)) (hv0n : v0 < P.n)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, H3Out P V c1 e v0 s s1 →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 177⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 163⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  obtain ⟨F5c, hF5c⟩ := fr_load hm .s5c
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF5c ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm
  simp only [nt_u32, hrcx] at hdm
  obtain ⟨hm1, habs1⟩ : (dm =⋆ Body P { V with fr := setF V.fr .s5c (BitVec.ofNat 32 (e - 1)).toInt }) ∧
      Absent bitTbl 512 dm := by
    rw [← hdm]
    exact nt_fst hm habs .s5c (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  obtain ⟨F18, hF18⟩ := fr_load hm1 .s18
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only [RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 32 4 rfl,
    h18, nt_u32, hr14, nt_sw32] at hst ⊢
  sym =>
  kstep 1
  tactic =>
  have hc : st.zf = false := by
    rw [← hst]; simp only; rw [cond_z32]
    simp only [decide_eq_false_iff_not]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨F48, hF48⟩ := fr_load hm1 .s48
  obtain ⟨F40, hF40⟩ := fr_load hm1 .s40
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF48 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF40 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl,
    h40, h48]
  have hla : BitVec.ofNat 64 (4 * c1) + P.pl = cellAddr 4 P.pl c1 := by
    rw [cellAddr, BitVec.add_comm]
  rw [hla]
  obtain ⟨Fl, hFl⟩ := lab_load hm1 (show c1 < P.n by omega)
  obtain ⟨F88, hF88⟩ := fr_load hm1 .s88
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF88 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  simp only [ofNat_toNat_bv, nt_u32] at hdm
  obtain ⟨hm2, habs2⟩ : (dm2 =⋆ Body P { V with fr := setF (setF V.fr .s5c (BitVec.ofNat 32 (e - 1)).toInt) .s88 (cellAddr 4 P.pl c1).toInt }) ∧
      Absent bitTbl 512 dm2 := by
    rw [← hdm]
    exact nt_fst hm1 habs1 .s88 (by kaddr; rw [hrsp]; congr 1; try decide) rfl _
  clear hdm
  simp only [ofInt_ofBytes_toBytes 32 4 rfl, hv0, BitVec.ofInt_natCast, nt_sext v0 (by omega)]
  obtain ⟨F28, hF28⟩ := fr_load hm2 .s28
  obtain ⟨F30, hF30⟩ := fr_load hm2 .s30
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro f1 f2 f3 f4
  simp only [ofNat_toNat_bv, RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte,
    ofInt_ofBytes_toBytes 64 8 rfl, h28]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF30 ?_
    kaddr; rw [hrsp]; congr 1; try decide
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [RF.width, Track4.NautyState.setF, reduceCtorEq, ↓reduceIte, ofInt_ofBytes_toBytes 64 8 rfl, h30]
  rw [nt_row_addr P.g P.M v0]
  sym =>
  kstep 1
  tactic =>
  rename_i vt af
  have hvt : vt = BitVec.ofNat 32 (P.M - 1) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr15, BitVec.and_self]
  clear_value vt
  subst hvt
  have hsf : (BitVec.ofNat 32 (P.M - 1)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega
  refine gen_status _ _ fun st hst => ?_
  have hsf' : st.sf = false := by rw [← hst]; exact hsf
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hsf', Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 3
  tactic =>
  refine hk'.out _ ⟨hm2, habs2, rfl, rfl, by regk, ?_, ?_, rfl⟩
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl

end

end Track4.Fn.RefineP
