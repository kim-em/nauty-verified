import Track4.Fn.T3Refine.TrivRoutBlk

/-!
# `t3_rout`: the run of out-steps at a fixed `c1` (DM-T1/T2)

`RS … m lab c1 c2 d` is the run's state: the memory's array is `m`, the model's (the C's) is
`lab`, they differ at most at `c1` (`Held m lab c1`), and `rcx` holds the model's `lab[c1]`
(not in the row). `RoutX K res` is what every exit of `t3_rout` delivers: the memory's array is
the model's again (the deferred store is committed), at `.Lt_part` with `split`'s remaining
fuel below `K`, at `.Lt_parted` with `split`'s result, or (all of the cell out of the row) at
`.Lt_cell` with `prev = cell1`, `cell1 = next`.

Directives (`t3routProg`): 0 entry; 5 `.Lro_2` (blocks at 6, 14); 26 `.Lro_1` (block at 27);
36 `.Lro_end`; 46 `.Lro_inA`; 48 `.Lro_in`; exits `jmp` at 42 (`.Lt_cell`), 45 and 55
(`.Lt_parted`), 53 (`.Lt_part`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3routProg]

/-- The run's state inside `t3_rout` (the deferred store pending). -/
structure RS (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (m lab : Nat → Int) (c1 c2 : Nat) (d : MachineData) : Prop where
  tvc : TvC t P v { s0 with lab := m } fr cell1 cell2 next d
  held : Held m lab c1
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat
  lok : TvLabOk P lab
  h1 : cell1 ≤ c1
  h2 : c1 ≤ c2
  h3 : c2 ≤ cell2
  hc2 : cell2 < P.n
  out : adj P.par v (lab c1).toNat = false

/-- **The exits of `t3_rout`**: the memory holds the model's array at each. -/
def RoutX (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K : Nat) (res : (Nat → Int) × Int × Int) (q : MachineState) : Prop :=
  (q.pc = oA 54 + -4670 ∧ ∃ (lab1 : Nat → Int) (c1n : Nat) (c2n : Int) (j : Nat), j < K ∧
      split P.par v j lab1 c1n c2n = some res ∧
      TvC t P v { s0 with lab := lab1 } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofNat 64 c1n ∧ q.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2n ∧
      cell1 ≤ c1n ∧ (c1n : Int) ≤ c2n ∧ c2n ≤ cell2 ∧ TvLabOk P lab1) ∨
  ((q.pc = oA 46 + -4612 ∨ q.pc = oA 56 + -4637) ∧
      TvC t P v { s0 with lab := res.1 } fr cell1 cell2 next q.data ∧
      q.data.regs.rsi.toBitVec = BitVec.ofInt 64 res.2.1 ∧
      q.data.regs.rdx.toBitVec = BitVec.ofInt 64 res.2.2 ∧
      res.2.1 = res.2.2 + 1 ∧ (cell1 : Int) ≤ res.2.1 ∧ res.2.2 ≤ cell2 ∧ TvLabOk P res.1) ∨
  (q.pc = oA 43 + -4677 ∧ res.2.1 = cell1 ∧ res.2.2 = (cell1 : Int) - 1 ∧
      TvB t P v { s0 with lab := res.1 } fr q.data ∧
      q.data.regs.r8.toBitVec = BitVec.ofInt 64 next ∧
      q.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1 ∧ TvLabOk P res.1)

/-- The store `movl %ecx, (%r12,%rsi,4)` that commits the deferred `lab[c1]`: its address. -/
theorem ro_c1_addr (P : TP) (c1 : Nat) (h : c1 < 2 ^ 31) :
    cellAddr 4 P.pl c1 = P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 c1).toInt * ((4 : Nat) : Int)) := by
  rw [idx_addrK 4 _ (by omega), cellAddr]

theorem ro_ofInt_toNat {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

theorem ro_lo32 {P : TP} {x : Int} (h0 : 0 ≤ x) (h1 : x < P.n) (hn : P.n < 1073741824) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 x.toNat)).toInt = x := by
  rw [← ro_ofInt_toNat h0]; exact tv_lo32_val' ⟨by omega, by omega⟩

theorem ro_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

theorem ro_dec (c : Nat) (h : 1 ≤ c) : BitVec.ofNat 64 c - 1#64 = BitVec.ofNat 64 (c - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [← ofNat64_add_one k, BitVec.add_sub_cancel]; rfl

set_option maxHeartbeats 4000000 in
/-- **`.Lro_end`** (36): `c1 = c2`, the last out-step's swap is with itself. The deferred
store `lab[c1] = rcx` (37) commits the model's array; then `.Lt_cell` (no vertex of the cell in
the row: `c1 = cell1`) or `.Lt_parted` with `c2 = c1 - 1`. -/
theorem ro_end (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int) (m lab : Nat → Int) (c1 : Nat)
    (d : MachineData) (hF : Fx P) (hs : RS t P v s0 fr cell1 cell2 next m lab c1 c1 d)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 c1 = some res) :
    Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
      ⟨d, oA 36⟩ := by
  have hn := hF.nlt
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => rw [split_zero _ _ _ _ _ (by omega)] at hsp; exact absurd hsp (by simp)
    | succ k' => exact ⟨k', rfl⟩
  rw [split_self _ _ _ _ _ hs.out, Option.some.injEq] at hsp
  subst hsp
  have hc1 : c1 < P.n := by have := hs.h3; have := hs.hc2; omega
  have hl := hs.lok c1 hc1
  obtain ⟨-, hcm⟩ := trivial_deferred_store_committed hs.held
  have hst := lab_store hs.tvc.b.at_.mem hc1 (lab c1)
  rw [show ({ ({ s0 with lab := m } : St) with lab := upd m c1 (lab c1) } : St) =
    { s0 with lab := lab } by simp only [hcm]] at hst
  obtain ⟨Fl, hm1⟩ := lab_load hs.tvc.b.at_.mem hc1
  have ea := ro_c1_addr P c1 (by omega)
  have hrs := hs.rsi
  have hr8 := hs.tvc.r8
  have hb1 : ((cell1 : Nat) : Int) ≤ ((c1 : Nat) : Int) := by have := hs.h1; omega
  have hb2 : ((c1 : Nat) : Int) - 1 ≤ ((cell2 : Nat) : Int) := by have := hs.h3; omega
  have hb3 : cell1 < 2 ^ 63 := by have := hs.h1; omega
  have hinj := ro_ofNat_inj (a := c1) (b := cell1) (by omega) hb3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm1 ?_
    tsimp
    rw [hs.tvc.b.mapT.r12, hrs, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hs.tvc.b.mapT.r12, hrs, ← ea, hs.rcx, ro_lo32 hl.1 hl.2 hn]
  have hTv : TvC t P v { s0 with lab := lab } fr cell1 cell2 next
      { d with dmem := Mem.storeInt d.dmem (cellAddr 4 P.pl c1) 4 (lab c1) } :=
    ⟨hs.tvc.b.mem hst hs.tvc.b.at_.fix ⟨hs.tvc.b.loc.lc, hs.tvc.b.loc.hint, hs.tvc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, hs.tvc.r8, hs.tvc.r9, hs.tvc.r10⟩
  sym =>
  kstep 1
  tactic =>
  rename_i x st
  have hcnd : st.zf = decide (c1 = cell1) := by
    simp only [st, x]
    rw [cond_z64]
    tsimp
    rw [hrs, hr8]
    exact decide_eq_decide.mpr hinj
  clear_value x st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases he : c1 = cell1
  · subst he
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 3; tactic =>
    refine .done _ (Or.inr (Or.inr ⟨rfl, rfl, rfl, hTv.b.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      ?_, ?_, hs.lok⟩))
    · tsimp; exact hs.tvc.r10
    · tsimp; exact hr8
  · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine .done _ (Or.inr (Or.inl ⟨Or.inl rfl,
      hTv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, by dsimp only; omega,
      hb1, hb2, hs.lok⟩))
    · tsimp; rw [hrs, BitVec.ofInt_natCast]
    · tsimp; rw [hs.rdx]; exact tv_ofNat_sub_one c1

set_option maxHeartbeats 4000000 in
/-- **`.Lro_in`** (48): the last swap put a row vertex at `c1` (`lab[c1]`, the model's, in
`rcx`). The deferred store `lab[c1] = rcx` (49) commits the model's array, `++c1`; on to
`.Lt_part` (`c1 ≤ c2`) or `.Lt_parted`. -/
theorem ro_in (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int) (m lab : Nat → Int) (c1 c2 : Nat)
    (d : MachineData) (hF : Fx P)
    (htvc : TvC t P v { s0 with lab := m } fr cell1 cell2 next d) (hheld : Held m lab c1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat) (hlok : TvLabOk P lab)
    (h1 : cell1 ≤ c1) (h2 : c1 ≤ c2) (h3 : c2 ≤ cell2) (hc2 : cell2 < P.n)
    (hin : adj P.par v (lab c1).toNat = true)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 c2 = some res) :
    Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
      ⟨d, oA 48⟩ := by
  have hn := hF.nlt
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => rw [split_zero _ _ _ _ _ (by omega)] at hsp; exact absurd hsp (by simp)
    | succ k' => exact ⟨k', rfl⟩
  rw [split_in _ _ _ _ _ _ (by omega) hin] at hsp
  have hc1 : c1 < P.n := by omega
  have hl := hlok c1 hc1
  obtain ⟨-, hcm⟩ := trivial_deferred_store_committed hheld
  have hst := lab_store htvc.b.at_.mem hc1 (lab c1)
  rw [show ({ ({ s0 with lab := m } : St) with lab := upd m c1 (lab c1) } : St) =
    { s0 with lab := lab } by simp only [hcm]] at hst
  obtain ⟨Fl, hm1⟩ := lab_load htvc.b.at_.mem hc1
  have ea := ro_c1_addr P c1 (by omega)
  -- the exits' facts, stated before `kstep` touches the casts
  have hX : THide (if c2 < c1 + 1 then
      (((c1 : Int) + 1 = (c2 : Int) + 1 ∧ (cell1 : Int) ≤ (c1 : Int) + 1 ∧ (c2 : Int) ≤ cell2) ∧
        split P.par v k' lab ((c1 : Int) + 1) c2 = some (lab, (c1 : Int) + 1, (c2 : Int)))
    else (k' < K ∧ cell1 ≤ c1 + 1 ∧ (((c1 + 1 : Nat) : Int) ≤ c2) ∧ (c2 : Int) ≤ cell2 ∧
        split P.par v k' lab ((c1 + 1 : Nat) : Int) c2 = some res)) := by
    split
    · exact ⟨⟨by omega, by omega, by omega⟩, split_gt' _ _ _ _ _ _ (by omega)⟩
    · exact ⟨by omega, by omega, by omega, by omega,
        by rw [show ((c1 + 1 : Nat) : Int) = (c1 : Int) + 1 by omega]; exact hsp⟩
  have hs1 : BitVec.ofNat 64 c1 + 1 = BitVec.ofNat 64 (c1 + 1) := ofNat64_add_one c1
  have hgt : decide ((BitVec.ofNat 64 c2).toInt < (BitVec.ofNat 64 (c1 + 1)).toInt) =
      decide (c2 < c1 + 1) := by
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    exact decide_eq_decide.mpr (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm1 ?_
    tsimp
    rw [htvc.b.mapT.r12, hrsi, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [htvc.b.mapT.r12, hrsi, ← ea, hrcx, ro_lo32 hl.1 hl.2 hn]
  have hTv : TvC t P v { s0 with lab := lab } fr cell1 cell2 next
      { d with dmem := Mem.storeInt d.dmem (cellAddr 4 P.pl c1) 4 (lab c1) } :=
    ⟨htvc.b.mem hst htvc.b.at_.fix ⟨htvc.b.loc.lc, htvc.b.loc.hint, htvc.b.loc.maxpos⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl, htvc.r8, htvc.r9, htvc.r10⟩
  sym =>
  kstep 2
  tactic =>
  rename_i x st
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (c2 < c1 + 1) := by
    simp only [st, x]
    rw [cond_g64]
    tsimp
    rw [hrsi, hrdx, hs1, hgt]
  clear_value x st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c2 < c1 + 1
  · simp only [hlt, decide_true, ↓reduceIte]
    have hX' := hX.out
    rw [if_pos hlt] at hX'
    obtain ⟨⟨q1, q2, q3⟩, hsp'⟩ := hX'
    rw [hsp', Option.some.injEq] at hsp
    subst hsp
    sym => kstep 1; tactic =>
    refine .done _ (Or.inr (Or.inl ⟨Or.inr rfl,
      hTv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, q1, q2, q3, hlok⟩))
    · tsimp; rw [hrsi]; show _ = BitVec.ofInt 64 ((c1 : Int) + 1)
      rw [show ((c1 : Int) + 1) = ((c1 + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
      exact hs1
    · tsimp; rw [hrdx, BitVec.ofInt_natCast]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hX' := hX.out
    rw [if_neg hlt] at hX'
    obtain ⟨q1, q2, q3, q4, hsp'⟩ := hX'
    sym => kstep 1; tactic =>
    refine .done _ (Or.inl ⟨rfl, lab, c1 + 1, c2, k', q1, hsp',
      hTv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, q2, q3, q4, hlok⟩)
    · tsimp; rw [hrsi]; exact hs1
    · tsimp; rw [hrdx, BitVec.ofInt_natCast]

set_option maxHeartbeats 4000000 in
/-- **`.Lro_inA`** (46): the first copy's swap put a row vertex at `c1`; `--c2`, then `.Lro_in`. -/
theorem ro_inA (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int) (m lab : Nat → Int) (c1 c2 : Nat)
    (d : MachineData) (hF : Fx P)
    (htvc : TvC t P v { s0 with lab := m } fr cell1 cell2 next d) (hheld : Held m lab c1)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 (c2 + 1))
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat) (hlok : TvLabOk P lab)
    (h1 : cell1 ≤ c1) (h2 : c1 ≤ c2) (h3 : c2 ≤ cell2) (hc2 : cell2 < P.n)
    (hin : adj P.par v (lab c1).toNat = true)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 c2 = some res) :
    Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
      ⟨d, oA 46⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine ro_in t P v s0 fr cell1 cell2 next K k res m lab c1 c2 _ hF
    (htvc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hheld hrsi ?_ hrcx hlok
    h1 h2 h3 hc2 hin hk hsp
  have := ro_dec (c2 + 1) (by omega)
  rw [Nat.add_sub_cancel] at this
  tsimp; rw [hrdx]; exact this

end

end Track3.Refine
