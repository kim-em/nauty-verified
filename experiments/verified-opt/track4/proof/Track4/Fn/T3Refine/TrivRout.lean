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

/-- **An out-step while the store is pending** (copy `c` of the body, `rdx = c2`): the memory
is read at `j = c2 - rQ c` with `c1 < j` (property (2): `lab[c1]` itself is never loaded while
its store is pending; the read value is the model's by `trivial_deferred_store_committed`), and
`rcx` (the model's `lab[c1]`) is stored there. The model's swap `lab[c1] ↔ lab[j]` is then
pending at `c1` again, with the new `lab[c1]` (the old `lab[j]`) in `rcx`. -/
theorem rout_step_pending (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (m lab : Nat → Int) (c1 c2 : Nat) (d : MachineData)
    (hF : Fx P) (hv : v < P.n) (hs : RS t P v s0 fr cell1 cell2 next m lab c1 c2 d)
    (c : Nat) (hc : c < 3) (j : Nat) (hj : j + rQ c = c2) (hlt : c1 < j) :
    Eventually (step1 t3routProg.toExecutable)
      (fun q => q.pc = oA (rI c + 6) ∧
        TvC t P v { s0 with lab := upd m j (lab c1) } fr cell1 cell2 next q.data ∧
        Held (upd m j (lab c1)) (upd (upd lab c1 (lab j)) j (lab c1)) c1 ∧
        q.data.regs.rsi = d.regs.rsi ∧ q.data.regs.rdx = d.regs.rdx ∧
        q.data.regs.r11 = d.regs.r11 ∧
        q.data.regs.rcx.toBitVec =
          BitVec.ofNat 64 ((upd (upd lab c1 (lab j)) j (lab c1)) c1).toNat ∧
        q.data.regs.rbx.toBitVec.msb =
          adj P.par v ((upd (upd lab c1 (lab j)) j (lab c1)) c1).toNat)
      ⟨d, oA (rI c)⟩ := by
  have hn := hF.nlt
  have hjn : j < P.n := by have := hs.h3; have := hs.hc2; simp only [rQ] at hj; split at hj <;> omega
  have hne : j ≠ c1 := by omega
  have hread : m j = lab j := (trivial_deferred_store_committed hs.held).1 j hne
  have hc1 : c1 < P.n := by omega
  have hl1 := hs.lok c1 hc1
  have hlj := hs.lok j hjn
  have hc2n : c2 < P.n := by have := hs.h3; have := hs.hc2; omega
  refine eventually_weaken _ _ _ _ ?_ (rout_blk_step t P v s0 fr cell1 cell2 next d hF hv c hc m
    c2 j hj hc2n (by rw [hread]; exact hlj) (lab c1) ⟨by omega, by omega⟩ hs.tvc
    hs.rdx (by rw [hs.rcx, ro_ofInt_toNat hl1.1]))
  rintro q ⟨hpc, htv, e1, e2, e3, hrcx, hrbx⟩
  refine ⟨hpc, htv, held_swap hs.held hne, e1, e2, e3, ?_, ?_⟩ <;> rw [swap_c1 lab hne, ← hread]
  · exact hrcx
  · exact hrbx

/-- Over a label directive. -/
theorem ro_label {Q : MachineState → Prop} (k : Nat) (l : String)
    (h : t3routProg[k]? = some (Kraken.Directive.label l)) (d : MachineData)
    (hQ : Eventually (step1 t3routProg.toExecutable) Q ⟨d, oA (k + 1)⟩) :
    Eventually (step1 t3routProg.toExecutable) Q ⟨d, oA k⟩ := by
  refine step_at h ?_
  exact hQ

set_option maxHeartbeats 4000000 in
/-- **`.Lro_1`** (26): `c2 = c1 + 1`, one out-step (copy 2), `--c2`; the new `lab[c1]` in the
row: `.Lro_in`; else `c1 = c2`: `.Lro_end`. -/
theorem ro_1 (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int) (m lab : Nat → Int) (c1 : Nat)
    (d : MachineData) (hF : Fx P) (hv : v < P.n)
    (hs : RS t P v s0 fr cell1 cell2 next m lab c1 (c1 + 1) d)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 (c1 + 1 : Nat) = some res) :
    Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
      ⟨d, oA 26⟩ := by
  have hn := hF.nlt
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => rw [split_zero _ _ _ _ _ (by omega)] at hsp; exact absurd hsp (by simp)
    | succ k' => exact ⟨k', rfl⟩
  rw [split_out _ _ _ _ _ _ (by omega) hs.out,
    show (((c1 + 1 : Nat) : Int) - 1) = ((c1 : Nat) : Int) by omega] at hsp
  have hc1 : c1 < P.n := by have := hs.h3; have := hs.hc2; omega
  have hc2 : c1 + 1 < P.n := by have := hs.h3; have := hs.hc2; omega
  have hlok' := hs.lok.swap' hc1 hc2
  refine ro_label 26 "L40acd1" (by decide) d ?_
  refine eventually_trans _ _ _ _
    (rout_step_pending t P v s0 fr cell1 cell2 next m lab c1 (c1 + 1) d hF hv hs 2 (by decide)
      (c1 + 1) (by simp [rQ]) (by omega)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, htv, hheld, e1, e2, e3, hrcx, hrbx⟩
  obtain rfl : pc1 = oA 33 := hpc
  generalize upd (upd lab c1 (lab (c1 + 1))) (c1 + 1) (lab c1) = lab' at hheld hrcx hrbx hsp hlok'
  generalize upd m (c1 + 1) (lab c1) = m' at htv hheld
  have hrdx : d1.regs.rdx.toBitVec = BitVec.ofNat 64 (c1 + 1) := by rw [e2]; exact hs.rdx
  have hrsi : d1.regs.rsi.toBitVec = BitVec.ofNat 64 c1 := by rw [e1]; exact hs.rsi
  have hdec : BitVec.ofNat 64 (c1 + 1) - 1#64 = BitVec.ofNat 64 c1 := ro_dec (c1 + 1) (by omega)
  have h1 := hs.h1
  have h3 : c1 ≤ cell2 := by have := hs.h3; omega
  have hcl := hs.hc2
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  have hsf : st.sf = adj P.par v (lab' c1).toNat := by
    rw [← hst]
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      BitVec.and_self]
    exact hrbx
  sym => kstep 1; tactic =>
  simp only [hsf]
  cases hadj : adj P.par v (lab' c1).toNat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ro_end t P v s0 fr cell1 cell2 next K k' res m' lab' c1 _ hF
      ⟨htv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hheld, hrsi, ?_, hrcx, hlok',
        h1, Nat.le_refl _, h3, hcl, hadj⟩ (by omega) hsp
    tsimp; rw [hrdx]; exact hdec
  · simp only [↓reduceIte]
    refine ro_in t P v s0 fr cell1 cell2 next K k' res m' lab' c1 c1 _ hF
      (htv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hheld hrsi ?_ hrcx hlok'
      h1 (Nat.le_refl _) h3 hcl hadj (by omega) hsp
    tsimp; rw [hrdx]; exact hdec

set_option maxHeartbeats 8000000 in
/-- **`.Lro_2`** (5, the loop head): `c2 ≥ c1 + 2`, `r11 = c1 + 1`; two out-steps per pass
(copies 0 and 1, reading `lab[c2]`, `lab[c2 - 1]`, both `> c1`), by induction on the fuel. -/
theorem ro_2 (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K : Nat) (res : (Nat → Int) × Int × Int) (c1 : Nat) (hF : Fx P) (hv : v < P.n) :
    ∀ (k : Nat) (m lab : Nat → Int) (c2 : Nat) (d : MachineData),
      RS t P v s0 fr cell1 cell2 next m lab c1 c2 d → c1 + 2 ≤ c2 →
      d.regs.r11.toBitVec = BitVec.ofNat 64 (c1 + 1) →
      k ≤ K → split P.par v k lab c1 c2 = some res →
      Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
        ⟨d, oA 5⟩ := by
  have hn := hF.nlt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro m lab c2 d hs h12 hr11 hk hsp
  obtain ⟨k1, rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => rw [split_zero _ _ _ _ _ (by omega)] at hsp; exact absurd hsp (by simp)
    | succ k' => exact ⟨k', rfl⟩
  rw [split_out _ _ _ _ _ _ (by omega) hs.out,
    show ((c2 : Int) - 1) = (((c2 - 1 : Nat) : Nat) : Int) by omega] at hsp
  have hc1 : c1 < P.n := by have := hs.h3; have := hs.hc2; omega
  have hc2 : c2 < P.n := by have := hs.h3; have := hs.hc2; omega
  have hlok1 := hs.lok.swap' hc1 hc2
  -- the second out-step's fuel, stated before `kstep` touches the casts
  have hF2 : THide (∀ lab1 : Nat → Int, adj P.par v (lab1 c1).toNat = false →
      split P.par v k1 lab1 c1 (((c2 - 1 : Nat) : Nat) : Int) = some res →
      ∃ k2, k1 = k2 + 1 ∧ split P.par v k2 (upd (upd lab1 c1 (lab1 (c2 - 1))) (c2 - 1) (lab1 c1)) c1
        (((c2 - 2 : Nat) : Nat) : Int) = some res) := by
    intro lab1 ha h
    cases k1 with
    | zero => rw [split_zero _ _ _ _ _ (by omega)] at h; exact absurd h (by simp)
    | succ k2 =>
      refine ⟨k2, rfl, ?_⟩
      rw [split_out _ _ _ _ _ _ (by omega) ha,
        show (((c2 - 1 : Nat) : Int) - 1) = (((c2 - 2 : Nat) : Nat) : Int) by omega] at h
      exact h
  have hspH : THide (split P.par v k1 (upd (upd lab c1 (lab c2)) c2 (lab c1)) c1
      (((c2 - 1 : Nat) : Nat) : Int) = some res) := hsp
  clear hsp
  have h1 := hs.h1
  have h3 := hs.h3
  have hcl := hs.hc2
  refine ro_label 5 "L40ac8e" (by decide) d ?_
  refine eventually_trans _ _ _ _
    (rout_step_pending t P v s0 fr cell1 cell2 next m lab c1 c2 d hF hv hs 0 (by decide)
      c2 (by simp [rQ]) (by omega)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, htv, hheld, e1, e2, e3, hrcx, hrbx⟩
  obtain rfl : pc1 = oA 12 := hpc
  generalize upd (upd lab c1 (lab c2)) c2 (lab c1) = lab1 at hheld hrcx hrbx hspH hlok1
  generalize upd m c2 (lab c1) = m1 at htv hheld
  have hrdx : d1.regs.rdx.toBitVec = BitVec.ofNat 64 c2 := by rw [e2]; exact hs.rdx
  have hrsi : d1.regs.rsi.toBitVec = BitVec.ofNat 64 c1 := by rw [e1]; exact hs.rsi
  have hr11' : d1.regs.r11.toBitVec = BitVec.ofNat 64 (c1 + 1) := by rw [e3]; exact hr11
  have hrdx' : d1.regs.rdx.toBitVec = BitVec.ofNat 64 ((c2 - 1) + 1) := by
    rw [hrdx, show c2 - 1 + 1 = c2 by omega]
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  have hsf : st.sf = adj P.par v (lab1 c1).toNat := by
    rw [← hst]
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      BitVec.and_self]
    exact hrbx
  sym => kstep 1; tactic =>
  simp only [hsf]
  cases hadj : adj P.par v (lab1 c1).toNat
  case true =>
    simp only [↓reduceIte]
    exact ro_inA t P v s0 fr cell1 cell2 next K k1 res m1 lab1 c1 (c2 - 1) _ hF
      (htv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hheld hrsi hrdx' hrcx hlok1
      h1 (by omega) (by omega) hcl hadj (by omega) hspH.out
  case false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- the second copy, at `c2 - 1`
  have hs1 : RS t P v s0 fr cell1 cell2 next m1 lab1 c1 c2 { d1 with status := st } :=
    ⟨htv.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hheld, hrsi, hrdx, hrcx,
      hlok1, h1, by omega, h3, hcl, hadj⟩
  obtain ⟨k2, rfl, hsp⟩ := hF2.out lab1 hadj hspH.out
  have hc2' : c2 - 1 < P.n := by omega
  have hlok2 := hlok1.swap' hc1 hc2'
  refine eventually_trans _ _ _ _
    (rout_step_pending t P v s0 fr cell1 cell2 next m1 lab1 c1 c2 _ hF hv hs1 1 (by decide)
      (c2 - 1) (by simp [rQ]; omega) (by omega)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, htv2, hheld2, f1, f2, f3, hrcx2, hrbx2⟩
  obtain rfl : pc2 = oA 20 := hpc
  generalize upd (upd lab1 c1 (lab1 (c2 - 1))) (c2 - 1) (lab1 c1) = lab2 at hheld2 hrcx2 hrbx2 hsp hlok2
  generalize upd m1 (c2 - 1) (lab1 c1) = m2 at htv2 hheld2
  have grdx : d2.regs.rdx.toBitVec = BitVec.ofNat 64 c2 := by rw [f2]; exact hrdx
  have grsi : d2.regs.rsi.toBitVec = BitVec.ofNat 64 c1 := by rw [f1]; exact hrsi
  have gr11 : d2.regs.r11.toBitVec = BitVec.ofNat 64 (c1 + 1) := by rw [f3]; exact hr11'
  have hsub : BitVec.ofNat 64 c2 - BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 (c2 - 2) := by
    have : BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 2 := by decide
    rw [this]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsub' : BitVec.ofNat 64 c2 - 2#64 = BitVec.ofNat 64 (c2 - 2) := by
    rw [← hsub]; rfl
  -- the compare's outcomes, stated before `kstep`
  have hg : decide ((BitVec.ofNat 64 (c1 + 1)).toInt < (BitVec.ofNat 64 (c2 - 2)).toInt) =
      decide (c1 + 1 < c2 - 2) := by
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hz : decide (BitVec.ofNat 64 (c2 - 2) = BitVec.ofNat 64 (c1 + 1)) = decide (c2 - 2 = c1 + 1) :=
    decide_eq_decide.mpr (ro_ofNat_inj (by omega) (by omega))
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun st2 hst2 => ?_
  have hsf2 : st2.sf = adj P.par v (lab2 c1).toNat := by
    rw [← hst2]
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      BitVec.and_self]
    exact hrbx2
  sym => kstep 1; tactic =>
  simp only [hsf2]
  have hs2 : ∀ (dd : MachineData) (cc : Nat), cc = c2 - 2 →
      TvC t P v { s0 with lab := m2 } fr cell1 cell2 next dd →
      dd.regs.rsi.toBitVec = BitVec.ofNat 64 c1 → dd.regs.rdx.toBitVec = BitVec.ofNat 64 cc →
      dd.regs.rcx.toBitVec = BitVec.ofNat 64 (lab2 c1).toNat →
      adj P.par v (lab2 c1).toNat = false →
      RS t P v s0 fr cell1 cell2 next m2 lab2 c1 cc dd := fun dd cc hcc a b c e f =>
    ⟨a, hheld2, b, c, e, hlok2, h1, by omega, by omega, hcl, f⟩
  cases hadj2 : adj P.par v (lab2 c1).toNat
  case true =>
    simp only [↓reduceIte]
    refine ro_in t P v s0 fr cell1 cell2 next K k2 res m2 lab2 c1 (c2 - 2) _ hF
      (htv2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hheld2 grsi ?_ hrcx2 hlok2
      h1 (by omega) (by omega) hcl hadj2 (by omega) hsp
    tsimp; rw [grdx]; first | exact hsub | exact hsub'
  case false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i x st3
  have hcg : (!st3.zf && (st3.sf == st3.of)) = decide (c1 + 1 < c2 - 2) := by
    simp only [st3, x]
    rw [cond_g64]
    tsimp
    rw [grdx, gr11, hsub', hg]
  have hcz : st3.zf = decide (c2 - 2 = c1 + 1) := by
    simp only [st3, x]
    rw [cond_z64]
    tsimp
    rw [grdx, gr11, hsub', hz]
  clear_value x st3
  sym => kstep 1; tactic =>
  simp only [hcg]
  by_cases hgt : c1 + 1 < c2 - 2
  · simp only [hgt, decide_true, ↓reduceIte]
    refine ih k2 (by omega) m2 lab2 (c2 - 2) _ (hs2 _ _ rfl
      (htv2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) grsi ?_ hrcx2 hadj2)
      (by omega) gr11 (by omega) hsp
    tsimp; rw [grdx]; first | exact hsub | exact hsub'
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    simp only [hcz]
    by_cases heq : c2 - 2 = c1 + 1
    · simp only [heq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ro_1 t P v s0 fr cell1 cell2 next K k2 res m2 lab2 c1 _ hF hv ?_ (by omega) ?_
      · exact hs2 _ _ heq.symm (htv2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) grsi
          (by tsimp; rw [grdx, ← heq]; first | exact hsub | exact hsub') hrcx2 hadj2
      · rw [heq] at hsp; exact hsp
    · simp only [heq, decide_false, Bool.not_false, ↓reduceIte]
      have he : c2 - 2 = c1 := by omega
      refine ro_end t P v s0 fr cell1 cell2 next K k2 res m2 lab2 c1 _ hF ?_ (by omega) ?_
      · exact hs2 _ _ he.symm (htv2.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) grsi
          (by tsimp; rw [grdx, ← he]; first | exact hsub | exact hsub') hrcx2 hadj2
      · rw [he] at hsp; exact hsp

set_option maxHeartbeats 4000000 in
/-- **`t3_rout`'s entry** (0): from `.Lt_out` with the model's array in memory and `rcx`
`= lab[c1]` (not in the row), `c1 ≤ c2`: dispatch on `c2 - c1` (0: `.Lro_end`, 1: `.Lro_1`,
`≥ 2`: `.Lro_2` with `r11 = c1 + 1`), to the exits `RoutX`. -/
theorem ro_run (t : MachineData) (P : TP) (v : Nat) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) (K k : Nat) (res : (Nat → Int) × Int × Int) (lab : Nat → Int) (c1 c2 : Nat)
    (d : MachineData) (hF : Fx P) (hv : v < P.n)
    (hs : RS t P v s0 fr cell1 cell2 next lab lab c1 c2 d)
    (hk : k ≤ K) (hsp : split P.par v k lab c1 c2 = some res) :
    Eventually (step1 t3routProg.toExecutable) (RoutX t P v s0 fr cell1 cell2 next K res)
      ⟨d, oA 0⟩ := by
  have hn := hF.nlt
  have hc2 : c2 < P.n := by have := hs.h3; have := hs.hc2; omega
  have h2 := hs.h2
  have hrsi := hs.rsi
  have hrdx := hs.rdx
  have hz1 : decide (BitVec.ofNat 64 c1 = BitVec.ofNat 64 c2) = decide (c1 = c2) :=
    decide_eq_decide.mpr (ro_ofNat_inj (by omega) (by omega))
  have hz2 : decide (BitVec.ofNat 64 c2 = BitVec.ofNat 64 (c1 + 1)) = decide (c2 = c1 + 1) :=
    decide_eq_decide.mpr (ro_ofNat_inj (by omega) (by omega))
  have hs1 : BitVec.ofNat 64 c1 + BitVec.ofInt 64 (Int64.toInt 1) = BitVec.ofNat 64 (c1 + 1) := by
    rw [← ofNat64_add_one c1]; rfl
  have hspH : THide (split P.par v k lab c1 c2 = some res) := hsp
  clear hsp
  sym =>
  kstep 1
  tactic =>
  rename_i x st
  have hcz : st.zf = decide (c1 = c2) := by
    simp only [st, x]
    rw [cond_z64]
    tsimp
    rw [hrsi, hrdx, hz1]
  clear_value x st
  sym => kstep 1; tactic =>
  simp only [hcz]
  by_cases he : c1 = c2
  · subst he
    simp only [decide_true, ↓reduceIte]
    exact ro_end t P v s0 fr cell1 cell2 next K k res lab lab c1 _ hF
      ⟨hs.tvc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hs.held, hs.rsi, hs.rdx,
        hs.rcx, hs.lok, hs.h1, hs.h2, hs.h3, hs.hc2, hs.out⟩ hk hspH.out
  simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i x2 st2
  have hcz2 : st2.zf = decide (c2 = c1 + 1) := by
    simp only [st2, x2]
    rw [cond_z64]
    tsimp
    rw [hrsi, hrdx, hs1, hz2]
  clear_value x2 st2
  sym => kstep 1; tactic =>
  simp only [hcz2]
  by_cases he2 : c2 = c1 + 1
  · subst he2
    simp only [decide_true, ↓reduceIte]
    exact ro_1 t P v s0 fr cell1 cell2 next K k res lab lab c1 _ hF hv
      ⟨hs.tvc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hs.held, hs.rsi, hs.rdx,
        hs.rcx, hs.lok, hs.h1, hs.h2, hs.h3, hs.hc2, hs.out⟩ hk hspH.out
  simp only [he2, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact ro_2 t P v s0 fr cell1 cell2 next K res c1 hF hv k lab lab c2 _
    ⟨hs.tvc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hs.held, hs.rsi, hs.rdx,
      hs.rcx, hs.lok, hs.h1, hs.h2, hs.h3, hs.hc2, hs.out⟩ (by omega) (by tsimp; rw [hrsi]; exact hs1)
    hk hspH.out

end

end Track3.Refine
