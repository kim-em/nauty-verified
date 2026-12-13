import Track4.Fn.T3Refine.TrivDefs

/-!
# The trivial pass: the partition loop `.Lt_part` (model `split`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `.Lt_part` to the membership test: `c1 > c2` exits; otherwise `labc1 = lab[c1]` (`rcx`),
its word (`rax`) and bit (`rbx`). -/
theorem tp_load (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (c1 : Nat) (c2 : Int) (hc1 : c1 ≤ P.n)
    (hc : TvC t P v s fr cell1 cell2 next d) (hc2lo : -1 ≤ c2) (hc2 : c2 < P.n)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 c2)
    (hX : THide (c2 < c1 → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 159⟩))
    (hK : THide (c1 ≤ c2 → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      d'.regs.rcx.toBitVec = BitVec.ofNat 64 (s.lab c1).toNat →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 ((s.lab c1).toNat / 64) →
      d'.regs.rbx.toBitVec = bit (s.lab c1).toNat →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 149⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 141⟩ := by
  have e1 : (BitVec.ofNat 64 c1).toInt = c1 := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofInt 64 c2).toInt = c2 := tv_toInt_ofInt64 (by omega) (by omega)
  have f1 : ¬ c2 < (c1 : Int) → c1 < P.n ∧ (c1 : Int) ≤ c2 := fun h => ⟨by omega, by omega⟩
  have f2 : c1 < P.n → (s.lab c1).toNat < P.n ∧ s.lab c1 = ((s.lab c1).toNat : Int) :=
    fun h => by have := hlab c1 h; omega
  sym =>
  kstep 1
  tactic =>
  rename_i a st
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (c2 < (c1 : Int)) := by
    simp only [st, a]
    rw [cond_g64]
    tsimp
    rw [hrsi, hrdx, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c2 < (c1 : Int)
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out hlt _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hc1, hle⟩ := f1 hlt
    obtain ⟨hL, hLe⟩ := f2 hc1
    obtain ⟨Fl, hl⟩ := lab_load hc.b.at_.mem hc1
    have e4 : P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 c1).toInt * ((4 : Nat) : Int)) =
        cellAddr 4 P.pl c1 := by
      rw [idx_addrK 4 c1 (by omega), cellAddr]
    have e5 := tv_sx_nat hLe (Nat.lt_trans hL (Nat.lt_trans hn (by decide)))
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hl ?_
      tsimp
      rw [hc.b.mapT.r12, hrsi, ← e4]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    rename_i cnt
    have hcnt : cnt = 6 := rfl
    clear_value cnt
    subst hcnt
    simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i cnt
    have hcnt : cnt = (s.lab c1).toNat % 64 := by
      simp only [cnt]
      rw [tv_cnt_eq, e5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hL (by omega))]
    clear_value cnt; subst hcnt
    have eax : BitVec.ofNat 64 (s.lab c1).toNat >>> 6 = BitVec.ofNat 64 ((s.lab c1).toNat / 64) :=
      tv_shr6 (Nat.lt_trans hL (Nat.lt_trans hn (by decide)))
    by_cases h0 : (s.lab c1).toNat % 64 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hK.out hle _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
        ?_ ?_ ?_
      · tsimp; exact e5
      · tsimp; rw [e5]; exact eax
      · tsimp; rw [← tv_bit_eq, h0]; rfl
    · have hc0 : ((s.lab c1).toNat % 64 == 0) = false := by simpa using h0
      simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
      sym => kstep 0; tactic =>
      split <;> (sym => kstep 0; tactic =>
        refine hK.out hle _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
          ?_ ?_ ?_
        · tsimp; exact e5
        · tsimp; rw [e5]; exact eax
        · tsimp; rw [← tv_bit_eq]; rfl)

set_option maxHeartbeats 1000000 in
/-- The membership test `ISELEMENT(gptr, labc1)`: `++c1` back to the head, or the swap
branch `.Lt_out`. -/
theorem tp_test (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hv : v < P.n) (c1 : Nat) (L : Nat) (hL : L < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (L / 64))
    (hrbx : d.regs.rbx.toBitVec = bit L)
    (hIn : THide (adj P.par v L = true → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (c1 + 1) → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 141⟩))
    (hOut : THide (adj P.par v L = false → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx → d'.regs.rcx = d.regs.rcx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 153⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 149⟩ := by
  have hn := hF.nlt
  have hwi : P.M * v + L / 64 < P.M * P.n := by
    have h1 := hF.nM
    have h2 : P.M * (v + 1) ≤ P.M * P.n := Nat.mul_le_mul_left _ hv
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hMn : P.M * P.n ≤ 2 ^ 25 * 2 ^ 30 := Nat.mul_le_mul (by have := hF.Mlt; omega) (by omega)
  have hMv : 8 * (P.M * v) < 2 ^ 63 := by
    have : P.M * v ≤ P.M * P.n := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨Fg, hg⟩ := g_load hc.b.at_.mem hwi
  have eg := tv_gRow_addr P v (L / 64) (by omega) hMv
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hg ?_
    tsimp
    rw [hc.b.rdi, hrax, eg]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  refine gen_status _ _ fun st hst => ?_
  have hzf : st.zf = !adj P.par v L := by
    rw [← hst]
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, hrbx, adj, TP.par_g,
      TP.par_m, bne, Bool.not_not]
    rfl
  clear hg eg
  sym => kstep 1; tactic =>
  simp only [hzf]
  cases hadj : adj P.par v L
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hOut.out hadj _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 2; tactic =>
    refine hIn.out hadj _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ rfl
    tsimp
    rw [hrsi]; exact ofNat64_add_one c1

set_option maxHeartbeats 1000000 in
/-- `.Lt_out`: `lab[c1] = lab[c2]; lab[c2] = labc1; --c2`. -/
theorem tp_swap (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (c1 c2 : Nat) (hc1 : c1 < P.n) (hc2 : c2 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d) (hl1 : I32 (s.lab c1)) (hl2 : I32 (s.lab c2))
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofInt 64 (s.lab c1))
    (hK : THide (∀ d' : MachineData,
      TvC t P v { s with lab := upd (upd s.lab c1 (s.lab c2)) c2 (s.lab c1) } fr
        cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx.toBitVec = BitVec.ofInt 64 ((c2 : Int) - 1) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 141⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 153⟩ := by
  have ea2 : P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 c2).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pl c2 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have ea1 : P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 c1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pl c1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  obtain ⟨Fl2, hm2⟩ := lab_load hc.b.at_.mem hc2
  obtain ⟨Fl1, hm1⟩ := lab_load hc.b.at_.mem hc1
  have hs1 := lab_store hc.b.at_.mem hc1 (s.lab c2)
  obtain ⟨Fl3, hm3⟩ := lab_load hs1 hc2
  have hs2 := lab_store hs1 hc2 (s.lab c1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm2 ?_
    tsimp
    rw [hc.b.mapT.r12, hrdx, ea2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm1 ?_
    tsimp
    rw [hc.b.mapT.r12, hrsi, ea1]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hc.b.mapT.r12, hrsi, ea1, tv_zx_val' hl2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm3 ?_
    tsimp
    rw [hc.b.mapT.r12, hrdx, ea2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hc.b.mapT.r12, hrdx, ea2, hrcx, tv_lo32_val' hl1]
  sym => kstep 2; tactic =>
  refine hK.out _ ⟨hc.b.mem hs2 hc.b.at_.fix
    ⟨hc.b.loc.lc, hc.b.loc.hint, hc.b.loc.maxpos⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hc.r8, hc.r9, hc.r10⟩ rfl ?_
  tsimp
  rw [hrdx]
  exact tv_ofNat_sub_one c2

/-- `lab` values in `[0, n)`. -/
def TvLabOk (P : TP) (lab : Nat → Int) : Prop := ∀ i < P.n, 0 ≤ lab i ∧ lab i < P.n

theorem TvLabOk.swap {P : TP} {lab : Nat → Int} (h : TvLabOk P lab) {a b : Nat} (ha : a < P.n)
    (hb : b < P.n) : TvLabOk P (upd (upd lab a (lab b)) b (lab a)) := by
  intro i hi
  simp only [upd]
  split
  · exact h a ha
  · split
    · exact h b hb
    · exact h i hi

/-- **`.Lt_part`** (head): the partition loop from `c1` (`rsi`), `c2` (`rdx`), fuel `k`, to
`.Lt_parted` with `split`'s result. -/
theorem t_part (t : MachineData) (P : TP) (v : Nat) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) {Q : MachineState → Prop} (hF : Fx P) (hv : v < P.n) (hcell : cell2 < P.n)
    (lab' : Nat → Int) (c1' c2' : Int) (s0 : St)
    (hK : THide (∀ d' : MachineData, TvC t P v { s0 with lab := lab' } fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofInt 64 c1' → d'.regs.rdx.toBitVec = BitVec.ofInt 64 c2' →
      c1' = c2' + 1 → (cell1 : Int) ≤ c1' → c2' ≤ cell2 → TvLabOk P lab' →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 159⟩)) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData),
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 c1 → d.regs.rdx.toBitVec = BitVec.ofInt 64 c2 →
      cell1 ≤ c1 → (c1 : Int) ≤ c2 + 1 → c2 ≤ cell2 → TvLabOk P lab →
      split P.par v k lab c1 c2 = some (lab', c1', c2') →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 141⟩ := by
  have hn := hF.nlt
  intro k
  induction k with
  | zero =>
    intro lab c1 c2 d hc hrsi hrdx h1 h2 h3 hl hs
    refine tp_load t P v _ fr cell1 cell2 next d hn c1 c2 (by omega) hc (by omega) (by omega) hl
      hrsi hrdx (THide.mk fun hlt d' hc' e1 e2 => ?_) (THide.mk fun hle _ _ _ _ _ _ _ => ?_)
    · simp only [split, show ¬ ((c1 : Int) ≤ c2) by omega, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      refine hK.out d' hc' ?_ ?_ (by omega) (by omega) (by omega) hl
      · rw [e1, hrsi, BitVec.ofInt_natCast]
      · rw [e2, hrdx]
    · simp only [split, show ((c1 : Int) ≤ c2) by omega, ↓reduceIte, reduceCtorEq] at hs
  | succ k ih =>
    intro lab c1 c2 d hc hrsi hrdx h1 h2 h3 hl hs
    refine tp_load t P v _ fr cell1 cell2 next d hn c1 c2 (by omega) hc (by omega) (by omega) hl
      hrsi hrdx (THide.mk fun hlt d' hc' e1 e2 => ?_)
      (THide.mk fun hle d' hc' e1 e2 hrcx hrax hrbx => ?_)
    · simp only [split, show ¬ ((c1 : Int) ≤ c2) by omega, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      refine hK.out d' hc' ?_ ?_ (by omega) (by omega) (by omega) hl
      · rw [e1, hrsi, BitVec.ofInt_natCast]
      · rw [e2, hrdx]
    · have hc1 : c1 < P.n := by omega
      have hL : (lab c1).toNat < P.n := by have := hl c1 hc1; omega
      simp only [split, show ((c1 : Int) ≤ c2) by omega, ↓reduceIte, Int.toNat_natCast] at hs
      refine tp_test t P v _ fr cell1 cell2 next d' hF hv c1 _ hL hc' (by rw [e1]; exact hrsi)
        hrax hrbx (THide.mk fun hadj d'' hc'' e3 e4 => ?_) (THide.mk fun hadj d'' hc'' e3 e4 e5 => ?_)
      · simp only [hadj, ↓reduceIte] at hs
        refine ih lab (c1 + 1) c2 d'' hc'' e3 (by rw [e4, e2, hrdx]) (by omega) (by omega) h3 hl ?_
        rw [show ((c1 + 1 : Nat) : Int) = (c1 : Int) + 1 by omega]; exact hs
      · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hs
        have hc2n : c2 = (c2.toNat : Int) := by omega
        have hc2l : c2.toNat < P.n := by omega
        have erdx : BitVec.ofInt 64 c2 = BitVec.ofNat 64 c2.toNat := by
          rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
        have hI : ∀ i < P.n, I32 (lab i) := fun i hi => by
          have := hl i hi; exact ⟨by omega, by omega⟩
        refine tp_swap t P v _ fr cell1 cell2 next d'' hn c1 c2.toNat hc1 hc2l hc''
          (hI c1 hc1) (hI _ hc2l) (by rw [e3, e1]; exact hrsi)
          (by rw [e4, e2, hrdx, erdx]) ?_ (THide.mk fun d3 hc3 e6 e7 => ?_)
        · rw [e5, hrcx, ← BitVec.ofInt_natCast]
          exact congrArg _ (Int.toNat_of_nonneg (hl c1 hc1).1)
        · refine ih _ c1 (c2 - 1) d3 hc3 (by rw [e6, e3, e1]; exact hrsi)
            (by rw [e7, ← hc2n]) h1 (by omega) (by omega) (hl.swap hc1 hc2l) ?_
          exact hs

end Track3.Refine
