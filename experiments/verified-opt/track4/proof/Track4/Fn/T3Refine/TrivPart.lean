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
/-- `.Lt_part` (143) to `.Lt_test` (145): `labc1 = lab[c1]` (`rcx`). -/
theorem tp_load (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (c1 : Nat) (hc1 : c1 < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hK : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      d'.regs.rcx.toBitVec = BitVec.ofNat 64 (s.lab c1).toNat →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 143⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 141⟩ := by
  have hL : (s.lab c1).toNat < P.n := by have := hlab c1 hc1; omega
  have hLe : s.lab c1 = ((s.lab c1).toNat : Int) := by have := hlab c1 hc1; omega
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
  refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl ?_
  tsimp; exact e5

set_option maxHeartbeats 1000000 in
/-- `.Lt_test` (149) to the row load (152): from `rcx = L`, its word (`rax`). -/
theorem tp_bits (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (L : Nat) (hL : L < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 L)
    (hK : THide (∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx → d'.regs.rcx = d.regs.rcx →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (L / 64) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 145⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 143⟩ := by
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := rfl
  clear_value cnt
  subst hcnt
  simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  have eax : BitVec.ofNat 64 L >>> 6 = BitVec.ofNat 64 (L / 64) :=
    tv_shr6 (Nat.lt_trans hL (Nat.lt_trans hn (by decide)))
  sym => kstep 0; tactic =>
  refine hK.out _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl ?_
  tsimp; rw [hrcx]; exact eax

/-- `shlq %cl` then the sign: bit `c` of `w` in nauty's MSB-first order (`ISELEMENT`). -/
theorem tv_shl_msb (w : BitVec 64) (c : Nat) :
    (w <<< (c % 64)).msb = (w &&& ((1#64 <<< 63) >>> (c % 64)) != 0#64) := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize c % 64 = k at hk ⊢
  have hm : (1#64 <<< 63) >>> k = BitVec.twoPow 64 (63 - k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_twoPow,
      BitVec.getLsbD_one]
    rw [Bool.eq_iff_iff]; simp; omega
  rw [hm, BitVec.and_twoPow, BitVec.msb_shiftLeft, BitVec.getMsbD_eq_getLsbD]
  have hne : BitVec.twoPow 64 (63 - k) ≠ 0#64 := by
    intro h; have := congrArg (fun x => x.getLsbD (63 - k)) h
    simp [BitVec.getLsbD_twoPow] at this; omega
  by_cases hb : w.getLsbD (63 - k)
  · simp only [hb, decide_eq_true hk, Bool.true_and, ↓reduceIte]
    exact (bne_iff_ne.mpr hne).symm
  · simp [hb]

set_option maxHeartbeats 1000000 in
/-- The sign test (154): `testq %rbx, %rbx; jns .Lt_out` (to 160), else `++c1` and on to the
in-path's compare (157). -/
theorem tp_sign (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (c1 : Nat) (L : Nat)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hsgn : d.regs.rbx.toBitVec.msb = adj P.par v L)
    (hIn : THide (adj P.par v L = true → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (c1 + 1) → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 150⟩))
    (hOut : THide (adj P.par v L = false → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx → d'.regs.rcx = d.regs.rcx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 153⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 147⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun st hst => ?_
  have hsf : st.sf = adj P.par v L := by
    rw [← hst]
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
      BitVec.and_self]
    exact hsgn
  sym => kstep 1; tactic =>
  simp only [hsf]
  cases hadj : adj P.par v L
  · simp only [Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hOut.out hadj _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hIn.out hadj _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_ rfl
    tsimp
    rw [hrsi]; exact ofNat64_add_one c1

set_option maxHeartbeats 1000000 in
/-- The in-path's bottom compare (153): `c1 ≤ c2` back to `.Lt_part` (143), otherwise
`jmp .Lt_parted` (164). -/
theorem tp_cmpA (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (a : Nat) (b : Int) (ha : a ≤ P.n) (hb1 : -1 ≤ b) (hb2 : b < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 a)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 b)
    (hX : THide (b < a → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 155⟩))
    (hK : THide ((a : Int) ≤ b → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 141⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 150⟩ := by
  have e1 : (BitVec.ofNat 64 a).toInt = a := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofInt 64 b).toInt = b := tv_toInt_ofInt64 (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i x st
  have hcnd : (st.sf != st.of || st.zf) = decide ((a : Int) ≤ b) := by
    simp only [st, x]
    rw [cond_le64]
    tsimp
    rw [hrsi, hrdx, e1, e2]
  clear_value x st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : (a : Int) ≤ b
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out hle _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    exact hX.out (by omega) _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

set_option maxHeartbeats 1000000 in
/-- The out-path's bottom compare (162): `c1 ≤ c2` back to `.Lt_test` (145, `rcx` kept),
otherwise on to `.Lt_parted` (164). -/
theorem tp_cmpB (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hn : P.n < 1073741824) (a : Nat) (b : Int) (ha : a ≤ P.n) (hb1 : -1 ≤ b) (hb2 : b < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 a)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 b)
    (hX : THide (b < a → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 155⟩))
    (hK : THide ((a : Int) ≤ b → ∀ d' : MachineData, TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx → d'.regs.rcx = d.regs.rcx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 143⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 160⟩ := by
  have e1 : (BitVec.ofNat 64 a).toInt = a := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofInt 64 b).toInt = b := tv_toInt_ofInt64 (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i x st
  have hcnd : (st.sf != st.of || st.zf) = decide ((a : Int) ≤ b) := by
    simp only [st, x]
    rw [cond_le64]
    tsimp
    rw [hrsi, hrdx, e1, e2]
  clear_value x st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hle : (a : Int) ≤ b
  · simp only [hle, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hK.out hle _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hX.out (by omega) _ (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl

set_option maxHeartbeats 1000000 in
/-- The row load and shift (152): `rbx = gptr[L / 64] << (L % 64)`, then `tp_sign`. -/
theorem tp_test (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hv : v < P.n) (c1 : Nat) (L : Nat) (hL : L < P.n)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (L / 64))
    (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 L)
    (hIn : THide (adj P.par v L = true → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (c1 + 1) → d'.regs.rdx = d.regs.rdx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 150⟩))
    (hOut : THide (adj P.par v L = false → ∀ d' : MachineData,
      TvC t P v s fr cell1 cell2 next d' →
      d'.regs.rsi = d.regs.rsi → d'.regs.rdx = d.regs.rdx → d'.regs.rcx = d.regs.rcx →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 153⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 145⟩ := by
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
  have hWa : ((BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd P.gw (P.M * v + L / 64))))) <<<
      (L % 64)).msb = adj P.par v L := by
    rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt, tv_shl_msb]
    simp only [adj, TP.par_g, TP.par_m, bit]
    rfl
  generalize BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd P.gw (P.M * v + L / 64)))) = W at hWa ⊢
  clear hg eg
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = L % 64 := by
    simp only [cnt]
    rw [tv_cnt_eq, hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hL (by omega))]
  clear_value cnt; subst hcnt
  by_cases h0 : L % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine tp_sign t P v s fr cell1 cell2 next _ c1 L
      (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrsi ?_ hIn hOut
    rw [h0, BitVec.shiftLeft_zero] at hWa
    tsimp; exact hWa
  · have hc0 : (L % 64 == 0) = false := by simpa using h0
    simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.mod_lt _ (show 64 > 0 by omega)]
    sym => kstep 0; tactic =>
    split <;> (sym => kstep 0; tactic =>
      refine tp_sign t P v s fr cell1 cell2 next _ c1 L
        (hc.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) hrsi ?_ hIn hOut
      tsimp; exact hWa)

set_option maxHeartbeats 1000000 in
/-- `.Lt_out` (156) to the out-path's compare (162): `lab[c1] = lab[c2]; lab[c2] = labc1; --c2`,
and the new `lab[c1]` (the old `lab[c2]`) kept in `rcx`. -/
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
      d'.regs.rcx.toBitVec = BitVec.ofInt 64 (s.lab c2) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 160⟩)) :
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
  rw [hc.b.mapT.r12, hrsi, ea1, tv_sx_int hl2.1 hl2.2, tv_lo32_val' hl2]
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
    hc.r8, hc.r9, hc.r10⟩ rfl ?_ ?_
  · tsimp
    rw [hrdx]
    exact tv_ofNat_sub_one c2
  · tsimp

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

/-- `split` with `c1 > c2` returns at once, at any fuel. -/
theorem split_gt (P : Par) (v k : Nat) (lab : Nat → Int) (c1 c2 : Int) (h : ¬ c1 ≤ c2) :
    split P v k lab c1 c2 = some (lab, c1, c2) := by
  cases k <;> simp only [split, h, ↓reduceIte]

/-- The partition loop at `.Lt_test` (145, `rcx = lab[c1]`, `c1 ≤ c2`), fuel `k`, to
`.Lt_parted` with `split`'s result. -/
theorem t_partT (t : MachineData) (P : TP) (v : Nat) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) {Q : MachineState → Prop} (hF : Fx P) (hv : v < P.n) (hcell : cell2 < P.n)
    (lab' : Nat → Int) (c1' c2' : Int) (s0 : St)
    (hK : THide (∀ d' : MachineData, TvC t P v { s0 with lab := lab' } fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofInt 64 c1' → d'.regs.rdx.toBitVec = BitVec.ofInt 64 c2' →
      c1' = c2' + 1 → (cell1 : Int) ≤ c1' → c2' ≤ cell2 → TvLabOk P lab' →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 155⟩)) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData),
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 c1 → d.regs.rdx.toBitVec = BitVec.ofInt 64 c2 →
      d.regs.rcx.toBitVec = BitVec.ofNat 64 (lab c1).toNat →
      cell1 ≤ c1 → (c1 : Int) ≤ c2 → c2 ≤ cell2 → TvLabOk P lab →
      split P.par v k lab c1 c2 = some (lab', c1', c2') →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 143⟩ := by
  have hn := hF.nlt
  intro k
  induction k with
  | zero =>
    intro lab c1 c2 d hc hrsi hrdx hrcx h1 h2 h3 hl hs
    simp only [split, show ((c1 : Int) ≤ c2) by omega, ↓reduceIte, reduceCtorEq] at hs
  | succ k ih =>
    intro lab c1 c2 d hc hrsi hrdx hrcx h1 h2 h3 hl hs
    have hc1 : c1 < P.n := by omega
    have hL : (lab c1).toNat < P.n := by have := hl c1 hc1; omega
    simp only [split, show ((c1 : Int) ≤ c2) by omega, ↓reduceIte, Int.toNat_natCast] at hs
    refine tp_bits t P v _ fr cell1 cell2 next d hn _ hL hc hrcx
      (THide.mk fun d' hc' e1 e2 e3 hrax => ?_)
    refine tp_test t P v _ fr cell1 cell2 next d' hF hv c1 _ hL hc' (by rw [e1]; exact hrsi)
      hrax (by rw [e3]; exact hrcx) (THide.mk fun hadj d'' hc'' e4 e5 => ?_)
      (THide.mk fun hadj d'' hc'' e4 e5 e6 => ?_)
    · simp only [hadj, ↓reduceIte] at hs
      refine tp_cmpA t P v _ fr cell1 cell2 next d'' hn (c1 + 1) c2 (by omega) (by omega)
        (by omega) hc'' e4 (by rw [e5, e2, hrdx]) (THide.mk fun hlt d3 hc3 f1 f2 => ?_)
        (THide.mk fun hle d3 hc3 f1 f2 => ?_)
      · have hs' : split P.par v k lab ((c1 : Int) + 1) c2 = some (lab', c1', c2') := hs
        have hnot : ¬ ((c1 : Int) + 1 ≤ c2) := by omega
        rw [split_gt _ _ _ _ _ _ hnot, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl, rfl⟩ := hs'
        refine hK.out d3 hc3 ?_ ?_ (by omega) (by omega) (by omega) hl
        · rw [f1, e4, show ((c1 : Int) + 1) = ((c1 + 1 : Nat) : Int) by omega,
            BitVec.ofInt_natCast]
        · rw [f2, e5, e2, hrdx]
      · refine tp_load t P v _ fr cell1 cell2 next d3 hn (c1 + 1) (by omega) hc3 hl
          (by rw [f1]; exact e4) (THide.mk fun d4 hc4 g1 g2 g3 => ?_)
        refine ih lab (c1 + 1) c2 d4 hc4 (by rw [g1, f1]; exact e4)
          (by rw [g2, f2, e5, e2, hrdx]) g3 (by omega) (by omega) h3 hl ?_
        rw [show ((c1 + 1 : Nat) : Int) = (c1 : Int) + 1 by omega]; exact hs
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hs
      have hc2n : c2 = (c2.toNat : Int) := by omega
      have hc2l : c2.toNat < P.n := by omega
      have erdx : BitVec.ofInt 64 c2 = BitVec.ofNat 64 c2.toNat := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg (by omega)]
      have hI : ∀ i < P.n, I32 (lab i) := fun i hi => by
        have := hl i hi; exact ⟨by omega, by omega⟩
      refine tp_swap t P v _ fr cell1 cell2 next d'' hn c1 c2.toNat hc1 hc2l hc''
        (hI c1 hc1) (hI _ hc2l) (by rw [e4, e1]; exact hrsi)
        (by rw [e5, e2, hrdx, erdx]) ?_ (THide.mk fun d3 hc3 e7 e8 e9 => ?_)
      · rw [e6, e3, hrcx, ← BitVec.ofInt_natCast]
        exact congrArg _ (Int.toNat_of_nonneg (hl c1 hc1).1)
      · refine tp_cmpB t P v _ fr cell1 cell2 next d3 hn c1 (c2 - 1) (by omega) (by omega)
          (by omega) hc3 (by rw [e7, e4, e1]; exact hrsi) (by rw [e8, ← hc2n])
          (THide.mk fun hlt d4 hc4 f1 f2 => ?_) (THide.mk fun hle d4 hc4 f1 f2 f3 => ?_)
        · have hs' := hs
          have hnot : ¬ ((c1 : Int) ≤ c2 - 1) := by omega
          rw [split_gt _ _ _ _ _ _ hnot, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hs'
          obtain ⟨rfl, rfl, rfl⟩ := hs'
          refine hK.out d4 hc4 ?_ ?_ (by omega) (by omega) (by omega) (hl.swap hc1 hc2l)
          · rw [f1, e7, e4, e1, hrsi, BitVec.ofInt_natCast]
          · rw [f2, e8, ← hc2n]
        · have hne : c1 ≠ c2.toNat := by omega
          have hlc : upd (upd lab c1 (lab c2.toNat)) c2.toNat (lab c1) c1 = lab c2.toNat := by
            simp [upd, hne]
          have hl2 := (hl c2.toNat hc2l).1
          refine ih _ c1 (c2 - 1) d4 hc4 (by rw [f1, e7, e4, e1]; exact hrsi)
            (by rw [f2, e8, ← hc2n]) ?_ h1 hle (by omega) (hl.swap hc1 hc2l) hs
          rw [f3, e9]
          show BitVec.ofInt 64 (lab c2.toNat) =
            BitVec.ofNat 64 ((upd (upd lab c1 (lab c2.toNat)) c2.toNat (lab c1)) c1).toNat
          rw [hlc, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hl2]

/-- **`.Lt_part`** (head, 143): the partition loop from `c1` (`rsi`), `c2` (`rdx`) with
`c1 ≤ c2` (it is bottom-tested), fuel `k`, to `.Lt_parted` with `split`'s result. -/
theorem t_part (t : MachineData) (P : TP) (v : Nat) (fr : SF → Int) (cell1 cell2 : Nat)
    (next : Int) {Q : MachineState → Prop} (hF : Fx P) (hv : v < P.n) (hcell : cell2 < P.n)
    (lab' : Nat → Int) (c1' c2' : Int) (s0 : St)
    (hK : THide (∀ d' : MachineData, TvC t P v { s0 with lab := lab' } fr cell1 cell2 next d' →
      d'.regs.rsi.toBitVec = BitVec.ofInt 64 c1' → d'.regs.rdx.toBitVec = BitVec.ofInt 64 c2' →
      c1' = c2' + 1 → (cell1 : Int) ≤ c1' → c2' ≤ cell2 → TvLabOk P lab' →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 155⟩)) :
    ∀ (k : Nat) (lab : Nat → Int) (c1 : Nat) (c2 : Int) (d : MachineData),
      TvC t P v { s0 with lab := lab } fr cell1 cell2 next d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 c1 → d.regs.rdx.toBitVec = BitVec.ofInt 64 c2 →
      cell1 ≤ c1 → (c1 : Int) ≤ c2 → c2 ≤ cell2 → TvLabOk P lab →
      split P.par v k lab c1 c2 = some (lab', c1', c2') →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 141⟩ := by
  have hn := hF.nlt
  intro k lab c1 c2 d hc hrsi hrdx h1 h2 h3 hl hs
  refine tp_load t P v _ fr cell1 cell2 next d hn c1 (by omega) hc hl hrsi
    (THide.mk fun d' hc' e1 e2 e3 => ?_)
  exact t_partT t P v fr cell1 cell2 next hF hv hcell lab' c1' c2' s0 hK k lab c1 c2 d' hc'
    (by rw [e1]; exact hrsi) (by rw [e2]; exact hrdx) e3 h1 h2 h3 hl hs

end Track3.Refine
