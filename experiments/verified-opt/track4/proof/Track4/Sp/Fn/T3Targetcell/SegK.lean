import Track4.Sp.Fn.T3Targetcell.SegST3Lib

/-!
# `SegK`: the stack loop `.Lsc_K` to `.Lsc_cmp` (agent ST3)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]

set_option maxHeartbeats 1000000 in
/-- `.Lsc_K` to `.Lsc_full`: `c = STACK[h]`, `cnt += HITS[c] < SIZE[c]`. -/
private theorem st3_kHead (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best h hc cnt : Nat)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapK P nnt i mx best h hc cnt d) (hnn : 2 * nnt ≤ P.n)
    (hsz : ∀ c < nnt, 0 ≤ s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n)
    (hK : KInv P nnt hc s.w3) (hh : h < hc) (hcnt : cnt ≤ h) (Q : MachineState → Prop)
    (hT : THide (∀ d' : MachineData, At t P s fr d' →
      MapK P nnt i mx best h hc (if s.w3 (s.w3 (P.n / 2 + h)).toNat < s.w1 (P.n / 2 + (s.w3 (P.n / 2 + h)).toNat) then cnt + 1 else cnt) d' →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (s.w3 (P.n / 2 + h)).toNat →
      Eventually (step1 t3sProg.toExecutable) Q ⟨d', tA kFull⟩)) :
    Eventually (step1 t3sProg.toExecutable) Q ⟨d, tA kK⟩ := by
  have hn := hP.nlt
  have hst := hK.stack h hh
  have hcl := hK.hcle
  have hlt31 : s.w3 (P.n / 2 + h) < 2 ^ 31 := by omega
  have i1 : P.n / 2 + h < P.c3 := by have := hP.c3; omega
  have i5 : h < 2 ^ 61 := by omega
  obtain ⟨c, hcv⟩ : ∃ c, (s.w3 (P.n / 2 + h)).toNat = c := ⟨_, rfl⟩
  have hcN : c < nnt := by omega
  have i2 : c < P.c3 := by have := hP.c3; omega
  have i3 : P.n / 2 + c < P.c1 := by have := hP.c1; omega
  have i4 : c < 2 ^ 61 := by omega
  have hh3 := hK.hits c hcN
  have hs3 := hsz c hcN
  have b1 : -2^31 ≤ s.w1 (P.n / 2 + c) := by omega
  have b2 : s.w1 (P.n / 2 + c) < 2^31 := by omega
  have b3 : -2^31 ≤ s.w3 c := by omega
  have b4 : s.w3 c < 2^31 := by omega
  rw [hcv] at hT
  obtain ⟨F, h1⟩ := w3_load hA.mem i1
  obtain ⟨F2, h2⟩ := w3_load hA.mem i2
  obtain ⟨F3, h3⟩ := w1_load hA.mem i3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rw [hM.c.r10, hM.rsi, st3_addr4 _ _ i5, cellAddr, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_sx_nat hst.1 hlt31, hcv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [hM.c.r9, st3_addr4 _ _ i4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp
    rw [hM.r11, st3_addr4 _ _ i4, cellAddr, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st2 hst2 => ?_
  have hcnd : (st2.sf == st2.of) = decide (s.w1 (P.n / 2 + c) ≤ s.w3 c) := by
    rw [← hst2]
    simp only
    have ea : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
        (Int.ofBytes (Int.toBytes 4 (s.w3 c))))).toNat).toNat = BitVec.ofInt 32 (s.w3 c) := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl]; bv_omega
    rw [ea, ofInt_ofBytes_toBytes 32 4 rfl, cond_ge32,
      Track3.Refine.toInt_ofInt32 b1 b2, Track3.Refine.toInt_ofInt32 b3 b4]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hg : s.w1 (P.n / 2 + c) ≤ s.w3 c
  · simp only [decide_eq_true hg, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hT.out _ (hA.st3 rfl rfl rfl rfl) ?_ rfl
    rw [if_neg (Int.not_lt.mpr hg)]
    exact hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rsi hM.rbp
  · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine hT.out _ (hA.st3 rfl rfl rfl rfl) ?_ rfl
    rw [if_pos (Int.not_le.mp hg)]
    refine hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rsi ?_
    tsimp
    rw [hM.rbp]; exact ofNat64_add_one cnt
set_option maxHeartbeats 1000000 in
/-- `.Lsc_full` on: `HITS[c] = 0`, `++h`, back to `.Lsc_K` or on to `.Lsc_cmp`. -/
private theorem st3_kTail (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best h hc cnt c : Nat)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapK P nnt i mx best h hc cnt d) (hnn : 2 * nnt ≤ P.n)
    (hh : h < hc) (hcl : hc ≤ nnt) (hcN : c < nnt)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => (h + 1 < hc ∧ st.pc = tA kK ∧ At t P { s with w3 := upd s.w3 c 0 } fr st.data ∧
          MapK P nnt i mx best (h + 1) hc cnt st.data) ∨
        (hc ≤ h + 1 ∧ st.pc = tA kCmp ∧ At t P { s with w3 := upd s.w3 c 0 } fr st.data ∧
          MapC P nnt i mx best st.data ∧ st.data.regs.rbp.toBitVec = BitVec.ofNat 64 cnt))
      ⟨d, tA kFull⟩ := by
  have hn := hP.nlt
  have i2 : c < P.c3 := by have := hP.c3; omega
  have i4 : c < 2 ^ 61 := by omega
  have e1 : (BitVec.ofNat 64 (h + 1)).toInt = ((h + 1 : Nat) : Int) := toInt_ofNat64 (by omega)
  have e2 : (BitVec.ofNat 64 hc).toInt = (hc : Int) := toInt_ofNat64 (by omega)
  have ea : cellAddr 4 P.w3 c = d.regs.r9.toBitVec + BitVec.ofInt 64 (d.regs.rax.toBitVec.toInt * ((4 : Nat) : Int)) := by
    rw [hM.c.r9, hax, st3_addr4 _ _ i4]
  obtain ⟨F, h2⟩ := w3_load hA.mem i2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp; exact ea
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [← ea]
  have hm1 := w3_store hA.mem i2 0
  sym => kstep 2; tactic =>
  rename_i vs _ vc st
  have hvs : vs = BitVec.ofNat 64 (h + 1) := by
    simp only [vs, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hM.rsi]; exact ofNat64_add_one h
  clear_value vs; subst hvs
  have hl : (st.sf != st.of) = decide (h + 1 < hc) := by
    have := cond_l64 (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 hc)
    rw [e1, e2] at this
    rw [show decide (h + 1 < hc) = decide (((h + 1 : Nat) : Int) < ((hc : Nat) : Int)) from
      decide_eq_decide.mpr Int.ofNat_lt.symm, ← this]
    simp (config := {zetaDelta := true}) only [st, vc, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hM.rbx, e1, e2]
  clear_value st vc
  sym => kstep 1; tactic =>
  by_cases hc1 : h + 1 < hc
  · simp only [hl, decide_eq_true hc1, ↓reduceIte]
    exact .done _ (Or.inl ⟨hc1, rfl, ⟨hA.rsp, hA.df, hA.rom, hm1, hA.fix⟩,
      hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hM.rbp⟩)
  · simp only [hl, decide_eq_false hc1, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨hA.rsp, hA.df, hA.rom, hm1, hA.fix⟩,
      hM.c.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, hM.rbp⟩)

/-- `kLoop`'s step. -/
private theorem st3_kLoop_succ (P : TP) (w1 : Nat → Int) (k h : Nat) (w3 : Nat → Int) (cnt : Nat) :
    kLoop P.par w1 (k + 1) h (w3, cnt) =
      kLoop P.par w1 k (h + 1) (upd w3 (w3 (P.n / 2 + h)).toNat 0,
        if w3 (w3 (P.n / 2 + h)).toNat < w1 (P.n / 2 + (w3 (P.n / 2 + h)).toNat) then cnt + 1
        else cnt) := rfl

/-- The stack loop, by induction on the trip count `hc - h`. -/
private theorem st3_kLoop (t : MachineData) (P : TP) (fr : Nat → Int) (nnt i : Nat) (mx : Int)
    (best hc : Nat) (hP : Fx P) (hnn : 2 * nnt ≤ P.n) :
    ∀ (k h cnt : Nat) (s : St) (d : MachineData), k = hc - h →
      At t P s fr d → MapK P nnt i mx best h hc cnt d →
      (∀ c < nnt, 0 ≤ s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n) →
      KInv P nnt hc s.w3 → h < hc → cnt ≤ h →
      Eventually (step1 t3sProg.toExecutable)
        (fun st => st.pc = tA kCmp ∧
          At t P { s with w3 := (kLoop P.par s.w1 k h (s.w3, cnt)).1 } fr st.data ∧
          MapC P nnt i mx best st.data ∧
          st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (kLoop P.par s.w1 k h (s.w3, cnt)).2)
        ⟨d, tA kK⟩ := by
  intro k
  induction k with
  | zero => intro h cnt s d hk _ _ _ _ hh _; omega
  | succ k ih =>
    intro h cnt s d hk hA hM hsz hK hh hcnt
    have hst := hK.stack h hh
    have hcl := hK.hcle
    obtain ⟨c, hcv⟩ : ∃ c, (s.w3 (P.n / 2 + h)).toNat = c := ⟨_, rfl⟩
    have hcN : c < nnt := by omega
    rw [st3_kLoop_succ, hcv]
    refine st3_kHead t P s fr d nnt i mx best h hc cnt hP hA hM hnn hsz hK hh hcnt _
      (Track3.Refine.THide.mk fun d1 hA1 hM1 hax1 => ?_)
    rw [hcv] at hM1 hax1
    refine eventually_trans _ _ _ _
      (st3_kTail t P s fr d1 nnt i mx best h hc _ c hP hA1 hM1 hnn hh hcl hcN hax1) ?_
    -- the new state's facts
    have hK' : KInv P nnt hc (upd s.w3 c 0) := by
      refine ⟨hcl, fun x hx => ?_, fun y hy => ?_⟩
      · have := hK.stack x hx
        simp only [upd]
        rw [if_neg (by omega)]; exact this
      · have := hK.hits y hy
        simp only [upd]
        split
        · decide
        · exact this
    rintro st' (⟨hc1, hpc, hA', hM'⟩ | ⟨hc1, hpc, hA', hM', hbp⟩)
    · have := ih (h + 1) _ { s with w3 := upd s.w3 c 0 } st'.data (by omega) hA' hM' hsz hK' hc1
        (by split <;> omega)
      rw [← hpc] at this
      exact this
    · have hk0 : k = 0 := by omega
      subst hk0
      exact .done _ ⟨hpc, hA', hM', hbp⟩

/-- **K**: `SegK`. -/
theorem segK_ok : SegK := by
  intro t P s fr d nnt i mx best h hc cnt hP hA hM hnn hsz hK hh hcnt
  exact st3_kLoop t P fr nnt i mx best hc hP hnn (hc - h) h cnt s d rfl hA hM hsz hK hh hcnt

end

end Track3.SpTargetcell
