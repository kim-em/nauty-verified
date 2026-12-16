import Track4.Fn.T3Refine.B4Base

/-!
# DQ-B4 (`t3_rb4`): the dispatch, the tally and the bucket stores

`b4_disp` (0 .. 5): `bmax - bmin > 3` or `S_N > 65535` goes to `.Lb4_old` (119: `rax = bmin`,
`jmp .Ln_zero`, exactly t3_rb2's old fallback); else on to 6. `b4_tally_loop` (8 .. 17):
`rsi = lanes` of the histogram. `b4_bk_loop` (19 .. 26): `bucket[bmin + k] = lane k`.
`b4_pack` (27 .. 29): `r11 = bmax + 2^32 bmin`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- **`.Lb4_old`** (119): `rax = bmin` and `jmp .Ln_zero`, as t3_rb2's old fallback. -/
theorem b4_old (d : MachineData) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 122 + -7289 ∧
      st.data.regs.rax = d.regs.r10 ∧ NcKeepB d st.data ∧ st.data.regs.r8 = d.regs.r8 ∧
      st.data.dmem = d.dmem)
      ⟨d, b4A 119⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
  done

set_option maxHeartbeats 4000000 in
/-- **The entry** (0 .. 5). -/
theorem b4_disp (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (bmin bmax : Nat)
    (hm : d.dmem =⋆ Body P s fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hfn : fr .n = (P.n : Int)) (hnlt : P.n < 1073741824)
    (hbb : bmin ≤ bmax) (hb2 : bmax < 2 ^ 62)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st =>
      ((3 < bmax - bmin ∨ 65535 < P.n) ∧ st.pc = b4A 122 + -7289 ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 bmin ∧
        NcKeepB d st.data ∧ st.data.regs.r8 = d.regs.r8 ∧ st.data.dmem = d.dmem) ∨
      (bmax - bmin ≤ 3 ∧ P.n ≤ 65535 ∧ st.pc = b4A 6 ∧ RegK [.rax] d st.data ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, b4A 0⟩ := by
  sym =>
  kstep 3
  tactic =>
  refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
  have hg : (!st.zf && (st.sf == st.of)) = decide (3 < bmax - bmin) := by
    rw [← hst]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h10, h11, Track4.Fn.ofNat_toNat_bv]
    rw [t7_sub _ _ hbb (by omega)]
    have e := cond_g64 (BitVec.ofNat 64 (bmax - bmin)) 3#64
    rw [show (3#64).toInt = 3 by decide] at e
    rw [e, toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; constructor <;> intro h <;> omega
  clear hst
  sym =>
  kstep 1
  tactic =>
  simp only [hg]
  by_cases h3 : 3 < bmax - bmin
  · simp only [decide_eq_true h3, ↓reduceIte, Kraken.Effects.All]
    refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2, h3', h4, h5⟩ => Or.inl ⟨Or.inl h3, h1, ?_, ?_, h4, h5⟩)
      (b4_old _)
    · rw [h2]; exact h10
    · exact NcKeepB.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h3'
  · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .n) ?_
      tsimp; exact slot_eq hrsp .n rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 64 8 rfl, hfn]
    refine gen_status (q := t3rb4Prog) _ _ fun st hst => ?_
    have hn : (!st.zf && (st.sf == st.of)) = decide (65535 < P.n) := by
      rw [← hst]
      simp (config := { zetaDelta := true }) only [BitVec.ofInt_natCast]
      have e := cond_g64 (BitVec.ofNat 64 P.n) 65535#64
      rw [show (65535#64).toInt = 65535 by decide] at e
      rw [e, toInt_ofNat64 (by omega)]
      simp only [decide_eq_decide]; constructor <;> intro h <;> omega
    clear hst
    sym =>
    kstep 1
    tactic =>
    simp only [hn]
    by_cases hN : 65535 < P.n
    · simp only [decide_eq_true hN, ↓reduceIte, Kraken.Effects.All]
      refine eventually_weaken _ _ _ _ (fun st ⟨h1, h2, h3', h4, h5⟩ => Or.inl ⟨Or.inr hN, h1, ?_, ?_, h4, h5⟩)
        (b4_old _)
      · rw [h2]; exact h10
      · exact NcKeepB.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h3'
    · simp only [decide_eq_false hN, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
      exact .done _ (Or.inr ⟨by omega, by omega, rfl, by regk, rfl, rfl, rfl⟩)

theorem b4_ushr (x n : Nat) (h : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).ushiftRight n = BitVec.ofNat 64 (x / 2 ^ n) := by
  show (BitVec.ofNat 64 x) >>> n = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

theorem b4_shl (x n : Nat) (h : x * 2 ^ n < 2 ^ 64) :
    BitVec.ofNat 64 x <<< n = BitVec.ofNat 64 (2 ^ n * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ this) h)]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact h), Nat.mul_comm]

/-- The tally's lanes after the members `[cell1, cell1 + len)`. -/
abbrev tl (cnt B0 : Nat → Int) (cell1 bmin bmax len : Nat) : Nat :=
  lanes (ncTB cnt B0 cell1 bmin bmax len) bmin (bmax + 1 - bmin)

set_option maxHeartbeats 4000000 in
/-- **The tally loop** `.Lb4_tally` (8) from `rdx = j` to 18: `rsi = tl` of all members. -/
theorem b4_tally_loop (P : TP) (s : St) (fr : SF → Int) (B0 : Nat → Int) (cell1 cell2 bmin bmax : Nat)
    (hN : P.n ≤ 65535) (hc2 : cell2 < P.n) (hbb : bmin ≤ bmax) (hb3 : bmax ≤ bmin + 3)
    (hbn : bmax ≤ P.n + 1) (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → (bmin : Int) ≤ s.count j ∧ s.count j ≤ bmax) :
    ∀ (m j : Nat) (d : MachineData), cell2 + 1 - j = m → cell1 ≤ j → j ≤ cell2 →
      (d.dmem =⋆ Body P s fr) →
      d.regs.rdx.toBitVec = BitVec.ofNat 64 j →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (j - cell1)) →
      d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 → d.regs.r10.toBitVec = BitVec.ofNat 64 bmin →
      d.regs.r14.toBitVec = P.pcnt →
      Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 18 ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
        RegK [.rax, .rcx, .rdx, .rsi] d st.data ∧
        st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (cell2 + 1 - cell1)))
      ⟨d, b4A 8⟩ := by
  intro m
  induction m with
  | zero => intro j d hm hj1 hj2; omega
  | succ m ih =>
    intro j d hmj hj1 hj2 hm hdx hsi h9 h10 h14
    have hjn : j < P.n := by omega
    obtain ⟨hk0, hk1⟩ := hcnt j hj1 hj2
    have hk : s.count j = (((s.count j).toNat : Nat) : Int) := by omega
    have hkI : I32 (s.count j) := ⟨by omega, by omega⟩
    have hT := lanes_tally s.count B0 cell1 bmin bmax (j - cell1)
      (by rw [show cell1 + (j - cell1) = j by omega]; exact hk0)
      (by rw [show cell1 + (j - cell1) = j by omega]; exact hk1)
    rw [show cell1 + (j - cell1) = j by omega] at hT
    generalize hkd : (s.count j).toNat = k at hk hT
    have hkl : bmin ≤ k ∧ k ≤ bmax := by omega
    have hOK := laneOK_tally s.count B0 cell1 bmin bmax (j - cell1) (by omega)
    have hOK' := laneOK_tally s.count B0 cell1 bmin bmax (j + 1 - cell1) (by omega)
    have hL := lanes_lt64 hOK' (by omega)
    have hT' : tl s.count B0 cell1 bmin bmax (j + 1 - cell1) =
        tl s.count B0 cell1 bmin bmax (j - cell1) + 2 ^ (16 * (k - bmin)) := by
      rw [show j + 1 - cell1 = j - cell1 + 1 by omega]; exact hT
    have cont : ∀ d2 : MachineData, d2.dmem = d.dmem → d2.rom = d.rom → d2.df = d.df →
        RegK [.rax, .rcx, .rdx, .rsi] d d2 → d2.regs.rsi = d.regs.rsi → d2.regs.rdx = d.regs.rdx →
        d2.regs.rax.toBitVec = BitVec.ofNat 64 (2 ^ (16 * (k - bmin))) →
        Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 18 ∧
          st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
          RegK [.rax, .rcx, .rdx, .rsi] d st.data ∧
          st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (cell2 + 1 - cell1)))
          ⟨d2, b4A 14⟩ := by
      intro d2 hm2 hro2 hdf2 hk2 hsi2 hdx2 hax2
      have hsi2' : d2.regs.rsi.toBitVec = BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (j - cell1)) := by
        rw [hsi2]; exact hsi
      have hdx2' : d2.regs.rdx.toBitVec = BitVec.ofNat 64 j := by rw [hdx2]; exact hdx
      have h92 : d2.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
        have := hk2 .r9 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact h9
      have h102 : d2.regs.r10.toBitVec = BitVec.ofNat 64 bmin := by
        have := hk2 .r10 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact h10
      have h142 : d2.regs.r14.toBitVec = P.pcnt := by
        have := hk2 .r14 (by simp); simp only [Reg64s.get64] at this; rw [this]; exact h14
      sym =>
      kstep 2
      tactic =>
      rename_i w1 f1 w2 f2
      have hw1 : w1 = BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (j + 1 - cell1)) := by
        simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
          BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hsi2', hax2]
        rw [nc_add]; congr 1; simp only [tl] at hT' ⊢; omega
      have hw2 : w2 = BitVec.ofNat 64 (j + 1) := by
        simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hdx2']
        exact nc_succ j
      clear_value w1 f1 w2 f2
      subst hw1 hw2
      have hi1 : j + 1 < 2 ^ 63 := by omega
      have hcx2 : cell2 < 2 ^ 63 := by omega
      sym =>
      kstep 1
      kstep 0
      tactic =>
      rename_i w st
      have hle : ((st.sf != st.of) || st.zf) = decide (((j + 1 : Nat) : Int) ≤ cell2) := by
        have := cond_le64 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 cell2)
        rw [toInt_ofNat64 hi1, toInt_ofNat64 hcx2] at this
        rw [← this]
        simp (config := {zetaDelta := true}) only [st, w, h92, Nat.shiftRight_zero,
          Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hcx2]
      clear_value st w
      sym =>
      kstep 1
      tactic =>
      by_cases hic : ((j + 1 : Nat) : Int) ≤ cell2
      · simp only [hle, decide_eq_true hic, ↓reduceIte]
        refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) _ (by omega) (by omega) (by omega)
          (by rw [hm2] at *; exact hm) rfl rfl h92 h102 h142)
        rintro st ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2.trans hm2, h3.trans hro2, h4.trans hdf2,
          hk2.trans ((show RegK [.rax, .rcx, .rdx, .rsi] d2 _ by regk).trans h5), h6⟩
      · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
        have hje : j + 1 = cell2 + 1 := by omega
        refine .done _ ⟨rfl, hm2, hro2, hdf2, hk2.trans (by regk), ?_⟩
        show BitVec.ofNat 64 (tl s.count B0 cell1 bmin bmax (j + 1 - cell1)) = _
        rw [hje]
    have cont' := Wrap.mk cont
    clear cont
    obtain ⟨Fc, hFc⟩ := count_load hm hjn
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFc ?_
      tsimp
      rw [h14, hdx, idx_addrK 4 j (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.count j) hkI]
    simp only [hk, BitVec.ofInt_natCast]
    sym =>
    kstep 1
    tactic =>
    rename_i w1 f1
    have hw1 : w1 = BitVec.ofNat 64 (k - bmin) := by
      simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h10]
      exact t7_sub _ _ hkl.1 (by omega)
    clear_value w1 f1
    subst hw1
    sym =>
    kstep 1
    tactic =>
    try (rename_i cnt; have hcnt : cnt = 4 := rfl; clear_value cnt; subst hcnt)
    try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af ofl
    have hsh : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 (k - bmin)).toNat).toNat <<< 4 =
        BitVec.ofNat 64 (16 * (k - bmin)) := by
      simp only [Track4.Fn.ofNat_toNat_bv]; exact b4_shl _ _ (by omega)
    simp only [hsh]
    sym =>
    kstep 2
    tactic =>
    rename_i cnt
    have hc : cnt = 16 * (k - bmin) := by
      simp (config := { zetaDelta := true }) only [cnt]
      simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, Track4.Fn.ofNat_toNat_bv]
      rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value cnt; subst hc
    by_cases hc0 : 16 * (k - bmin) = 0
    · simp only [hc0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
      exact cont'.out _ rfl rfl rfl (by regk) rfl rfl (by rw [hc0])
    · simp only [show (16 * (k - bmin) == 0) = false from by simp [hc0], Bool.false_eq_true, ↓reduceIte,
        Kraken.Effects.All]
      intro af2
      simp only [show 16 * (k - bmin) < 64 from by omega, ↓reduceIte,
        show (16 * (k - bmin) == 1) = false from by simp; omega, Bool.false_eq_true]
      simp only [Kraken.Effects.All]
      intro ofl2
      refine cont'.out _ rfl rfl rfl (by regk) rfl rfl ?_
      show (BitVec.ofNat 64 1) <<< (16 * (k - bmin)) = _
      rw [b4_shl 1 _ (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), Nat.mul_one]

/-- `bucket[lo .. hi)` from `T`, the rest from `B0`. -/
def bk (T B0 : Nat → Int) (lo hi : Nat) : Nat → Int := fun v => if lo ≤ v ∧ v < hi then T v else B0 v

theorem bk_nil (T B0 : Nat → Int) (lo : Nat) : bk T B0 lo lo = B0 := by
  funext v; simp only [bk]; split
  · rename_i h; omega
  · rfl

theorem bk_succ (T B0 : Nat → Int) (lo hi : Nat) (h : lo ≤ hi) :
    upd (bk T B0 lo hi) hi (T hi) = bk T B0 lo (hi + 1) := by
  funext v; simp only [bk, upd]
  by_cases e : v = hi
  · subst e; rw [if_pos rfl, if_pos (And.intro h (Nat.lt_succ_self _))]
  · rw [if_neg e]; by_cases h2 : lo ≤ v ∧ v < hi
    · rw [if_pos h2, if_pos (And.intro h2.1 (by omega))]
    · rw [if_neg h2, if_neg (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The bucket loop** `.Lb4_bk` (19) at `rax = bmin + k` to 27: `bucket[bmin + k] = lane k`. -/
theorem b4_bk_loop (P : TP) (s : St) (fr : SF → Int) (T : Nat → Int) (bmin bmax : Nat)
    (hN : P.n ≤ 65535) (hbb : bmin ≤ bmax) (hb3 : bmax ≤ bmin + 3) (hbn : bmax ≤ P.n + 1)
    (hT : LaneOK T bmin (bmax + 1 - bmin)) :
    ∀ (m k : Nat) (d : MachineData), bmax + 1 - (bmin + k) = m → k ≤ bmax - bmin →
      (d.dmem =⋆ Body P { s with bucket := bk T s.bucket bmin (bmin + k) } fr) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (bmin + k) →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes T (bmin + k) (bmax + 1 - (bmin + k))) →
      d.regs.r11.toBitVec = BitVec.ofNat 64 bmax → d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 27 ∧
        (st.data.dmem =⋆ Body P { s with bucket := bk T s.bucket bmin (bmax + 1) } fr) ∧
        st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax, .rcx, .rsi] d st.data)
      ⟨d, b4A 19⟩ := by
  intro m
  induction m with
  | zero => intro k d hm hk; omega
  | succ m ih =>
    intro k d hmk hk hm hax hsi h11 hdi
    have hOK : LaneOK T (bmin + k) (m + 1) := fun j hj => by
      have := hT (k + j) (by omega); rwa [show bmin + (k + j) = bmin + k + j by omega] at this
    rw [show bmax + 1 - (bmin + k) = m + 1 by omega] at hsi
    have hmod := lanes_mod hOK
    have hlt := lanes_lt64 hOK (by omega)
    have hv0 := hOK.head
    sym =>
    kstep 2
    tactic =>
    rename_i v af
    have hv : v = BitVec.ofNat 32 (T (bmin + k)).toNat := by
      have hsn : d.regs.rsi.toNat = lanes T (bmin + k) (m + 1) := by
        rw [show d.regs.rsi.toNat = d.regs.rsi.toBitVec.toNat from rfl, hsi, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt]
      simp (config := { zetaDelta := true }) only [v]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsn, Nat.shiftRight_zero]
      rw [show 65535 % 2 ^ 32 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value v
    subst hv
    have hbi : bmin + k < P.n + 2 := by omega
    obtain ⟨Fb, hFb⟩ := bucket_load hm hbi
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFb ?_
      tsimp
      rw [hdi, hax, idx_addrK 4 (bmin + k) (by omega)]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hdm : Mem.storeInt _ _ _ _ = dm1
    have hm1 : dm1 =⋆ Body P { s with bucket := bk T s.bucket bmin (bmin + k + 1) } fr := by
      rw [← hdm]
      tsimp
      rw [hdi, hax, idx_addrK 4 (bmin + k) (by omega)]
      have e1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (T (bmin + k)).toNat)) =
          BitVec.ofNat 32 (T (bmin + k)).toNat := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      rw [e1, toInt_ofNat32 (by omega)]
      have hb := bucket_store hm hbi (((T (bmin + k)).toNat : Nat) : Int)
      rw [show (((T (bmin + k)).toNat : Nat) : Int) = T (bmin + k) by omega] at hb
      rw [show (((T (bmin + k)).toNat : Nat) : Int) = T (bmin + k) by omega]
      have e2 := bk_succ T s.bucket bmin (bmin + k) (by omega)
      rw [e2] at hb
      exact hb
    clear hdm
    sym =>
    kstep 1
    tactic =>
    try (rename_i cnt; have hcnt : cnt = 16 := rfl; clear_value cnt; subst hcnt)
    try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
    intro af2 of2
    have hsh : d.regs.rsi.toBitVec.ushiftRight 16 = BitVec.ofNat 64 (lanes T (bmin + k + 1) m) := by
      rw [hsi, b4_ushr _ _ hlt, ← hmod.2]
    simp only [hsh]
    sym =>
    kstep 1
    tactic =>
    rename_i w2 f2
    have hw2 : w2 = BitVec.ofNat 64 (bmin + k + 1) := by
      simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hax]
      exact nc_succ _
    clear_value w2 f2
    subst hw2
    have hi1 : bmin + k + 1 < 2 ^ 63 := by omega
    have hb63 : bmax < 2 ^ 63 := by omega
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rename_i w st
    have hle : ((st.sf != st.of) || st.zf) = decide (((bmin + k + 1 : Nat) : Int) ≤ bmax) := by
      have := cond_le64 (BitVec.ofNat 64 (bmin + k + 1)) (BitVec.ofNat 64 bmax)
      rw [toInt_ofNat64 hi1, toInt_ofNat64 hb63] at this
      rw [← this]
      simp (config := {zetaDelta := true}) only [st, w, h11, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hb63]
    clear_value st w
    sym =>
    kstep 1
    tactic =>
    by_cases hic : ((bmin + k + 1 : Nat) : Int) ≤ bmax
    · simp only [hle, decide_eq_true hic, ↓reduceIte]
      refine eventually_weaken _ _ _ _ ?_ (ih (k + 1) _ (by omega) (by omega) hm1 rfl
        (by rw [show bmin + (k + 1) = bmin + k + 1 by omega, show bmax + 1 - (bmin + k + 1) = m by omega]) h11 hdi)
      rintro st ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, (show RegK [.rax, .rcx, .rsi] d _ by regk).trans h5⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      have hje : bmin + k + 1 = bmax + 1 := by omega
      rw [hje] at hm1
      exact .done _ ⟨rfl, hm1, rfl, rfl, by regk⟩

/-- `r11` in the group loop: `bmax` in the low half, `bmin` in the high half. -/
abbrev rR (bmin bmax : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 * bmin + bmax)

theorem rR_lo (bmin bmax : Nat) (h1 : bmin < 2 ^ 31) (h2 : bmax < 2 ^ 31) :
    (rR bmin bmax).setWidth 32 = BitVec.ofNat 32 bmax := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 32 * bmin + bmax < 2 ^ 64 by omega)]
  omega

set_option maxHeartbeats 4000000 in
/-- 27 .. 29: `r11 = bmax | bmin << 32`. -/
theorem b4_pack (d : MachineData) (bmin bmax : Nat) (h1 : bmin < 2 ^ 31) (h2 : bmax < 2 ^ 31)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) :
    Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 30 ∧
      st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax, .r11] d st.data ∧
      st.data.regs.r11.toBitVec = rR bmin bmax)
      ⟨d, b4A 27⟩ := by
  have hsh : BitVec.ofNat 64 bmin <<< 32 = BitVec.ofNat 64 (2 ^ 32 * bmin) :=
    b4_shl bmin 32 (by omega)
  have hor : BitVec.ofNat 64 bmax ||| BitVec.ofNat 64 (2 ^ 32 * bmin) = rR bmin bmax := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show bmax < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ 32 * bmin < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ 32 * bmin + bmax < 2 ^ 64 by omega), Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt (show bmax < 2 ^ 32 by omega)]
  generalize rR bmin bmax = R at hor ⊢
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 32 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af of
  simp only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, h10, hsh]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl,
    (by intro r hr; cases r <;> (try simp at hr) <;> rfl), ?_⟩
  rename_i v _
  simp (config := { zetaDelta := true }) only [v, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    Track4.Fn.ofNat_toNat_bv, h11]
  exact hor

end Track3.Refine.Nc
