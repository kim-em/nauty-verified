import Track4.Fn.T3Refine.B4Tally

/-!
# DQ-B4 (`t3_rb4`): the placement with the bucket in lanes

`b4_unpack` (77 .. 82), `b4_pk_loop` (83 .. 89: `rsi = lanes` of `bucket[bmin .. bmax]`),
`b4_place_loop` (92 .. 106: `workperm[lane c] = lab[i]`, lane `c` += 1, `c = count[i] - bmin`;
the model's `place`, whose bucket stays in `rsi`), `b4_wb_loop` (109 .. 116: the lanes back to
`bucket[bmin .. bmax]`), `b4_end` (117, 118: `rsi = workperm`, `jmp .Ln_placed`).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- `place` leaves the bucket entries no member's count names. -/
theorem place_out (count lab : Nat → Int) : ∀ k i (B W : Nat → Int) (v : Nat),
    (∀ j, i ≤ j → j < i + k → (count j).toNat ≠ v) → (place count lab k i B W).1 v = B v
  | 0, _, _, _, _, _ => rfl
  | k + 1, i, B, W, v, h => by
    rw [place]
    rw [place_out count lab k (i + 1) _ _ v (fun j h1 h2 => h j (by omega) (by omega))]
    simp only [upd]; rw [if_neg (Ne.symm (h i (Nat.le_refl _) (by omega)))]

/-- The written-back bucket is `place`'s. -/
theorem place_bk (count lab : Nat → Int) (k i bmin bmax : Nat) (B W : Nat → Int)
    (h : ∀ j, i ≤ j → j < i + k → bmin ≤ (count j).toNat ∧ (count j).toNat ≤ bmax) :
    bk (place count lab k i B W).1 B bmin (bmax + 1) = (place count lab k i B W).1 := by
  funext v; simp only [bk]
  split
  · rfl
  · rename_i hv
    exact (place_out count lab k i B W v (fun j h1 h2 e => hv (by have := h j h1 h2; omega))).symm

variable [WellFormedLayout t3rb4Prog]

set_option maxHeartbeats 4000000 in
/-- **The write-back loop** `.Lb4_wb` (109) at `rax = bmin + k` to 117 (`.Lb4_bk`'s copy). -/
theorem b4_wb_loop (P : TP) (s : St) (fr : SF → Int) (T : Nat → Int) (bmin bmax : Nat)
    (hN : P.n ≤ 65535) (hbb : bmin ≤ bmax) (hb3 : bmax ≤ bmin + 3) (hbn : bmax ≤ P.n + 1)
    (hT : LaneOK T bmin (bmax + 1 - bmin)) :
    ∀ (m k : Nat) (d : MachineData), bmax + 1 - (bmin + k) = m → k ≤ bmax - bmin →
      (d.dmem =⋆ Body P { s with bucket := bk T s.bucket bmin (bmin + k) } fr) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (bmin + k) →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 (lanes T (bmin + k) (bmax + 1 - (bmin + k))) →
      d.regs.r11.toBitVec = BitVec.ofNat 64 bmax → d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3rb4Prog.toExecutable) (fun st => st.pc = b4A 117 ∧
        (st.data.dmem =⋆ Body P { s with bucket := bk T s.bucket bmin (bmax + 1) } fr) ∧
        st.data.rom = d.rom ∧ st.data.df = d.df ∧ RegK [.rax, .rcx, .rsi] d st.data)
      ⟨d, b4A 109⟩ := by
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


/-- The state after one placement store. -/
def pl4S (s : St) (i p : Nat) : St := { s with workperm := upd s.workperm p (s.lab i) }

theorem b4_lo16 (x p : Nat) (h : x % 65536 = p) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x) &&& 65535#32)) = BitVec.ofNat 64 p := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 65535 % 2 ^ 32 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

set_option maxHeartbeats 4000000 in
/-- 101 .. 106: `rsi += rdi`, `workperm[rax] = lab[i]`, `i += 1`, the loop test. -/
theorem b4_place_tail (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 c p L : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hN : P.n ≤ 65535) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (hp : p < P.n) (hL2 : L + 2 ^ (16 * c) < 2 ^ 64) (hl : I32 (s.lab i))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 p) (hrdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 (2 ^ (16 * c)))
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 L) (hr8 : d.regs.r8.toBitVec = P.pW)
    (hr12 : d.regs.r12.toBitVec = P.pl)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rdi, .rsi] d d' →
      (d'.dmem =⋆ Body P (pl4S s i p) fr) →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1) →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (L + 2 ^ (16 * c)) →
      (i + 1 ≤ cell2 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 92⟩) ∧
      (cell2 < i + 1 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 107⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 101⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hin : i < P.n := by omega
  sym =>
  kstep 1
  tactic =>
  rename_i w1 f1
  have hw1 : w1 = BitVec.ofNat 64 (L + 2 ^ (16 * c)) := by
    simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hrsi, hrdi]
    rw [nc_add, Nat.add_comm]
  clear_value w1 f1
  subst hw1
  obtain ⟨Fl, hFl⟩ := lab_load hm hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    tsimp
    rw [hr12, hrdx, idx_addrK 4 i (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 32 4 rfl]
  obtain ⟨Fw, hFw⟩ := wp_load hm hp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    tsimp
    rw [hr8, hrax, idx_addrK 4 p (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P (pl4S s i p) fr := by
    rw [← hdm, v32_rt hl]
    tsimp
    rw [hr8, hrax, idx_addrK 4 p (by omega)]
    exact wp_store hm hp _
  clear hdm
  sym =>
  kstep 1
  tactic =>
  rename_i w2 f2
  have hw2 : w2 = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [w2, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hrdx]
    exact nc_succ i
  clear_value w2 f2
  subst hw2
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hcx : cell2 < 2 ^ 63 := by omega
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
    have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
    rw [toInt_ofNat64 hi1, toInt_ofNat64 hcx] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, hr9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hcx]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ hm2 ?_ ?_).1 (by omega)
    · rfl
    · rfl
    · regk
    · rfl
    · rfl
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    refine (hk'.out _ ?_ ?_ ?_ hm2 ?_ ?_).2 (by omega)
    · rfl
    · rfl
    · regk
    · rfl
    · rfl

set_option maxHeartbeats 4000000 in
/-- 98 .. 100: `eax = lane c`, `rdi = 2^(16 c)`. -/
theorem b4_place_mid (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 c p L X : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hN : P.n ≤ 65535) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (hc3 : c ≤ 3) (hX : X < 2 ^ 64) (hXp : X % 65536 = p)
    (hp : p < P.n) (hL2 : L + 2 ^ (16 * c) < 2 ^ 64) (hl : I32 (s.lab i))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 X) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * c))
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 L) (hr8 : d.regs.r8.toBitVec = P.pW)
    (hr12 : d.regs.r12.toBitVec = P.pl)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rdi, .rsi] d d' →
      (d'.dmem =⋆ Body P (pl4S s i p) fr) →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1) →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (L + 2 ^ (16 * c)) →
      (i + 1 ≤ cell2 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 92⟩) ∧
      (cell2 < i + 1 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 107⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 98⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 2
  tactic =>
  rename_i v af
  have hv : BitVec.setWidth 64 v = BitVec.ofNat 64 p := by
    have hxn : d.regs.rax.toNat = X := by
      rw [show d.regs.rax.toNat = d.regs.rax.toBitVec.toNat from rfl, hrax, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hX]
    have hxn' : d.regs.rax.toBitVec.toNat = X := hxn
    simp (config := { zetaDelta := true }) only [v]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hxn, hxn', Nat.shiftRight_zero]
    rw [show 65535 % 2 ^ 32 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value v
  simp only [hv]
  have hcn : d.regs.rcx.toNat = 16 * c := by
    rw [show d.regs.rcx.toNat = d.regs.rcx.toBitVec.toNat from rfl, hrcx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hcn' : d.regs.rcx.toBitVec.toNat = 16 * c := hcn
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hc : cnt = 16 * c := by
    simp (config := { zetaDelta := true }) only [cnt]
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, Track4.Fn.ofNat_toNat_bv, hcn, hcn']
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hc
  by_cases hc0 : 16 * c = 0
  · simp only [hc0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine b4_place_tail P s fr _ i cell2 c p L Q hm hN hi hc2 hp hL2 hl rfl (by rw [hc0]) hrdx hr9 hrsi hr8 hr12 ?_
    intro d' h1 h2 h3 h4 h5 h6
    exact hk'.out d' h1 h2 (RegK.trans (by regk) h3) h4 h5 h6
  · simp only [show (16 * c == 0) = false from by simp [hc0], Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All]
    intro af2
    simp only [show 16 * c < 64 from by omega, ↓reduceIte,
      show (16 * c == 1) = false from by simp; omega, Bool.false_eq_true, Kraken.Effects.All]
    intro of2
    refine b4_place_tail P s fr _ i cell2 c p L Q hm hN hi hc2 hp hL2 hl rfl ?_ hrdx hr9 hrsi hr8 hr12 ?_
    · show (BitVec.ofNat 64 1) <<< (16 * c) = _
      rw [b4_shl 1 _ (by rw [Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)), Nat.mul_one]
    · intro d' h1 h2 h3 h4 h5 h6
      exact hk'.out d' h1 h2 (RegK.trans (by regk) h3) h4 h5 h6

set_option maxHeartbeats 4000000 in
/-- **One placement step** (92 .. 106): `c = count[i] - bmin`, `workperm[lane c] = lab[i]`,
lane `c` += 1. -/
theorem b4_place_step (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i cell2 bmin c p L : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P s fr) (hN : P.n ≤ 65535) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (hc : s.count i = ((bmin + c : Nat) : Int)) (hc3 : c ≤ 3) (hbm : bmin + c < 2147483648)
    (hL : L < 2 ^ 64) (hLp : L / 2 ^ (16 * c) % 65536 = p)
    (hp : p < P.n) (hL2 : L + 2 ^ (16 * c) < 2 ^ 64) (hl : I32 (s.lab i))
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 i) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 L) (hr8 : d.regs.r8.toBitVec = P.pW)
    (hr12 : d.regs.r12.toBitVec = P.pl) (hr14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rax, .rcx, .rdx, .rdi, .rsi] d d' →
      (d'.dmem =⋆ Body P (pl4S s i p) fr) →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 1) →
      d'.regs.rsi.toBitVec = BitVec.ofNat 64 (L + 2 ^ (16 * c)) →
      (i + 1 ≤ cell2 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 92⟩) ∧
      (cell2 < i + 1 → Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d', b4A 107⟩)) :
    Eventually (step1 t3rb4Prog.toExecutable) Q ⟨d, b4A 92⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hin : i < P.n := by omega
  have hkI : I32 (s.count i) := ⟨by omega, by omega⟩
  obtain ⟨Fc, hFc⟩ := count_load hm hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFc ?_
    tsimp
    rw [hr14, hrdx, idx_addrK 4 i (by omega)]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.count i) hkI]
  simp only [hc, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  rename_i w1 f1
  have hw1 : w1 = BitVec.ofNat 64 c := by
    simp (config := { zetaDelta := true }) only [w1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv, hr10]
    rw [t7_sub _ _ (by omega) (by omega)]; congr 1; omega
  clear_value w1 f1
  subst hw1
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 4 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af ofl
  have hsh : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 c).toNat).toNat <<< 4 =
      BitVec.ofNat 64 (16 * c) := by
    simp only [Track4.Fn.ofNat_toNat_bv]; exact b4_shl _ _ (by omega)
  simp only [hsh]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcv : cnt = 16 * c := by
    simp (config := { zetaDelta := true }) only [cnt]
    simp only [Nat.shiftRight_zero, BitVec.toNat_ofNat, Track4.Fn.ofNat_toNat_bv]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  clear_value cnt; subst hcv
  have hX : L / 2 ^ (16 * c) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  by_cases hc0 : 16 * c = 0
  · simp only [hc0, Nat.reduceBEq, ↓reduceIte, Kraken.Effects.All]
    refine b4_place_mid P s fr _ i cell2 c p L (L / 2 ^ (16 * c)) Q hm hN hi hc2 hc3 hX hLp hp hL2 hl
      ?_ (by rw [hc0]) hrdx hr9 hrsi hr8 hr12 ?_
    · show d.regs.rsi.toBitVec = _; rw [hrsi, hc0]; simp
    · intro d' h1 h2 h3 h4 h5 h6
      exact hk'.out d' h1 h2 (RegK.trans (by regk) h3) h4 h5 h6
  · simp only [show (16 * c == 0) = false from by simp [hc0], Bool.false_eq_true, ↓reduceIte,
      Kraken.Effects.All]
    intro af2
    simp only [show 16 * c < 64 from by omega, ↓reduceIte,
      show (16 * c == 1) = false from by simp; omega, Bool.false_eq_true, Kraken.Effects.All]
    intro of2
    refine b4_place_mid P s fr _ i cell2 c p L (L / 2 ^ (16 * c)) Q hm hN hi hc2 hc3 hX hLp hp hL2 hl
      ?_ rfl hrdx hr9 hrsi hr8 hr12 ?_
    · show d.regs.rsi.toBitVec.ushiftRight (16 * c) = _
      rw [hrsi, b4_ushr _ _ hL]
    · intro d' h1 h2 h3 h4 h5 h6
      exact hk'.out d' h1 h2 (RegK.trans (by regk) h3) h4 h5 h6

end Track3.Refine.Nc
