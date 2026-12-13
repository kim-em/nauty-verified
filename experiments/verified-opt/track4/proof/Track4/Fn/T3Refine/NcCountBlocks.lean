import Track4.Fn.T3Refine.NcCountWin

/-!
# The member loop's blocks (K4)

* `nc_count` (`.Ln_elem` to `.Ln_counted`): `rax = vcount ... lab[i]`, pair bits or the window
  loop (`nc_window`);
* `nc_counted` (`.Ln_counted`): first member (`count[i] = bmin = bmax = cnt`, `bucket[cnt] = 1`)
  to `.Ln_enext`, or on to `.Ln_bmin`;
* `nc_bmin`, `nc_bmax` (the zeroing loops, by induction; `members.zeroDown`/`zeroUp`);
* `nc_bump` (`++bucket[cnt]; count[i] = cnt`);
* `nc_enext` (`++i`, back to `.Ln_elem`, or `r8 = S_CELL1` and the `bmin == bmax` branch).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]
set_option linter.unusedSimpArgs false
set_option linter.deprecated false


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_count (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (i v : Nat) (ha : At t P s fr d) (hN : MapN P sp fr d) (hF : Fx P) (hS : SpOk P sp) (hi : i < P.n)
    (hvn : v < P.n) (hlv : s.lab i = v)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNCounted ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp v) ∧ NcKeep d st.data)
      ⟨d, tA kNElem⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .stride) ?_
    tsimp; exact slot_eq ha.rsp .stride rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .mode) ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i x _ w st
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
  clear_value x; subst hx
  have hz : st.zf = decide (sp.pair = false) := by
    have hm := hN.mode
    unfold ModeRegs at hm
    cases hp : sp.pair <;> simp only [hp, ↓reduceIte] at hm <;>
      simp (config := {zetaDelta := true}) only [st, w, nc_ofInt8, hm.1] <;> decide
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  have hm := hN.mode
  unfold ModeRegs at hm
  cases hp : sp.pair
  · simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
    simp only [hz, hp, decide_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i w _
    have hw : w = P.g + BitVec.ofNat 64 (8 * (P.M * v + sp.wlo + sp.wn)) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        nc_ofInt8, ha.fix.stride, hlv, BitVec.ofInt_natCast, hm.2.1, nc_mul, BitVec.add_assoc, nc_add]
      have e : v * (8 * P.M) = 8 * (P.M * v) := by rw [Nat.mul_comm v, Nat.mul_assoc]
      rw [e]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    clear_value w; subst hw
    refine eventually_weaken _ _ _ _ ?_ (nc_window t P s fr hF v sp.wlo sp.wn hvn hS.win
      (sp.wn - 0) 0 _ rfl (hS.wn hp) (ha.ncCongr rfl rfl rfl rfl) (by rw [Nat.sub_zero]; exact hm.2.2.2)
      rfl rfl hm.2.2.1)
    rintro st ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, NcKeep.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩ h4⟩
    rw [h2, ncPS_win]; simp [vcount, hp]
  · simp only [hp, ↓reduceIte] at hm
    simp only [hz, hp, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hrd : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (s.lab i)).toNat).toNat *
        BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (fr SF.stride))) = BitVec.ofNat 64 (8 * (P.M * v)) := by
      simp only [Track4.Fn.ofNat_toNat_bv, nc_ofInt8, ha.fix.stride, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1; rw [Nat.mul_comm v, Nat.mul_assoc]
    simp only [hrd]
    have hMl := hF.Mlt; have hnl := hF.nlt
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    have hv1 : sp.v1 / 64 < P.M := by have := hS.v1; have := hF.nM; omega
    have hv2 : sp.v2 / 64 < P.M := by have := hS.v2; have := hF.nM; omega
    obtain ⟨F1, hF1⟩ := g_load ha.mem (i := P.M * v + sp.v1 / 64) (by omega)
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [hm.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + sp.v2 / 64) (by omega)
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hm.2.2.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 3
    tactic =>
    rename_i x _ _ _ w _
    have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [x, BitVec.xor_self]
    clear_value x; subst hx
    have hw : w = BitVec.ofNat 64 (vcount P.par s.ws sp v) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        nc_setb, nc_setb', nc_ofInt8, wd, BitVec.ofInt_toInt, hm.2.2.1, hm.2.2.2.2, nc_add]
      simp only [vcount, hp, ↓reduceIte, adj, TP.par_m, TP.par_g]
      congr 1
      by_cases h12 : sp.v2 = sp.v1
      · simp [h12]
        by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;> simp [e1, beq_false_of_ne]
      · simp [h12]
        by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;>
          by_cases e2 : P.gw (P.M * v + sp.v2 / 64) &&& bit sp.v2 = 0#64 <;>
          simp [e1, e2, beq_false_of_ne]
    clear_value w; subst hw
    exact .done _ ⟨rfl, rfl, NcKeep.refl d⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_counted (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i cell1 c : Nat) (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hc : c ≤ P.n + 1)
    (hc1 : cell1 < P.n) (hfc : fr .cell1 = cell1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (h14 : d.regs.r14.toBitVec = P.pcnt) (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (i = cell1 ∧ st.pc = tA kNEnext ∧
        At t P { s with count := upd s.count i c, bucket := upd s.bucket c 1 } fr st.data ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 c ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 c ∧
        NcKeepR d st.data) ∨
      (i ≠ cell1 ∧ st.pc = tA kNBmin ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kNCounted⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .cell1) ?_
    tsimp; exact slot_eq ha.rsp .cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w st
  have hz : st.zf = decide (i = cell1) := by
    rw [← nc_zf (a := i) (b := cell1) (by omega) (by omega)]
    simp (config := {zetaDelta := true}) only [st, w, h8, nc_ofInt8, hfc, BitVec.ofInt_natCast]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases he : i = cell1
  · simp only [hz, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F, hF1⟩ := count_load ha.mem hi
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [h14, h8, hax, idx_addrK 4 i (by omega), ← cellAddr, nc_low32n (by omega)]
    have hm1 := count_store ha.mem hi c
    obtain ⟨F2, hF2⟩ := bucket_load hm1 (i := c) (by omega)
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp; rw [hdi, hax, idx_addrK 4 c (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hdi, hax, idx_addrK 4 c (by omega), ← cellAddr]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inl ⟨he, rfl, NcKeepR.at (d := d) (NcKeepR.refl d) ha
      (bucket_store hm1 (by omega) 1), rfl, rfl, NcKeepR.refl d⟩)
  · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inr ⟨he, rfl, rfl, rfl, rfl, rfl⟩)


theorem nc_zeroDown_le (bk : Nat → Int) {b c : Nat} (h : b ≤ c) : members.zeroDown bk b c = bk := by
  funext j; simp only [members.zeroDown]; rw [if_neg (by omega)]

theorem nc_zeroDown_step (bk : Nat → Int) {b c : Nat} (h : c < b) :
    members.zeroDown (upd bk (b - 1) 0) (b - 1) c = members.zeroDown bk b c := by
  funext j; simp only [members.zeroDown, upd]
  by_cases h1 : c ≤ j ∧ j < b - 1
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : j = b - 1
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem nc_zeroUp_le (bk : Nat → Int) {b c : Nat} (h : c ≤ b) : members.zeroUp bk b c = bk := by
  funext j; simp only [members.zeroUp]; rw [if_neg (by omega)]

theorem nc_zeroUp_step (bk : Nat → Int) {b c : Nat} (h : b < c) :
    members.zeroUp (upd bk (b + 1) 0) (b + 1) c = members.zeroUp bk b c := by
  funext j; simp only [members.zeroUp, upd]
  by_cases h1 : b + 1 < j ∧ j ≤ c
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : j = b + 1
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_bmin_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (b c : Nat) (ha : At t P s fr d) (hF : Fx P) (hb : b ≤ P.n + 1) (hc : c ≤ P.n + 1)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 b) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (b ≤ c ∧ st.pc = tA kNBmax ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (c < b ∧ st.pc = tA kNBmin ∧ st.data.regs = { d.regs with r10 := ⟨BitVec.ofNat 64 (b - 1)⟩ } ∧
        At t P { s with bucket := upd s.bucket (b - 1) 0 } fr st.data))
      ⟨d, tA kNBmin⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide ((b : Int) ≤ c) := by
    have := cond_le64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h10, hax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 (show b < 2^63 by omega),
      toInt_ofNat64 (show c < 2^63 by omega)]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hbc : (b : Int) ≤ c
  · simp only [hle, decide_eq_true hbc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hle, decide_eq_false hbc, Bool.false_eq_true, ↓reduceIte]
    have hcb : c < b := by omega
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (b - 1) := by
      simp (config := {zetaDelta := true}) only [w, h10, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      exact nc_pred b (by omega) (by omega)
    clear_value w; subst hw
    obtain ⟨F, hF1⟩ := bucket_load ha.mem (i := b - 1) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hdi, idx_addrK 4 (b - 1) (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hdi, idx_addrK 4 (b - 1) (by omega), ← cellAddr]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, bucket_store ha.mem (by omega) 0,
      ha.fix⟩⟩)

theorem nc_bmin (t : MachineData) (P : TP) (fr : SF → Int) (hF : Fx P) (c : Nat)
    (hc : c ≤ P.n + 1) :
    ∀ (k b : Nat) (s : St) (d : MachineData), b - c = k → b ≤ P.n + 1 → At t P s fr d →
      d.regs.r10.toBitVec = BitVec.ofNat 64 b → d.regs.rax.toBitVec = BitVec.ofNat 64 c →
      d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNBmax ∧
        At t P { s with bucket := members.zeroDown s.bucket b c } fr st.data ∧
        st.data.regs.r10.toBitVec = BitVec.ofNat 64 (min b c) ∧
        st.data.regs.rax = d.regs.rax ∧ st.data.regs.r11 = d.regs.r11 ∧ NcKeepR d st.data)
      ⟨d, tA kNBmin⟩ := by
  intro k
  induction k with
  | zero =>
    intro b s d hk hb ha h10 hax hdi
    refine eventually_weaken _ _ _ _ ?_ (nc_bmin_step t P s fr d b c ha hF hb hc h10 hax hdi)
    rintro ⟨d1, pc1⟩ (⟨hbc, hpc, hr, hm, hro, hdf⟩ | ⟨hbc, _⟩)
    · simp only at hpc hr hm hro hdf
      refine ⟨hpc, ?_, ?_, by rw [hr], by rw [hr], ?_⟩
      · rw [nc_zeroDown_le _ hbc]; exact ha.ncCongr (by rw [hr]) hdf hro hm
      · rw [hr, h10, Nat.min_eq_left hbc]
      · rw [NcKeepR, hr, hro, hdf]; exact NcKeepR.refl d
    · omega
  | succ k ih =>
    intro b s d hk hb ha h10 hax hdi
    refine eventually_trans _ _ _ _ (nc_bmin_step t P s fr d b c ha hF hb hc h10 hax hdi) ?_
    rintro ⟨d1, pc1⟩ (⟨hbc, _⟩ | ⟨hbc, hpc, hr, ha1⟩)
    · omega
    simp only at hpc hr ha1
    obtain rfl : pc1 = tA kNBmin := hpc
    refine eventually_weaken _ _ _ _ ?_ (ih (b - 1) _ d1 (by omega) (by omega) ha1 (by rw [hr])
      (by rw [hr]; exact hax) (by rw [hr]; exact hdi))
    rintro st ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, ?_, by rw [h4, hr], by rw [h5, hr], ?_⟩
    · simp only at h2; rwa [nc_zeroDown_step _ hbc] at h2
    · rw [h3, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    · refine NcKeepR.trans ?_ h6
      rw [NcKeepR, hr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha1.rom.trans ha.rom.symm,
        ha1.df.trans ha.df.symm⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_bmax_step (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (b c : Nat) (ha : At t P s fr d) (hF : Fx P) (hb : b ≤ P.n + 1) (hc : c ≤ P.n + 1)
    (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 b) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (c ≤ b ∧ st.pc = tA kNBump ∧ st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧
        st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (b < c ∧ st.pc = tA kNBmax ∧ st.data.regs = { d.regs with r11 := ⟨BitVec.ofNat 64 (b + 1)⟩ } ∧
        At t P { s with bucket := upd s.bucket (b + 1) 0 } fr st.data))
      ⟨d, tA kNBmax⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : (st.sf == st.of) = decide ((c : Int) ≤ b) := by
    have := cond_ge64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 c)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h11, hax, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 (show b < 2^63 by omega),
      toInt_ofNat64 (show c < 2^63 by omega)]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hbc : (c : Int) ≤ b
  · simp only [hle, decide_eq_true hbc, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hle, decide_eq_false hbc, Bool.false_eq_true, ↓reduceIte]
    have hcb : b < c := by omega
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (b + 1) := by
      simp (config := {zetaDelta := true}) only [w, h11, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      exact nc_succ b
    clear_value w; subst hw
    obtain ⟨F, hF1⟩ := bucket_load ha.mem (i := b + 1) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hdi, idx_addrK 4 (b + 1) (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [hdi, idx_addrK 4 (b + 1) (by omega), ← cellAddr]
    sym =>
    kstep 1
    tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, rfl, ⟨ha.rsp, ha.df, ha.rom, bucket_store ha.mem (by omega) 0,
      ha.fix⟩⟩)

theorem nc_bmax (t : MachineData) (P : TP) (fr : SF → Int) (hF : Fx P) (c : Nat)
    (hc : c ≤ P.n + 1) :
    ∀ (k b : Nat) (s : St) (d : MachineData), c - b = k → b ≤ P.n + 1 → At t P s fr d →
      d.regs.r11.toBitVec = BitVec.ofNat 64 b → d.regs.rax.toBitVec = BitVec.ofNat 64 c →
      d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNBump ∧
        At t P { s with bucket := members.zeroUp s.bucket b c } fr st.data ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 (max b c) ∧
        st.data.regs.rax = d.regs.rax ∧ st.data.regs.r10 = d.regs.r10 ∧ NcKeepR d st.data)
      ⟨d, tA kNBmax⟩ := by
  intro k
  induction k with
  | zero =>
    intro b s d hk hb ha h11 hax hdi
    refine eventually_weaken _ _ _ _ ?_ (nc_bmax_step t P s fr d b c ha hF hb hc h11 hax hdi)
    rintro ⟨d1, pc1⟩ (⟨hbc, hpc, hr, hm, hro, hdf⟩ | ⟨hbc, _⟩)
    · simp only at hpc hr hm hro hdf
      refine ⟨hpc, ?_, ?_, by rw [hr], by rw [hr], ?_⟩
      · rw [nc_zeroUp_le _ hbc]; exact ha.ncCongr (by rw [hr]) hdf hro hm
      · rw [hr, h11, Nat.max_eq_left hbc]
      · rw [NcKeepR, hr, hro, hdf]; exact NcKeepR.refl d
    · omega
  | succ k ih =>
    intro b s d hk hb ha h11 hax hdi
    refine eventually_trans _ _ _ _ (nc_bmax_step t P s fr d b c ha hF hb hc h11 hax hdi) ?_
    rintro ⟨d1, pc1⟩ (⟨hbc, _⟩ | ⟨hbc, hpc, hr, ha1⟩)
    · omega
    simp only at hpc hr ha1
    obtain rfl : pc1 = tA kNBmax := hpc
    refine eventually_weaken _ _ _ _ ?_ (ih (b + 1) _ d1 (by omega) (by omega) ha1 (by rw [hr])
      (by rw [hr]; exact hax) (by rw [hr]; exact hdi))
    rintro st ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, ?_, ?_, by rw [h4, hr], by rw [h5, hr], ?_⟩
    · simp only at h2; rwa [nc_zeroUp_step _ hbc] at h2
    · rw [h3, Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]
    · refine NcKeepR.trans ?_ h6
      rw [NcKeepR, hr]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha1.rom.trans ha.rom.symm,
        ha1.df.trans ha.df.symm⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_bump (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i c : Nat) (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hc : c ≤ P.n + 1)
    (hbk : 0 ≤ s.bucket c ∧ s.bucket c ≤ P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (h14 : d.regs.r14.toBitVec = P.pcnt) (hdi : d.regs.rdi.toBitVec = P.pB) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNEnext ∧
      At t P { s with bucket := upd s.bucket c (s.bucket c + 1), count := upd s.count i c } fr st.data ∧
      st.data.regs = d.regs)
      ⟨d, tA kNBump⟩ := by
  have hnl := hF.nlt
  have hb2 : s.bucket c < 2147483647 := by
    have h1 := hbk.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  obtain ⟨F, hF1⟩ := bucket_load ha.mem (i := c) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hdi, hax, idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [hdi, hax, idx_addrK 4 c (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [hdi, hax, idx_addrK 4 c (by omega), ← cellAddr, nc_inc32 _ hbk.1 hb2]
  have hm1 := bucket_store ha.mem (i := c) (by omega) (s.bucket c + 1)
  obtain ⟨F2, hF2⟩ := count_load hm1 hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h14, h8, hax, idx_addrK 4 i (by omega), ← cellAddr, nc_low32n (by omega)]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, count_store hm1 hi c, ha.fix⟩, rfl⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_enext (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (i cell1 cell2 bmin bmax : Nat) (ha : At t P s fr d) (hF : Fx P) (hi : i ≤ cell2) (hc2 : cell2 < P.n)
    (hfc : fr .cell1 = cell1) (hb1 : bmin ≤ P.n + 1) (hb2 : bmax ≤ P.n + 1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) :
    Eventually (step1 t3Prog.toExecutable) (fun st =>
      (i + 1 ≤ cell2 ∧ st.pc = tA kNElem ∧ st.data.regs = { d.regs with r8 := ⟨BitVec.ofNat 64 (i + 1)⟩ } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df) ∨
      (cell2 < i + 1 ∧ ((st.pc = tA kNMash ∧ bmin = bmax) ∨ (st.pc = tA kNGroups ∧ bmin ≠ bmax)) ∧
        st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
        st.data.regs = { d.regs with r8 := st.data.regs.r8 } ∧
        st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df))
      ⟨d, tA kNEnext⟩ := by
  have hnl := hF.nlt
  sym =>
  kstep 1
  tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (i + 1) := by
    simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
  clear_value w; subst hw
  sym =>
  kstep 1
  kstep 0
  tactic =>
  rename_i w st
  have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
    have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
    rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
    rw [← this]
    simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 (show i + 1 < 2^63 by omega),
      toInt_ofNat64 (show cell2 < 2^63 by omega)]
  clear_value st w
  sym =>
  kstep 1
  tactic =>
  by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
  · simp only [hle, decide_eq_true hic, ↓reduceIte]
    exact .done _ (Or.inl ⟨by omega, rfl, rfl, rfl, rfl, rfl⟩)
  · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    have hic' : cell2 < i + 1 := by omega
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load ha.mem .cell1) ?_
      tsimp; exact slot_eq ha.rsp .cell1 rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rename_i w st
    have hz : st.zf = decide (bmin = bmax) := by
      rw [← nc_zf (a := bmin) (b := bmax) (by omega) (by omega)]
      simp (config := {zetaDelta := true}) only [st, w, h10, h11, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
    clear_value st w
    sym =>
    kstep 1
    tactic =>
    by_cases hb : bmin = bmax
    · simp only [hz, decide_eq_true hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact .done _ (Or.inr ⟨hic', Or.inl ⟨rfl, hb⟩, by simp [nc_ofInt8, hfc], rfl, rfl, rfl, rfl⟩)
    · simp only [hz, decide_eq_false hb, Bool.not_false, ↓reduceIte]
      exact .done _ (Or.inr ⟨hic', Or.inr ⟨rfl, hb⟩, by simp [nc_ofInt8, hfc], rfl, rfl, rfl, rfl⟩)

end Track3.Refine
