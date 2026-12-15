import Track4.Fn.T3Refine.RcntBlk

/-!
# `t3_rcnt`'s window dispatch and the straight-line windows (DN-WS)

`rc_wdisp`: `.Lrc_w` (`cA 53`) picks loop `rcVar wn` by `r15 = -wn` (`wn = 2, 3, 4`: loops 1, 2, 3;
`wn > 4`: the general window, loop 4). `rc_cnt1/2/3`: the count blocks of the `wn = 2, 3, 4`
loops: `rax = popcnt(row[w] & ws[w])` summed over the window's words read directly at
`rbx + rdx - 8 wn ..` (`rbx = g + 8 (wlo + wn)`) and `r13 - 8 wn ..`, which is `vcount`
(`winCount`, `ncPS7`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The `t3_rcnt` loop of a window of `wn ≥ 2` words. -/
def rcVar (wn : Nat) : Nat := if wn = 2 then 1 else if wn = 3 then 2 else if wn = 4 then 3 else 4

theorem rc_var_lt (wn : Nat) : rcVar wn < 5 := by
  unfold rcVar; split
  · omega
  · split
    · omega
    · split <;> omega

theorem rc_daddr (X : BitVec 64) (a o : Nat) (k : Int64) (hk : k.toInt = -((o : Nat) : Int))
    (ho : o ≤ a) (ha : a < 2 ^ 63) :
    X + BitVec.ofNat 64 a + BitVec.ofInt 64 k.toInt = X + BitVec.ofNat 64 (a - o) := by
  rw [hk, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem rc_gaddr (X : BitVec 64) (a b o : Nat) (k : Int64) (hk : k.toInt = -((o : Nat) : Int))
    (ho : o ≤ a) (ha : a + b < 2 ^ 63) :
    X + BitVec.ofNat 64 a + BitVec.ofNat 64 (1 * b) + BitVec.ofInt 64 k.toInt =
      X + BitVec.ofNat 64 (a + b - o) := by
  rw [BitVec.add_assoc X, nc_add, Nat.one_mul]
  exact rc_daddr X (a + b) o k hk (by omega) ha

theorem rc_pop2 (a b : BitVec 64) : a.cpop + b.cpop = BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat) := by
  rw [← nc_add, ← rs_cpopN, ← rs_cpopN]

theorem rc_pop3 (a b c : BitVec 64) :
    a.cpop + b.cpop + c.cpop = BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat + c.cpop.toNat) := by
  rw [← nc_add, ← nc_add, ← rs_cpopN, ← rs_cpopN, ← rs_cpopN]

theorem rc_pop4 (a b c e : BitVec 64) :
    a.cpop + b.cpop + c.cpop + e.cpop =
      BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat + c.cpop.toNat + e.cpop.toNat) := by
  rw [← nc_add, ← nc_add, ← nc_add, ← rs_cpopN, ← rs_cpopN, ← rs_cpopN, ← rs_cpopN]

theorem rc_pop2' (a b : BitVec 64) : b.cpop + a.cpop = BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat) := by
  rw [BitVec.add_comm, rc_pop2]

theorem rc_pop3' (a b c : BitVec 64) :
    c.cpop + (b.cpop + a.cpop) = BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat + c.cpop.toNat) := by
  rw [← rc_pop3, BitVec.add_comm c.cpop, BitVec.add_comm b.cpop a.cpop]

theorem rc_pop4' (a b c e : BitVec 64) :
    e.cpop + (c.cpop + (b.cpop + a.cpop)) =
      BitVec.ofNat 64 (a.cpop.toNat + b.cpop.toNat + c.cpop.toNat + e.cpop.toNat) := by
  rw [← rc_pop4, BitVec.add_comm e.cpop, BitVec.add_comm c.cpop, BitVec.add_comm b.cpop a.cpop]

variable [WellFormedLayout t3rcntProg]
/- The pure `NcCountW` lemmas (`ncPS7_*`, `NcKeepW.*`) carry an unused `t3Prog` layout. -/
attribute [local instance] L54

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The `wn = 2` count blocks** (`.Lrc_k2`, DN-WS): 2 masked words, straight-line. -/
theorem rc_cnt1 (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : sp.wn = 2) : RcCnt 1 t P sp (fun _ => True) := by
  intro k hk s fr d i x ha hN _ hi hxn hlv h8
  simp only [rcF, rcE, rcM, rcD, rcB, Nat.reduceAdd] at hk ⊢
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm
  rw [if_neg (by omega)] at hm
  obtain ⟨_, hbx, h13, _, hbp⟩ := hm
  have hwin := hS.win
  rw [hw] at hbx h13 hwin
  have hMv : P.M * x + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hxn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  obtain ⟨G0, hG0⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 0) (by omega)
  obtain ⟨W0, hW0⟩ := ws_load ha.mem (i := sp.wlo + 0) (by omega)
  obtain ⟨G1, hG1⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 1) (by omega)
  obtain ⟨W1, hW1⟩ := ws_load ha.mem (i := sp.wlo + 1) (by omega)
  have hv : vcount P.par s.ws sp x = (P.gw (P.M * x + sp.wlo + 0) &&& s.ws (sp.wlo + 0)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 1) &&& s.ws (sp.wlo + 1)).cpop.toNat := by
    simp only [vcount, hp, Bool.false_eq_true, ↓reduceIte]
    rw [← ncPS7_win, hw]
    simp only [ncPS7_succ, ncPS7_zero, Nat.zero_add, Nat.add_zero, BitVec.and_comm]
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reduceSub] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 1
    tactic =>
    rename_i p _ _ _ _ _
    have hp' : p = BitVec.ofNat 64 (8 * (P.M * x)) := by
      simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hbp, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm x, Nat.mul_assoc]
    clear_value p; subst hp'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG0 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW0 ?_
      tsimp
      rw [h13, rc_daddr _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG1 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW1 ?_
      tsimp
      rw [h13, rc_daddr _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
    simp (config := {zetaDelta := true}) only [nc_ofInt8, wd, BitVec.ofInt_toInt, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [hv, rc_pop2']

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The `wn = 3` count blocks** (`.Lrc_k3`, DN-WS): 3 masked words, straight-line. -/
theorem rc_cnt2 (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : sp.wn = 3) : RcCnt 2 t P sp (fun _ => True) := by
  intro k hk s fr d i x ha hN _ hi hxn hlv h8
  simp only [rcF, rcE, rcM, rcD, rcB, Nat.reduceAdd] at hk ⊢
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm
  rw [if_neg (by omega)] at hm
  obtain ⟨_, hbx, h13, _, hbp⟩ := hm
  have hwin := hS.win
  rw [hw] at hbx h13 hwin
  have hMv : P.M * x + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hxn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  obtain ⟨G0, hG0⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 0) (by omega)
  obtain ⟨W0, hW0⟩ := ws_load ha.mem (i := sp.wlo + 0) (by omega)
  obtain ⟨G1, hG1⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 1) (by omega)
  obtain ⟨W1, hW1⟩ := ws_load ha.mem (i := sp.wlo + 1) (by omega)
  obtain ⟨G2, hG2⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 2) (by omega)
  obtain ⟨W2, hW2⟩ := ws_load ha.mem (i := sp.wlo + 2) (by omega)
  have hv : vcount P.par s.ws sp x = (P.gw (P.M * x + sp.wlo + 0) &&& s.ws (sp.wlo + 0)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 1) &&& s.ws (sp.wlo + 1)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 2) &&& s.ws (sp.wlo + 2)).cpop.toNat := by
    simp only [vcount, hp, Bool.false_eq_true, ↓reduceIte]
    rw [← ncPS7_win, hw]
    simp only [ncPS7_succ, ncPS7_zero, Nat.zero_add, Nat.add_zero, BitVec.and_comm]
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reduceSub] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 1
    tactic =>
    rename_i p _ _ _ _ _
    have hp' : p = BitVec.ofNat 64 (8 * (P.M * x)) := by
      simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hbp, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm x, Nat.mul_assoc]
    clear_value p; subst hp'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG0 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 24 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW0 ?_
      tsimp
      rw [h13, rc_daddr _ _ 24 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG1 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW1 ?_
      tsimp
      rw [h13, rc_daddr _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG2 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW2 ?_
      tsimp
      rw [h13, rc_daddr _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 2
    tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
    simp (config := {zetaDelta := true}) only [nc_ofInt8, wd, BitVec.ofInt_toInt, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [hv, rc_pop3']

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The `wn = 4` count blocks** (`.Lrc_k4`, DN-WS): 4 masked words, straight-line. -/
theorem rc_cnt3 (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : sp.wn = 4) : RcCnt 3 t P sp (fun _ => True) := by
  intro k hk s fr d i x ha hN _ hi hxn hlv h8
  simp only [rcF, rcE, rcM, rcD, rcB, Nat.reduceAdd] at hk ⊢
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hm
  rw [if_neg (by omega)] at hm
  obtain ⟨_, hbx, h13, _, hbp⟩ := hm
  have hwin := hS.win
  rw [hw] at hbx h13 hwin
  have hMv : P.M * x + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hxn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  obtain ⟨G0, hG0⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 0) (by omega)
  obtain ⟨W0, hW0⟩ := ws_load ha.mem (i := sp.wlo + 0) (by omega)
  obtain ⟨G1, hG1⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 1) (by omega)
  obtain ⟨W1, hW1⟩ := ws_load ha.mem (i := sp.wlo + 1) (by omega)
  obtain ⟨G2, hG2⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 2) (by omega)
  obtain ⟨W2, hW2⟩ := ws_load ha.mem (i := sp.wlo + 2) (by omega)
  obtain ⟨G3, hG3⟩ := g_load ha.mem (i := P.M * x + sp.wlo + 3) (by omega)
  obtain ⟨W3, hW3⟩ := ws_load ha.mem (i := sp.wlo + 3) (by omega)
  have hv : vcount P.par s.ws sp x = (P.gw (P.M * x + sp.wlo + 0) &&& s.ws (sp.wlo + 0)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 1) &&& s.ws (sp.wlo + 1)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 2) &&& s.ws (sp.wlo + 2)).cpop.toNat + (P.gw (P.M * x + sp.wlo + 3) &&& s.ws (sp.wlo + 3)).cpop.toNat := by
    simp only [vcount, hp, Bool.false_eq_true, ↓reduceIte]
    rw [← ncPS7_win, hw]
    simp only [ncPS7_succ, ncPS7_zero, Nat.zero_add, Nat.add_zero, BitVec.and_comm]
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reduceSub] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 1
    tactic =>
    rename_i p _ _ _ _ _
    have hp' : p = BitVec.ofNat 64 (8 * (P.M * x)) := by
      simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hbp, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm x, Nat.mul_assoc]
    clear_value p; subst hp'
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG0 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 32 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW0 ?_
      tsimp
      rw [h13, rc_daddr _ _ 32 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG1 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 24 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW1 ?_
      tsimp
      rw [h13, rc_daddr _ _ 24 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG2 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW2 ?_
      tsimp
      rw [h13, rc_daddr _ _ 16 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hG3 ?_
      tsimp
      rw [hbx, idx_addrK 1 _ (by omega), rc_gaddr _ _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hW3 ?_
      tsimp
      rw [h13, rc_daddr _ _ 8 _ rfl (by omega) (by omega), cellAddr]
      congr 2 <;> omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 3
    tactic =>
    refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
    simp (config := {zetaDelta := true}) only [nc_ofInt8, wd, BitVec.ofInt_toInt, Nat.shiftRight_zero,
      Track4.Fn.ofNat_toNat_bv]
    rw [hv, rc_pop4']

end Track3.Refine

