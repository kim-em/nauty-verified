import Track4.Fn.T3Refine.RcntWin

/-!
# `t3_rcnt`'s general window loop (loop 4, `.Lrc_wg`, `wn > 4`): the count blocks

The three copies (at `b = 258, 310, 364`) of the old `.Ln_welem` body (iteration 12's
`t7_wcount` with `NcCountW`'s `t9_*`), here parametric in the copy's first directive `b`:
directive `b + o` of each copy is old `t3Prog` directive `353 + o`. The leaf lemmas
(`rg_blkA/B/C`, `rg_head`, `rg_wlead`, `rg_w2a`, `rg_w2b`, `rg_w4b`) are one script for the three
copies; the compositions (`rg_w2`, `rg_w4`, `rg_window`, `rg_wcount`) are symbolic in `b`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout t3rcntProg]
attribute [local instance] L54

/-- `.Lrc_wdone*` takes no space. -/
theorem rg_wdone (k : Nat) (hk : k = 302 ∨ k = 354 ∨ k = 408) : cA k = cA (k + 1) := by
  rcases hk with rfl | rfl | rfl
  · exact rc_label 302 "L40b16a" (by decide)
  · exact rc_label 354 "L40b223" (by decide)
  · exact rc_label 408 "L40b2e4" (by decide)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rg_blkA (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      st.pc = cA (b + 23) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 15)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · have hMl := hF.Mlt; have hnl := hF.nlt
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    have hsum := ncPS7_le P s.ws wlo v j
    have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
    obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [h13, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hrdx, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      tsimp
      rw [h13, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF4 ?_
      tsimp
      rw [hrdx, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 4
    tactic =>
    rename_i a _ b _ c _ w _
    have ha' : a = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
      simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hb' : b = (s.ws (wlo + (j + 1)) &&& P.gw (P.M * v + wlo + (j + 1))).cpop := by
      simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) := by
      simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v j]
    clear_value a b c w; subst hw
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rg_blkB (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      st.pc = cA (b + 34) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 25)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · have hMl := hF.Mlt; have hnl := hF.nlt
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    have hsum := ncPS7_le P s.ws wlo v j
    have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j))
    obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [h13, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + j) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hrdx, hrcx, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      tsimp
      rw [h13, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF4 ?_
      tsimp
      rw [hrdx, hrcx, t9_addr _ _ _ 1 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 4
    tactic =>
    rename_i a _ b _ c _ w _
    have ha' : a = (s.ws (wlo + j) &&& P.gw (P.M * v + wlo + j)).cpop := by
      simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hb' : b = (s.ws (wlo + (j + 1)) &&& P.gw (P.M * v + wlo + (j + 1))).cpop := by
      simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)) := by
      simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v j]
    clear_value a b c w; subst hw
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rg_blkC (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j + 2 + 2 ≤ wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2)))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      st.pc = cA (b + 42) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2 + 2)) ∧
      st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 34)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · have hMl := hF.Mlt; have hnl := hF.nlt
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    have hsum := ncPS7_le P s.ws wlo v (j + 2)
    have hc1 := BitVec.toNat_cpop_le (s.ws (wlo + (j + 2)) &&& P.gw (P.M * v + wlo + (j + 2)))
    obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + (j + 2)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [h13, hrcx, t9_addr _ _ _ 2 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 2)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hrdx, hrcx, t9_addr _ _ _ 2 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F3, hF3⟩ := ws_load ha.mem (i := wlo + (j + 2 + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      tsimp
      rw [h13, hrcx, t9_addr _ _ _ 3 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F4, hF4⟩ := g_load ha.mem (i := P.M * v + wlo + (j + 2 + 1)) (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF4 ?_
      tsimp
      rw [hrdx, hrcx, t9_addr _ _ _ 3 _ rfl (by omega) (by omega), cellAddr]; congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 4
    tactic =>
    rename_i a _ b _ c _ w _
    have ha' : a = (s.ws (wlo + (j + 2)) &&& P.gw (P.M * v + wlo + (j + 2))).cpop := by
      simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hb' : b = (s.ws (wlo + (j + 2 + 1)) &&& P.gw (P.M * v + wlo + (j + 2 + 1))).cpop := by
      simp (config := {zetaDelta := true}) only [b, nc_ofInt8, wd, BitVec.ofInt_toInt,
        Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    have hw : w = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 2 + 2)) := by
      simp (config := {zetaDelta := true}) only [w, c, ha', hb', hrax, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [nc_addpop _ _ (by omega), nc_addpop _ _ (by omega), ncPS7_two P s.ws wlo v (j + 2)]
    clear_value a b c w; subst hw
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rg_wlead (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (v wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hw0 : 0 < wn) (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 wn)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 0)
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((∃ j, j < wn ∧ (wn - j) % 2 = 0 ∧ st.pc = cA (b + 12) ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j) ∧
          st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j)) ∨
        (st.pc = cA (b + 45) ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn))) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 5)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · have hMl := hF.Mlt; have hnl := hF.nlt
    have hw64 : wn < 2 ^ 64 := by omega
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hz : (w == BitVec.zero 8) = decide (wn % 2 = 0) := by
      simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact (t9_tb wn hw64).1
    clear_value w
    sym =>
    kstep 1
    tactic =>
    by_cases he : wn % 2 = 0
    · simp only [hz, decide_eq_true he, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨0, hw0, by omega, rfl, hrax, by rw [Nat.sub_zero]; exact hrcx⟩, rfl,
        NcKeepW.refl d⟩
    · simp only [hz, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
      have hrcx0 : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - 0) := by rw [Nat.sub_zero]; exact hrcx
      obtain ⟨F1, hF1⟩ := ws_load ha.mem (i := wlo + 0) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hF1 ?_
        tsimp
        rw [h13, hrcx0, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + wlo + 0) (by omega)
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hF2 ?_
        tsimp
        rw [hrdx, hrcx0, nc_negaddr _ _ _ (by omega) (by omega), cellAddr]; congr 2; omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      sym =>
      kstep 2
      tactic =>
      rename_i a _ w st
      have ha' : a = BitVec.ofNat 64 (ncPS7 P s.ws wlo v 1) := by
        simp (config := {zetaDelta := true}) only [a, nc_ofInt8, wd, BitVec.ofInt_toInt,
          Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
        rw [show (1 : Nat) = 0 + 1 from rfl, ncPS7_succ, ncPS7_zero]
        exact t9_cpop1 _
      have hw : w = -BitVec.ofNat 64 (wn - 1) := by
        simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero,
          Track4.Fn.ofNat_toNat_bv]
        exact nc_negsucc _ hw0 (by omega)
      have hz2 : st.zf = decide (wn - 1 = 0) := by
        simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
      clear_value a w st; subst ha' hw
      sym =>
      kstep 1
      tactic =>
      by_cases h1 : wn - 1 = 0
      · simp only [hz2, decide_eq_true h1, ↓reduceIte]
        have e : wn = 1 := by omega
        subst e
        exact .done _ ⟨Or.inr ⟨rg_wdone _ (by decide), rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
      · simp only [hz2, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        exact .done _ ⟨Or.inl ⟨1, by omega, by omega, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The `.Lrc_w2*` test (`b + 12`): `(-rcx) & 2` (one two-word step) or on to `.Lrc_word*`. -/
theorem rg_w2a (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (d : MachineData) (j wn : Nat)
    (hj : j < wn) (he : (wn - j) % 2 = 0) (hw64 : wn - j < 2 ^ 64)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j)) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      (((wn - j) % 4 = 0 ∧ st.pc = cA (b + 25)) ∨ (¬ (wn - j) % 4 = 0 ∧ st.pc = cA (b + 15))) ∧
      st.data.regs.rax = d.regs.rax ∧ st.data.regs.rcx = d.regs.rcx ∧ st.data.regs.rdx = d.regs.rdx ∧
      NcKeepW d st.data)
      ⟨d, cA (b + 12)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hz : (w == BitVec.zero 8) = decide ((wn - j) % 4 = 0 ∨ (wn - j) % 4 = 3) := by
      simp (config := {zetaDelta := true}) only [w, hrcx, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact (t9_tb (wn - j) hw64).2
    clear_value w
    sym =>
    kstep 1
    tactic =>
    by_cases h4 : (wn - j) % 4 = 0
    · simp only [hz, decide_eq_true (Or.inl h4), ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨h4, rfl⟩, rfl, rfl, rfl, NcKeepW.refl d⟩
    · simp only [hz, decide_eq_false (show ¬((wn - j) % 4 = 0 ∨ (wn - j) % 4 = 3) by omega),
        Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inr ⟨h4, rfl⟩, rfl, rfl, rfl, NcKeepW.refl d⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `addq $2, %rcx; je .Lrc_wdone*` (`b + 23`). -/
theorem rg_w2b (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (d : MachineData) (j wn : Nat)
    (hj : j + 2 ≤ wn) (hw63 : wn < 2 ^ 63)
    (hcx1 : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j)) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((j + 2 < wn ∧ st.pc = cA (b + 25)) ∨ (j + 2 = wn ∧ st.pc = cA (b + 45))) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 2)) ∧
      st.data.regs.rax = d.regs.rax ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 23)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hw : w = -BitVec.ofNat 64 (wn - (j + 2)) := by
      simp (config := {zetaDelta := true}) only [w, hcx1, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [t9_negadd _ _ (by omega) (by omega), Nat.sub_sub]
    have hz : st.zf = decide (wn - (j + 2) = 0) := by
      simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
    clear_value w st; subst hw
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : wn - (j + 2) = 0
    · simp only [hz, decide_eq_true h0, ↓reduceIte]
      exact .done _ ⟨Or.inr ⟨by omega, rg_wdone _ (by decide)⟩, rfl, rfl, rfl, NcKeepW.refl _⟩
    · simp only [hz, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeepW.refl _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `addq $4, %rcx; jne .Lrc_word*` (`b + 42`). -/
theorem rg_w4b (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (d : MachineData) (j wn : Nat)
    (hj : j + 4 ≤ wn) (hw63 : wn < 2 ^ 63)
    (hcx3 : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j)) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((j + 4 < wn ∧ st.pc = cA (b + 25)) ∨ (j + 4 = wn ∧ st.pc = cA (b + 45))) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 4)) ∧
      st.data.regs.rax = d.regs.rax ∧ st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 42)⟩ := by
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hw : w = -BitVec.ofNat 64 (wn - (j + 4)) := by
      simp (config := {zetaDelta := true}) only [w, hcx3, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      rw [t9_negadd _ _ (by omega) (by omega), Nat.sub_sub]
    have hz : st.zf = decide (wn - (j + 4) = 0) := by
      simp (config := {zetaDelta := true}) only [st, hw]; exact nc_neg_zero (by omega)
    clear_value w st; subst hw
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : wn - (j + 4) = 0
    · simp only [hz, decide_eq_true h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inr ⟨by omega, rg_wdone _ (by decide)⟩, rfl, rfl, rfl, NcKeepW.refl _⟩
    · simp only [hz, decide_eq_false h0, Bool.not_false, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, rfl, rfl, rfl, NcKeepW.refl _⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The element head (`b`): `rdx = 8 M lab[i]`, `rax = 0`, `rdx += rbx`, `rcx = r15 = -wn`. -/
theorem rg_head (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (i x wlo wn : Nat) (ha : At t P s fr d) (hF : Fx P)
    (hi : i < P.n) (hxn : x < P.n) (hlv : s.lab i = x) (hwin : wlo + wn ≤ P.M)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h12 : d.regs.r12.toBitVec = P.pl)
    (hbx : d.regs.rbx.toBitVec = P.g + BitVec.ofNat 64 (8 * (wlo + wn)))
    (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (8 * P.M))
    (h15 : d.regs.r15.toBitVec = -BitVec.ofNat 64 wn) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (b + 5) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 0 ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 wn ∧
      st.data.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * x + wlo + wn)) ∧
      NcKeepW d st.data)
      ⟨d, cA b⟩ := by
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hMv : P.M * x + P.M ≤ P.M * P.n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hxn
  have hMn : P.M * P.n < 2 ^ 55 := by
    calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
      _ = 2 ^ 55 := by decide
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  rcases hb with rfl | rfl | rfl <;> simp only [Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [h12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 4
    tactic =>
    rename_i p _ _ _ _ _ y _ w _
    have hp' : p = BitVec.ofNat 64 (8 * (P.M * x)) := by
      simp (config := {zetaDelta := true}) only [p, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        hbp, hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm x, Nat.mul_assoc]
    clear_value p; subst hp'
    have hy : y = 0#32 := by simp (config := {zetaDelta := true}) only [y, BitVec.xor_self]
    clear_value y; subst hy
    have hw : w = P.g + BitVec.ofNat 64 (8 * (P.M * x + wlo + wn)) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hbx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
    clear_value w; subst hw
    exact .done _ ⟨rfl, rfl, h15, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The two-word step and on (`rg_w2a`, `rg_blkA`, `rg_w2b`; old `t9_w2`). -/
theorem rg_w2 (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (he : (wn - j) % 2 = 0)
    (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((∃ j', j' < wn ∧ (wn - j') % 4 = 0 ∧ st.pc = cA (b + 25) ∧
          st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j') ∧
          st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j')) ∨
        (st.pc = cA (b + 45) ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn))) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 12)⟩ := by
  have hMl := hF.Mlt
  refine eventually_trans _ _ _ _ (rg_w2a b hb d j wn hj he (by omega) hrcx) ?_
  rintro ⟨d0, pc0⟩ ⟨hor, hax0, hcx0, hdx0, hk0⟩
  simp only at hor hax0 hcx0 hdx0 hk0
  rcases hor with ⟨h4, hpc⟩ | ⟨h4, hpc⟩
  · subst hpc
    exact .done _ ⟨Or.inl ⟨j, hj, h4, rfl, by rw [hax0]; exact hrax, by rw [hcx0]; exact hrcx⟩, hdx0, hk0⟩
  · subst hpc
    refine eventually_trans _ _ _ _ (rg_blkA b hb t P s fr d0 v j wlo wn (hk0.at' ha) hF hv
      (by omega) hwin (by rw [hcx0]; exact hrcx) (by rw [hax0]; exact hrax) (by rw [hdx0]; exact hrdx)
      (by rw [hk0.2.2.2.2.2.2.1]; exact h13)) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk⟩
    simp only at hpc hax hcx hdx hk
    subst hpc
    refine eventually_trans _ _ _ _ (rg_w2b b hb d1 j wn (by omega) (by omega)
      (by rw [hcx, hcx0]; exact hrcx)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor2, hcx2, hax2, hdx2, hk2⟩
    simp only at hor2 hcx2 hax2 hdx2 hk2
    have hk' := (hk0.trans hk).trans hk2
    have hdx' : d2.regs.rdx = d.regs.rdx := by rw [hdx2, hdx, hdx0]
    rcases hor2 with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · subst hpc
      exact .done _ ⟨Or.inl ⟨j + 2, hlt, by omega, rfl, by rw [hax2]; exact hax, hcx2⟩, hdx', hk'⟩
    · subst hpc; subst heq
      exact .done _ ⟨Or.inr ⟨rfl, by rw [hax2]; exact hax⟩, hdx', hk'⟩

/-- One `.Lrc_word*` pass (`rg_blkB`, `rg_blkC`, `rg_w4b`; old `t9_w4`). -/
theorem rg_w4 (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (d : MachineData) (v j wlo wn : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hv : v < P.n) (hj : j < wn) (h4 : (wn - j) % 4 = 0)
    (hwin : wlo + wn ≤ P.M)
    (hrcx : d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j))
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j))
    (hrdx : d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)))
    (h13 : d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn))) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((j + 4 < wn ∧ st.pc = cA (b + 25)) ∨ (j + 4 = wn ∧ st.pc = cA (b + 45))) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v (j + 4)) ∧
      st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - (j + 4)) ∧
      st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 25)⟩ := by
  have hMl := hF.Mlt
  refine eventually_trans _ _ _ _ (rg_blkB b hb t P s fr d v j wlo wn ha hF hv (by omega) hwin hrcx hrax
    hrdx h13) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk⟩
  simp only at hpc hax hcx hdx hk
  subst hpc
  have hcx1 : d1.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) := by rw [hcx]; exact hrcx
  refine eventually_trans _ _ _ _ (rg_blkC b hb t P s fr d1 v j wlo wn (hk.at' ha) hF hv (by omega) hwin hcx1
    hax (by rw [hdx]; exact hrdx) (by rw [hk.2.2.2.2.2.2.1]; exact h13)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hax2, hcx2, hdx2, hk2⟩
  simp only at hpc2 hax2 hcx2 hdx2 hk2
  subst hpc2
  have hcx3 : d2.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) := by rw [hcx2]; exact hcx1
  refine eventually_trans _ _ _ _ (rg_w4b b hb d2 j wn (by omega) (by omega) hcx3) ?_
  rintro ⟨d3, pc3⟩ ⟨hor, hcx4, hax3, hdx3, hk3⟩
  simp only at hor hcx4 hax3 hdx3 hk3
  exact .done _ ⟨hor, by rw [hax3]; exact hax2, hcx4, by rw [hdx3, hdx2, hdx], (hk.trans hk2).trans hk3⟩

/-- The `.Lrc_word*` loop (old `t9_window`). -/
theorem rg_window (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (s : St)
    (fr : SF → Int) (hF : Fx P) (v wlo wn : Nat) (hv : v < P.n) (hwin : wlo + wn ≤ P.M) :
    ∀ (k j : Nat) (d : MachineData), wn - j = k → j < wn → (wn - j) % 4 = 0 → At t P s fr d →
      d.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - j) →
      d.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v j) →
      d.regs.rdx.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v + wlo + wn)) →
      d.regs.r13.toBitVec = P.pS + BitVec.ofNat 64 (8 * (wlo + wn)) →
      Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (b + 45) ∧
        st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws wlo v wn) ∧
        st.data.regs.rdx = d.regs.rdx ∧ NcKeepW d st.data)
      ⟨d, cA (b + 25)⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j d hk hj h4 ha hrcx hrax hrdx h13
    refine eventually_trans _ _ _ _ (rg_w4 b hb t P s fr d v j wlo wn ha hF hv hj h4 hwin hrcx
      hrax hrdx h13) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc, hax, hcx, hdx, hk1⟩
    simp only at hax hcx hdx
    rcases hpc with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · simp only at hpc; subst hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (wn - (j + 4)) (by omega) (j + 4) d1 rfl hlt (by omega)
        (hk1.at' ha) hcx hax (by rw [hdx]; exact hrdx) (by rw [hk1.2.2.2.2.2.2.1]; exact h13))
      rintro st ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hdx, hk1.trans h4⟩
    · simp only at hpc; subst hpc
      subst heq
      exact .done _ ⟨rfl, hax, hdx, hk1⟩

/-- **A general-window count block** (copy `b`, old `t7_wcount`): `rax = vcount … x` at the store. -/
theorem rg_wcount (b : Nat) (hb : b = 258 ∨ b = 310 ∨ b = 364) (t : MachineData) (P : TP) (sp : Spl)
    (s : St) (fr : SF → Int) (d : MachineData) (i x : Nat) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d)
    (hF : Fx P) (hS : SpOk P sp) (hp : sp.pair = false) (hw1 : sp.wn ≠ 1) (hi : i < P.n)
    (hxn : x < P.n) (hlv : s.lab i = x) (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (b + 45) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp x) ∧ NcKeepW d st.data)
      ⟨d, cA b⟩ := by
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
  rw [if_neg hw1] at hm
  have hfin : ∀ st : MachineState, st.data.regs.rax.toBitVec = BitVec.ofNat 64 (ncPS7 P s.ws sp.wlo x sp.wn) →
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp x) := by
    intro st h; rw [h, ncPS7_win]; simp [vcount, hp]
  refine eventually_trans _ _ _ _ (rg_head b hb t P s fr d i x sp.wlo sp.wn ha hF hi hxn hlv hS.win h8
    hN.r12 hm.2.1 hm.2.2.2.2 hm.2.2.2.1) ?_
  rintro ⟨d0, pc0⟩ ⟨hpc0, hax0, hcx0, hdx0, hk0⟩
  simp only at hpc0 hax0 hcx0 hdx0 hk0
  subst hpc0
  have ha0 := hk0.at' ha
  refine eventually_trans _ _ _ _ (rg_wlead b hb t P s fr _ x sp.wlo sp.wn ha0 hF hxn
    (hS.wn hp) hS.win hcx0 hax0 hdx0 (by rw [hk0.2.2.2.2.2.2.1]; exact hm.2.2.1)) ?_
  rintro ⟨d1, pc1⟩ ⟨hor, hdx1, hk1⟩
  simp only at hor hdx1 hk1
  have ha1 : At t P s fr d1 := hk1.at' ha0
  have hk01 := hk0.trans hk1
  rcases hor with ⟨j, hj, he, hpc, hax, hcx⟩ | ⟨hpc, hax⟩
  · subst hpc
    refine eventually_trans _ _ _ _ (rg_w2 b hb t P s fr d1 x j sp.wlo sp.wn ha1 hF hxn hj he hS.win hcx hax
      (by rw [hdx1]; exact hdx0) (by rw [hk01.2.2.2.2.2.2.1]; exact hm.2.2.1)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor2, hdx2, hk2⟩
    simp only at hor2 hdx2 hk2
    rcases hor2 with ⟨j', hj', h4, hpc2, hax2, hcx2⟩ | ⟨hpc2, hax2⟩
    · subst hpc2
      refine eventually_weaken _ _ _ _ ?_ (rg_window b hb t P s fr hF x sp.wlo sp.wn hxn hS.win _ j' d2 rfl hj'
        h4 (hk2.at' ha1) hcx2 hax2 (by rw [hdx2, hdx1]; exact hdx0)
        (by rw [hk2.2.2.2.2.2.2.1, hk01.2.2.2.2.2.2.1]; exact hm.2.2.1))
      rintro st ⟨h1, h2, _, h4⟩
      exact ⟨h1, hfin st h2, (hk01.trans hk2).trans h4⟩
    · subst hpc2
      exact .done _ ⟨rfl, hfin _ hax2, hk01.trans hk2⟩
  · subst hpc
    exact .done _ ⟨rfl, hfin _ hax, hk01⟩

/-- **The general-window count blocks** (loop 4). -/
theorem rc_cnt4 (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw1 : sp.wn ≠ 1) : RcCnt 4 t P sp (fun _ => True) := by
  intro k hk s fr d i x ha hN _ hi hxn hlv h8
  simp only [rcF, rcE, rcM, rcD, rcB, Nat.reduceAdd] at hk ⊢
  have e : k + 46 - 1 = k + 45 := by omega
  rw [e]
  refine eventually_weaken _ _ _ _ ?_ (rg_wcount k hk t P sp s fr d i x ha hN hF hS hp hw1 hi hxn hlv h8)
  rintro st ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3, trivial⟩

/-- **Every window loop's count blocks** (`wn ≥ 2`, loop `rcVar wn`). -/
theorem rc_cntW (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw1 : sp.wn ≠ 1) : RcCnt (rcVar sp.wn) t P sp (fun _ => True) := by
  unfold rcVar
  split
  · exact rc_cnt1 t P sp hF hS hp (by assumption)
  · split
    · exact rc_cnt2 t P sp hF hS hp (by assumption)
    · split
      · exact rc_cnt3 t P sp hF hS hp (by assumption)
      · exact rc_cnt4 t P sp hF hS hp hw1

theorem rc_negInt {wn : Nat} (h : wn < 2 ^ 62) : (-BitVec.ofNat 64 wn).toInt = -(wn : Int) := by
  rw [BitVec.toInt_neg, toInt_ofNat64 (by omega), Int.bmod_def]
  split <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrc_w`** (`cA 53`): `cmpq $-4, %r15; jl .Lrc_wg; cmpq $-3, %r15; jl .Lrc_k4; je .Lrc_k3;
jmp .Lrc_k2` (`r15 = -wn`, `wn ≥ 2`): to loop `rcVar wn`'s first block. -/
theorem rc_wdisp (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (hN : MapN P sp s.ws fr d) (hS : SpOk P sp) (hF : Fx P) (hp : sp.pair = false) (hw1 : sp.wn ≠ 1) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (rcF (rcVar sp.wn)) ∧
      NcKeepW d st.data)
      ⟨d, cA 53⟩ := by
  have hm := hN.mode
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte, Bool.false_eq_true] at hm
  rw [if_neg hw1] at hm
  have h15 := hm.2.2.2.1
  have hw0 := hS.wn hp
  have hwM : sp.wn < 2 ^ 62 := by have := hS.win; have := hF.Mlt; omega
  have hr := rc_negInt hwM
  sym =>
  kstep 1
  tactic =>
  rename_i w st
  have hl : (st.sf != st.of) = decide (4 < sp.wn) := by
    simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h15]
    have e := cond_l64 (-BitVec.ofNat 64 sp.wn) 18446744073709551612#64
    rw [show (18446744073709551612#64 : BitVec 64).toInt = -4 by decide] at e
    rw [e, rc_negInt hwM]; simp only [decide_eq_decide]; omega
  clear_value w st
  sym =>
  kstep 1
  tactic =>
  by_cases h4 : 4 < sp.wn
  · simp only [hl, decide_eq_true h4, ↓reduceIte]
    have e : rcVar sp.wn = 4 := by
      unfold rcVar; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine .done _ ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    rw [e]; exact rc_label 257 "L40b0c7" (by decide)
  · simp only [hl, decide_eq_false h4, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w st
    have hl3 : (st.sf != st.of) = decide (3 < sp.wn) := by
      simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h15]
      have e := cond_l64 (-BitVec.ofNat 64 sp.wn) 18446744073709551613#64
      rw [show (18446744073709551613#64 : BitVec 64).toInt = -3 by decide] at e
      rw [e, rc_negInt hwM]; simp only [decide_eq_decide]; omega
    have hz : st.zf = decide (sp.wn = 3) := by
      simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h15]
      rw [cond_z64]; simp only [decide_eq_decide]
      constructor
      · intro h
        have := congrArg BitVec.toInt h
        rw [rc_negInt hwM, show (18446744073709551613#64 : BitVec 64).toInt = -3 by decide] at this; omega
      · intro h; rw [h]; decide
    clear_value w st
    sym =>
    kstep 1
    tactic =>
    by_cases h3 : 3 < sp.wn
    · simp only [hl3, decide_eq_true h3, ↓reduceIte]
      have e : rcVar sp.wn = 3 := by
        unfold rcVar; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      refine .done _ ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [e]; exact rc_label 179 "L40afa5" (by decide)
    · simp only [hl3, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      by_cases h33 : sp.wn = 3
      · simp only [hz, decide_eq_true h33, ↓reduceIte]
        have e : rcVar sp.wn = 2 := by
          unfold rcVar; rw [if_neg (by omega), if_pos h33]
        refine .done _ ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        rw [e]; exact rc_label 113 "L40aeb6" (by decide)
      · simp only [hz, decide_eq_false h33, Bool.false_eq_true, ↓reduceIte]
        sym =>
        kstep 1
        tactic =>
        have e : rcVar sp.wn = 1 := by
          unfold rcVar; rw [if_pos (by omega)]
        refine .done _ ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        rw [e]; exact rc_label 59 "L40adfa" (by decide)


end Track3.Refine

