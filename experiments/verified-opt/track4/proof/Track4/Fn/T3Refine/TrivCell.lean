import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.TrivScan
import Track4.Fn.T3Refine.TrivSplit
import Track4.Fn.T3Refine.TrivLink
import Track4.Fn.T3Refine.TrivGlue
import Track4.Fn.T3Refine.SegsE

/-!
# The trivial pass: region T's setup, the `.Lt_cell` loop (CT3, model `trivCellsE`), `SegTrivE`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- Region T's setup: `gptr = GRAPHROW(g, lab[split1], M)`, `prev = cell1 = 0`. -/
theorem tt_setup (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    {Q : MachineState → Prop} (split1 : Nat) (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr)
    (hT : MapT P d) (hs : split1 < P.n) (hlab : 0 ≤ s.lab split1 ∧ s.lab split1 < P.n)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1)
    (hK : THide (∀ d' : MachineData, TvB t P (s.lab split1).toNat s fr d' →
      d'.regs.r8.toBitVec = BitVec.ofNat 64 0 → d'.regs.r11.toBitVec = BitVec.ofNat 64 0 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA kT⟩ := by
  obtain ⟨Fl, hm⟩ := lab_load ha.mem hs
  have hn := hF.nlt
  have ea : P.pl + BitVec.ofInt 64 ((BitVec.ofNat 64 split1).toInt * ((4 : Nat) : Int)) =
      cellAddr 4 P.pl split1 := by
    rw [idx_addrK 4 _ (by omega), cellAddr]
  have hv : (s.lab split1).toNat < 2 ^ 31 := by omega
  have hv' : s.lab split1 = ((s.lab split1).toNat : Int) := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hm ?_
    tsimp
    rw [hT.r12, hrdx, ea]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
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
  case h_mem => tactic =>
    refine at_eq (fr_load ha.mem .g) ?_
    tsimp; exact slot_eq ha.rsp .g rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  refine hK.out _ ⟨⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, hl, hT.congr rfl rfl rfl rfl rfl, ?_⟩
    ?_ ?_
  · tsimp
    rw [ofInt_ofBytes_toBytes 64 8 rfl, ha.fix.g, BitVec.ofInt_toInt, ofInt_ofBytes_toBytes 64 8 rfl,
      ha.fix.stride, BitVec.ofInt_natCast, tv_sx_nat hv' hv, tvRow, ← BitVec.ofNat_mul]
    congr 2
    ac_rfl
  · tsimp; rw [BitVec.xor_self]; rfl
  · tsimp; rw [BitVec.xor_self]; rfl

/-- The pass's exit: `.Lmain` with the final state. -/
def TvPost (t : MachineData) (P : TP) (s' : St) (st : MachineState) : Prop :=
  st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s'

theorem tv_ofInt_toNat64 {x : Int} (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

/-- What `endAt` returning `some cell2` says about the loaded word. -/
theorem tv_endAt {P : Par} {count : Nat → Int} {c cell2 : Nat} (h : endAt P count c = some cell2) :
    (c : Int) < count (c + 1) ∧ count (c + 1) < P.n ∧ count (c + 1) = cell2 := by
  dsimp only [endAt] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc.1, hc.2, by omega⟩
  · exact absurd h (by simp)

/-- **`.Lt_cell`** (head), CT3: the trivial pass from `cell1` (`r8`), `prev` (`r11`), fuel `k`
(model `trivCellsE`). -/
theorem t_cells (t : MachineData) (P : TP) (v : Nat) (s' : St) (hF : Fx P) (hv : v < P.n)
    (hfin : s'.numcells < 2 * P.n) :
    ∀ (k cell1 prev : Nat) (s : St) (fr : SF → Int) (d : MachineData), TvInv P s → prev < P.n →
      cell1 < 2 ^ 31 → TvB t P v s fr d → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
      d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
      trivCellsE P.par v k cell1 prev s = some s' →
      Eventually (step1 t3Prog.toExecutable) (TvPost t P s') ⟨d, tA kTCell⟩ := by
  have hn := hF.nlt
  intro k
  induction k with
  | zero =>
    intro cell1 prev s fr d hinv hprev hc1 hb hr8 hr11 h
    refine tc_head t P v s fr d hn cell1 hc1 hb hr8 (THide.mk fun hge d' hb' => ?_)
      (THide.mk fun hlt _ _ _ _ => ?_)
    · simp only [trivCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨rfl, ⟨fr, hb'.at_, hb'.loc, hb'.mapT⟩, hinv.scr⟩
    · simp only [trivCellsE, TP.par_n, hlt, ↓reduceIte, reduceCtorEq] at h
  | succ k ih =>
    intro cell1 prev s fr d hinv hprev hc1 hb hr8 hr11 h
    refine tc_head t P v s fr d hn cell1 hc1 hb hr8 (THide.mk fun hge d' hb' => ?_)
      (THide.mk fun hlt d1 hb1 e1 e2 => ?_)
    · simp only [trivCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact .done _ ⟨rfl, ⟨fr, hb'.at_, hb'.loc, hb'.mapT⟩, hinv.scr⟩
    · simp only [trivCellsE, TP.par_n, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hnx
      have hnext : I32 (s.count cell1) := hinv.scr.count cell1 hlt
      refine tc_load t P v s fr d1 hn cell1 hlt hnext hb1 (by rw [e1]; exact hr8)
        (THide.mk fun d2 hb2 e3 e4 e5 => ?_)
      refine tc_ptn t P v s fr d2 hn hF.levlt cell1 hlt (hinv.ptn cell1 hlt) hinv.last
        hinv.scr.count hb2 (by rw [e3, e1]; exact hr8) (THide.mk fun hle d3 hb3 e6 e7 e8 => ?_)
        (THide.mk fun hgt hc1' d3 hb3 e6 e7 e8 e9 => ?_)
      · simp only [TP.par_level] at h
        simp only [hle, ↓reduceIte] at h
        refine ts_single t P v s fr d3 hn cell1 prev (s.count cell1) hlt hprev hnext hb3
          (by rw [e6, e3, e1]; exact hr8) (by rw [e7]; exact e5)
          (by rw [e8, e4, e2]; exact hr11) (THide.mk fun d4 hb4 e10 e11 => ?_)
        have hinv1 : TvInv P (if cell1 = 0 then s else
            { s with count := upd s.count prev (s.count cell1) }) := by
          split
          · exact hinv
          · exact ⟨hinv.lab, hinv.ptn, hinv.last, hinv.nc, ⟨fun i hi => by
              simp only [upd]; split
              · exact hnext
              · exact hinv.scr.count i hi, hinv.scr.bucket, hinv.scr.workperm, hinv.scr.lc⟩⟩
        exact ih _ _ _ fr d4 hinv1 hprev (by have := hnext.2; omega) hb4
          (by rw [e10, tv_ofInt_toNat64 (by omega)]) (by rw [e11, e8, e4, e2]; exact hr11) h
      · simp only [TP.par_level] at h
        simp only [show ¬ s.ptn cell1 ≤ (P.level : Int) by omega, ↓reduceIte] at h
        split at h
        · exact absurd h (by simp)
        rename_i cell2 hend
        obtain ⟨hlo, hhi, hval⟩ := tv_endAt hend
        simp only [TP.par_n] at hhi
        have hce1 : cell1 ≤ cell2 := by omega
        have hce2 : cell2 < P.n := by omega
        have hr9 : d3.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
          rw [e9, hval, BitVec.ofInt_natCast]
        refine ts_split t P v s fr d3 cell1 cell2 (s.count cell1)
          ⟨hb3, by rw [e6, e3, e1]; exact hr8, hr9, by rw [e7]; exact e5⟩
          (THide.mk fun d4 hc4 e10 e11 => ?_)
        split at h
        · exact absurd h (by simp)
        rename_i lab c1 c2 hsp
        have hfin' := Int.lt_of_le_of_lt (tv_trivCellsE_nc _ _ _ _ _ _ _ h) hfin
        refine t_splitcell t P v s fr cell1 _ (s.count cell1) d4 hF hv hce1 hce2 hnext hinv lab c1 c2
          hsp (by omega) hc4 e10 e11 (THide.mk fun hinv' hprev' fr' d5 hb5 e13 e14 => ?_)
        exact ih _ _ _ fr' d5 hinv' hprev' (by have := hnext.2; omega) hb5
          (by rw [e13, tv_ofInt_toNat64 (by omega)]) e14 h

/-- **Region T** (`kT` to `.Lmain`), CT3: the trivial pass of `split1` (`trivCellsE`). -/
theorem seg_trivE : SegTrivE := by
  intro t P s fr d split1 s' hF ha hl hT hg hsc hs hrdx htc hfin
  have hv := hg.lab split1 hs
  refine tt_setup t P s fr d split1 hF ha hl hT hs hv hrdx (THide.mk fun d' hb hr8 hr11 => ?_)
  exact t_cells t P _ s' hF (by omega) hfin (P.n + 1) 0 0 s fr d'
    ⟨hg.lab, hg.ptn32, hg.ptnLast, hg.nc.1, hsc⟩ hF.n0 (by decide) hb hr8 hr11 htc

/-- `SegTCellE` with the hypothesis `cell1 < 2^31` added: the frozen statement leaves `cell1`
unbounded, and for `cell1 ≥ 2^64` the register `r8 = ofNat 64 cell1` wraps (the model stops,
the machine does not), so it is not provable as stated. -/
def SegTCellE' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (v k cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapT P d → HInv P cell1 s → v < P.n → prev < P.n →
    cell1 < 2147483648 →
    d.regs.rdi.toBitVec = P.g + BitVec.ofNat 64 (8 * (P.M * v)) →
    d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 → d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    trivCellsE P.par v k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA kMain ∧ AtT t P s' st.data ∧ Scr P s')
      ⟨d, tA kTCell⟩

/-- **`.Lt_cell`** (head), CT3 (`SegTCellE` with `cell1 < 2^31`). -/
theorem seg_tcellE' : SegTCellE' := by
  intro t P s fr d v k cell1 prev s' hF ha hl hT hi hv hprev hc1 hrdi hr8 hr11 htc hfin
  exact t_cells t P v s' hF hv hfin k cell1 prev s fr d
    ⟨hi.lab, hi.ptn, hi.ptnLast, hi.nc, hi.scr⟩ hprev hc1 ⟨ha, hl, hT, hrdi⟩ hr8 hr11 htc

end Track3.Refine
