import Track4.Fn.T3Refine.Segs

/-!
# `SegNtW` (`.Lnt` to `.Ln_cell`), part 1: the invariant `NtWI`, helpers, `.Lnt_clear`
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The registers and memory kept from `.Lnt` until the mode setup. -/
structure NtWI (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (split1 split2 : Nat)
    (d : MachineData) : Prop where
  ha : At t P s fr d
  loc : Loc s fr
  mapT : MapT P d
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 split1
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 split2
  rdi : d.regs.rdi.toBitVec = P.pS

theorem NtWI.congr {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {split1 split2 : Nat}
    {d d' : MachineData} (h : NtWI t P s fr split1 split2 d)
    (hsp : d'.regs.rsp = d.regs.rsp) (hdx : d'.regs.rdx = d.regs.rdx)
    (hsi : d'.regs.rsi = d.regs.rsi) (hdi : d'.regs.rdi = d.regs.rdi)
    (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (h14 : d'.regs.r14 = d.regs.r14) (h15 : d'.regs.r15 = d.regs.r15)
    (hbp : d'.regs.rbp = d.regs.rbp) (hdf : d'.df = d.df) (hrom : d'.rom = d.rom)
    (hm : d'.dmem = d.dmem) : NtWI t P s fr split1 split2 d' :=
  ⟨⟨hsp ▸ h.ha.rsp, hdf ▸ h.ha.df, hrom ▸ h.ha.rom, hm ▸ h.ha.mem, h.ha.fix⟩, h.loc,
    h.mapT.congr h12 h13 h14 h15 hbp, hdx ▸ h.rdx, hsi ▸ h.rsi, hdi ▸ h.rdi⟩

theorem nw_ofNat_zero_ne {k : Nat} (hk : k < 2 ^ 63) (h0 : k ≠ 0) :
    (BitVec.ofNat 64 k == BitVec.zero 64) = false := by
  rw [zero_iff64, toInt_ofNat64 hk]; simp only [decide_eq_false_iff_not]; omega

theorem nw_ofNat_zero : (BitVec.ofNat 64 0 == BitVec.zero 64) = true := rfl

theorem nw_succ_sub_one (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 1000000 in
/-- `.Lnt_clear` (index 222, `rax = k`): `EMPTYSET` top word first (`wsClear`). -/
theorem ntw_clear (t : MachineData) (P : TP) (fr : SF → Int) (split1 split2 : Nat)
    (hM : P.M < 33554432) :
    ∀ (k : Nat) (s : St) (d : MachineData), k ≤ P.M → NtWI t P s fr split1 split2 d →
      d.regs.rax.toBitVec = BitVec.ofNat 64 k →
    Eventually (step1 t3Prog.toExecutable)
      (fun st => st.pc = tA 238 ∧ NtWI t P { s with ws := wsClear k s.ws } fr split1 split2 st.data)
      ⟨d, tA 232⟩
  | 0, s, d, _, h, hrax => by
    sym =>
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 0 := by
      simp (config := {zetaDelta := true}) only [v, hrax, BitVec.and_self, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
    clear_value v; subst hv
    sym =>
    kstep 1
    tactic =>
    simp only [nw_ofNat_zero, ↓reduceIte]
    rw [show { s with ws := wsClear 0 s.ws } = s from rfl]
    exact .done _ ⟨rfl, h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  | k + 1, s, d, hk, h, hrax => by
    sym =>
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 (k+1) := by
      simp (config := {zetaDelta := true}) only [v, hrax, BitVec.and_self, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
    clear_value v; subst hv
    have hz := nw_ofNat_zero_ne (k := k + 1) (by omega) (by omega)
    sym =>
    kstep 1
    tactic =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F, hF⟩ := ws_load h.ha.mem (i := k) (by omega)
    sym =>
    kstep 1
    tactic =>
    rename_i v _
    have hv : v = BitVec.ofNat 64 k := by
      simp (config := {zetaDelta := true}) only [v, hrax, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv]
      exact nw_succ_sub_one k (by omega)
    clear_value v; subst hv
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF ?_
      tsimp
      rw [h.rdi, idx_addrK 8 k (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [h.rdi, idx_addrK 8 k (by omega), ← cellAddr]
    sym =>
    kstep 1
    tactic =>
    have hm := ws_store h.ha.mem (i := k) (by omega) 0#64
    exact ntw_clear t P fr split1 split2 hM k { s with ws := upd s.ws k 0 } _ (by omega)
      ⟨⟨h.ha.rsp, h.ha.df, h.ha.rom, hm, h.ha.fix⟩, ⟨h.loc.lc, h.loc.hint, h.loc.maxpos⟩, h.mapT.congr rfl rfl rfl rfl rfl,
        h.rdx, h.rsi, h.rdi⟩ rfl

end Track3.Refine
