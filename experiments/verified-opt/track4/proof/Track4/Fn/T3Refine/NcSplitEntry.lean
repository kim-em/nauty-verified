import Track4.Fn.T3Refine.NcSplitBase

/-!
# After the member loop (K5): the `bmin = bmax` MASH branch and the `.Ln_groups` entry

Directive indices of `t3Prog`: 378 (`leaq (%r10,%r8),%rcx`, `bmin = bmax`), 385 `.Ln_groups`
(`S_MAXCELL = -1`), 387 `.Ln_grp`, 476 `.Ln_tail`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- **`bmin = bmax`** (381): `longcode = MASH(longcode, bmin + cell1)`, on to the CT3 stores (387;
`count[cell1] = next`, `count[cell1+1] = cell2`, `prev = cell1`, `jmp .Ln_subdone`). -/
theorem nc_mash (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (bmin cell1 lc : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hb : bmin ≤ P.n + 1) (hc1 : cell1 < P.n)
    (hlc : fr .lc = (lc : Int)) (hlc2 : lc < 2147483648)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.rax, .rcx] d d' →
      (d'.dmem =⋆ Body P S (setF fr .lc (mash lc (bmin + cell1) : Nat))) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 397⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 391⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .lc) ?_
    tsimp; exact slot_eq hrsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hlc]
  sym =>
  kstep 3
  tactic =>
  rename_i x1 _ x2 _ x3 _
  have hv : BitVec.setWidth 64 x3 = BitVec.ofNat 64 (mash lc (bmin + cell1)) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr10, hr8]
    rw [lea1 bmin cell1 (by omega)]
    exact mash_bv lc (bmin + cell1) (by omega) (by omega)
  clear_value x1 x2 x3
  rw [hv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .lc) ?_
    tsimp; exact slot_eq hrsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hml : mash lc (bmin + cell1) < 32768 := by
    simp only [mash]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P S (setF fr .lc (mash lc (bmin + cell1) : Nat)) := by
    rw [← hdm]; tsimp; rw [toInt_ofNat64 (x := mash lc (bmin + cell1)) (by omega)]
    exact fr_store' hm hrsp .lc (k := 8) rfl _
  clear hdm
  refine hk'.out _ ?_ ?_ ?_ hm2
  · rfl
  · rfl
  · regk

set_option maxHeartbeats 4000000 in
/-- **`.Ln_groups`** (385): `S_MAXCELL = -1`, on to `.Ln_grp` (387). -/
theorem nc_groups (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → d'.regs = d.regs →
      (d'.dmem =⋆ Body P S (setF fr .maxcell (-1))) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 404⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 402⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .maxcell) ?_
    tsimp; exact slot_eq hrsp .maxcell rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P S (setF fr .maxcell (-1)) := by
    rw [← hdm]; tsimp
    exact fr_store' hm hrsp .maxcell (k := 120) rfl _
  clear hdm
  refine hk'.out _ ?_ ?_ ?_ hm2
  · rfl
  · rfl
  · rfl

end Track3.Refine.Nc
