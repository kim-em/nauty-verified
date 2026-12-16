import Track4.Fn.T3Refine.NcLoopPure
import Track4.Fn.T3Refine.NcSplitEntry
import Track4.Fn.T3Refine.NcSegs
import Track4.Fn.T3Refine.NcRelink

/-!
# One nonsingleton cell, the `bmin = bmax` branch (K8, CT3)

From `SegNcCount`'s post at `kNMash` (381): `nc_mash`, then `nc_mash_end`, `.Ln_subdone`, back
to `.Ln_cell` (307). `CellPostE` is the post of one nonsingleton cell (both
branches): the model state, the frame, Map N, `r8 = next`, `r11 = prev`, and `NcInv`.
CT3 (`nc_cell_mashE`): after the MASH, `count[cell1] = next; count[cell1+1] = cell2;
prev = cell1` (387) and `.Ln_subdone`, no relink.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

/-- The model state after a split nonsingleton cell and its relink (CT3: `relinkE`). -/
def cellSE (P : TP) (s1 : St) (cell1 cell2 : Nat) (nx : Int) : St :=
  { s1 with count := (rlRE P s1 cell1 cell2 nx).1 }

/-- `ntCell`'s state in the `bmin = bmax` branch. -/
def mS (s : St) (C B : Nat → Int) (bmin cell1 : Nat) : St :=
  { s with count := C, bucket := B, longcode := mash s.longcode (bmin + cell1) }

/-- The registers a cell's blocks may write. -/
abbrev cellRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

theorem RegK.mapN {l : List Reg64} {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : RegK l d d') (hl : ∀ r ∈ l, r ∈ cellRegs) (hN : MapN P sp ws fr d) : MapN P sp ws fr d' := by
  have g : ∀ r : Reg64, r ∉ cellRegs → d'.regs.get64 r = d.regs.get64 r :=
    fun r hr => h r fun h' => hr (hl r h')
  refine hN.ncCongr ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact UInt64.toBitVec_inj.mp (g .r12 (by simp))
    | exact UInt64.toBitVec_inj.mp (g .r14 (by simp))
    | exact UInt64.toBitVec_inj.mp (g .rbx (by simp))
    | exact UInt64.toBitVec_inj.mp (g .r13 (by simp))
    | exact UInt64.toBitVec_inj.mp (g .r15 (by simp))
    | exact UInt64.toBitVec_inj.mp (g .rbp (by simp))

theorem FrFix.ofK {t : MachineData} {P : TP} {a b : SF → Int} {l : List SF} (h : FrFix t P a)
    (hk : FrK l a b) (hl : ∀ f ∈ l, f.var = true) : FrFix t P b := by
  have g : ∀ f : SF, f.var = false → b f = a f := fun f hf => hk f fun h' => by
    have := hl f h'; rw [hf] at this; exact absurd this (by decide)
  exact ⟨(g .pnc rfl).trans h.pnc, (g .m rfl).trans h.m, (g .stride rfl).trans h.stride,
    (g .ws rfl).trans h.ws, (g .bucket rfl).trans h.bucket, (g .wp rfl).trans h.wp,
    (g .g rfl).trans h.g, (g .ptn rfl).trans h.ptn, (g .lev rfl).trans h.lev, (g .n rfl).trans h.n,
    (g .r15 rfl).trans h.r15, (g .r14 rfl).trans h.r14, (g .r13 rfl).trans h.r13,
    (g .r12 rfl).trans h.r12, (g .rbp rfl).trans h.rbp, (g .rbx rfl).trans h.rbx⟩

theorem rsp_of_regK {l : List Reg64} {d d' : MachineData} (h : RegK l d d') (hl : Reg64.rsp ∉ l)
    {x : BitVec 64} (hx : d.regs.rsp.toBitVec = x) : d'.regs.rsp.toBitVec = x := h.v .rsp hl hx

variable [WellFormedLayout t3Prog]

/-- After one nonsingleton cell, at `.Ln_subdone`'s jump target `.Lm_r` (`aLmr`, iteration 16; CT3:
`.Ln_cell`): the model state `s1`, the new `prev`, and `S_MODE` unchanged (`m`). -/
def CellPostE (t : MachineData) (P : TP) (sp : Spl) (m : Int) (s1 : St) (prev : Nat) (nx : Int)
    (st : MachineState) : Prop :=
  st.pc = aLmr ∧ ∃ fr', At t P s1 fr' st.data ∧ Loc s1 fr' ∧ MapN P sp s1.ws fr' st.data ∧
    fr' .mode = m ∧
    st.data.regs.r8.toBitVec = BitVec.ofInt 64 nx ∧
    st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev ∧ NcInv P s1 ∧ prev < P.n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 387 (`bmin = bmax`, CT3): `r10 = next`, `count[cell1] = next`, `count[cell1+1] = cell2`,
`prev = cell1`, `jmp .Ln_subdone` (512). -/
theorem nc_mash_end (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (cell1 cell2 : Nat)
    (nx : Int) (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hn : P.n < 1073741824) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hnf : fr .next = nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df → RegK [.r10, .r11] d d' →
      (d'.dmem =⋆ Body P { S with count := upd (upd S.count cell1 nx) (cell1 + 1) cell2 } fr) →
      d'.regs.r10.toBitVec = BitVec.ofInt 64 nx → d'.regs.r11.toBitVec = BitVec.ofNat 64 cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 557⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 418⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  have hc1 : cell1 < P.n := by omega
  have hc1n : cell1 + 1 < P.n := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .next) ?_
    tsimp; exact slot_eq hrsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, hnf]
  obtain ⟨F, hF⟩ := count_load hm hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm1
  have hm1 : dm1 =⋆ Body P { S with count := upd S.count cell1 nx } fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, idx_addrK 4 cell1 (by omega), ← cellAddr, nc_low32 _ hnx]
    exact count_store hm hc1 nx
  clear hdm
  obtain ⟨F2, hF2⟩ := count_load hm1 hc1n
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    tsimp; rw [h14, h8, addr_4p4 _ cell1 (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hdm : Mem.storeInt _ _ _ _ = dm2
  have hm2 : dm2 =⋆ Body P { S with count := upd (upd S.count cell1 nx) (cell1 + 1) cell2 } fr := by
    rw [← hdm]; tsimp
    rw [h14, h8, h9, ← addr_4p4 _ cell1 (by omega), nc_low32n (by omega)]
    exact count_store hm1 hc1n _
  clear hdm
  sym =>
  kstep 2
  tactic =>
  refine hk'.out _ ?_ ?_ ?_ hm2 ?_ ?_
  · rfl
  · rfl
  · regk
  · rfl
  · tsimp; exact h8

/-- **`bmin = bmax`** (381 to `.Ln_cell`, CT3): the MASH, the end stores, no relink. -/
theorem nc_cell_mashE (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin : Nat)
    (hF : Fx P) (ha : At t P { s with count := C, bucket := B } (ncFr fr cell1 nx) d)
    (hl : Loc s fr) (hN : MapN P sp s.ws (ncFr fr cell1 nx) d) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hC : ∀ i < P.n, I32 (C i)) (hB : ∀ i < P.n + 2, I32 (B i)) (hbn : bmin ≤ P.n + 1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) :
    Eventually (step1 t3Prog.toExecutable)
      (CellPostE t P sp (fr .mode) { mS s C B bmin cell1 with count := upd (upd C cell1 nx) (cell1 + 1) cell2 }
        cell1 nx) ⟨d, tA kNMash⟩ := by
  have hn := hF.nlt
  have hlc : ncFr fr cell1 nx .lc = (s.longcode : Int) := by
    simp only [ncFr, setF_ne _ _ (show SF.lc ≠ SF.next by decide),
      setF_ne _ _ (show SF.lc ≠ SF.cell1 by decide)]
    exact hl.lc
  have hlc2 : s.longcode < 2147483648 := by have := hI.lc; omega
  refine nc_mash P _ _ d bmin cell1 s.longcode _ ha.mem ha.rsp hn hbn (by omega) hlc hlc2 h10 h8 ?_
  intro d2 hro2 hdf2 hreg2 hm2
  have hfix2 : FrFix t P (setF (ncFr fr cell1 nx) .lc (mash s.longcode (bmin + cell1) : Nat)) :=
    ha.fix.set .lc rfl _
  refine nc_mash_end P _ _ d2 cell1 cell2 nx _ hm2 (hreg2.v .rsp (by simp) ha.rsp) hn hc12 hc2 hnx
    ?_ (hreg2.v .r8 (by simp) h8) (hreg2.v .r9 (by simp) h9) (hreg2.v .r14 (by simp) hN.r14) ?_
  · simp [ncFr, setF]
  intro d3 hro3 hdf3 hreg3 hm3 h103 h113
  refine nc_subdone P d3 _ ?_
  intro d4 hro4 hdf4 hm4 hreg4 h84
  have hCI : ∀ i < P.n, I32 (upd (upd C cell1 nx) (cell1 + 1) (cell2 : Int) i) := by
    intro i hi; simp only [upd]; split
    · exact ⟨by omega, by omega⟩
    · split
      · exact hnx
      · exact hC i hi
  refine .done _ ⟨rfl, _, ⟨hreg4.v .rsp (by simp) (hreg3.v .rsp (by simp)
      (hreg2.v .rsp (by simp) ha.rsp)),
    hdf4.trans (hdf3.trans (hdf2.trans ha.df)), hro4.trans (hro3.trans (hro2.trans ha.rom)),
    hm4 ▸ hm3, hfix2⟩, ⟨?_, ?_, ?_⟩,
    RegK.mapN (RegK.trans (hreg2.mono (l' := [.rax, .rcx, .r10, .r11, .r8]) (by simp))
      (RegK.trans (hreg3.mono (by simp)) (hreg4.mono (by simp)))) (by simp)
      (hN.ncFr (by simp [setF])), by simp [setF, ncFr], by rw [h84]; exact h103, hreg4.v .r11 (by simp) h113,
    ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨hCI, hB, hI.scr.workperm, ?_⟩, mash_lt _ _⟩, by omega⟩
  · simp [setF, mS]
  · simp [setF, ncFr, mS]; exact hl.hint
  · simp [setF, ncFr, mS]; exact hl.maxpos
  · have := mash_lt s.longcode (bmin + cell1)
    simp only [mS]; omega

end Track3.Refine.Nc
