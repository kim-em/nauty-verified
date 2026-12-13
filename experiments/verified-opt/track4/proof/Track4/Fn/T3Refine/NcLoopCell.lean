import Track4.Fn.T3Refine.NcLoopPure
import Track4.Fn.T3Refine.NcSplitEntry
import Track4.Fn.T3Refine.NcSegs
import Track4.Fn.T3Refine.NcRelink

/-!
# One nonsingleton cell, the `bmin = bmax` branch (K8)

From `SegNcCount`'s post at `kNMash` (378): `nc_mash`, then `.Ln_tail` and the relink
(`nc_tail_all`) back to `.Ln_cell` (300). `CellPost` is the post of one nonsingleton cell (both
branches): the model state `cellS` (P1's `ntCells` step), the frame, Map N, `r8 = next`,
`r11 = prev`, and `NcInv`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

/-- The model state after a nonsingleton cell and its relink. -/
def cellS (P : TP) (s1 : St) (cell1 cell2 : Nat) (nx : Int) : St :=
  { s1 with count := (rlR P s1 cell1 cell2 nx).1 }

/-- `ntCell`'s state in the `bmin = bmax` branch. -/
def mS (s : St) (C B : Nat → Int) (bmin cell1 : Nat) : St :=
  { s with count := C, bucket := B, longcode := mash s.longcode (bmin + cell1) }

/-- The registers a cell's blocks may write. -/
abbrev cellRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

theorem RegK.mapN {l : List Reg64} {P : TP} {sp : Spl} {fr : SF → Int} {d d' : MachineData}
    (h : RegK l d d') (hl : ∀ r ∈ l, r ∈ cellRegs) (hN : MapN P sp fr d) : MapN P sp fr d' := by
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

/-- After one nonsingleton cell, at `.Ln_cell`. -/
def CellPost (t : MachineData) (P : TP) (sp : Spl) (s1 : St) (cell1 cell2 : Nat) (nx : Int)
    (st : MachineState) : Prop :=
  st.pc = tA kNCell ∧ ∃ fr', At t P (cellS P s1 cell1 cell2 nx) fr' st.data ∧
    Loc (cellS P s1 cell1 cell2 nx) fr' ∧ MapN P sp fr' st.data ∧
    st.data.regs.r8.toBitVec = BitVec.ofInt 64 nx ∧
    st.data.regs.r11.toBitVec = BitVec.ofNat 64 (rlR P s1 cell1 cell2 nx).2 ∧
    NcInv P (cellS P s1 cell1 cell2 nx) ∧ (rlR P s1 cell1 cell2 nx).2 < P.n

/-- **`bmin = bmax`** (378 to 300). -/
theorem nc_cell_mash (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (d : MachineData) (cell1 cell2 : Nat) (nx : Int) (C B : Nat → Int) (bmin : Nat)
    (hF : Fx P) (ha : At t P { s with count := C, bucket := B } (ncFr fr cell1 nx) d)
    (hl : Loc s fr) (hN : MapN P sp (ncFr fr cell1 nx) d) (hI : NcInv P s)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx)
    (hC : ∀ i < P.n, I32 (C i)) (hB : ∀ i < P.n + 2, I32 (B i)) (hbn : bmin ≤ P.n + 1)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) :
    Eventually (step1 t3Prog.toExecutable) (CellPost t P sp (mS s C B bmin cell1) cell1 cell2 nx)
      ⟨d, tA kNMash⟩ := by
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
  refine nc_tail_all P _ _ d2 cell1 cell2 nx _ hm2 (hreg2.v .rsp (by simp) ha.rsp) hn hF.levlt
    (by omega) hc2 hnx hI.ptn hI.last ?_ hfix2.ptn hfix2.lev (hreg2.v .r8 (by simp) h8)
    (hreg2.v .r9 (by simp) h9) (hreg2.v .r14 (by simp) hN.r14) ?_
  · simp [ncFr, setF]
  intro d3 hro3 hdf3 hreg3 hm3 h83 h113
  have hrb := relink_bnd P.par s.ptn cell1 cell2 nx P.n P.n hnx hc2 (by omega)
    (cell2 + 1 - cell1) cell1 cell1 (upd C cell1 nx)
    (fun j hj => by simp only [upd]; split; exact hnx; exact hC j hj) (by omega)
  refine .done _ ⟨rfl, _, ⟨hreg3.v .rsp (by simp) (hreg2.v .rsp (by simp) ha.rsp),
    hdf3.trans (hdf2.trans ha.df), hro3.trans (hro2.trans ha.rom), hm3, hfix2⟩, ⟨?_, ?_, ?_⟩,
    RegK.mapN (RegK.trans (hreg2.mono (l' := [.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]) (by simp)) hreg3) (by simp)
      (hN.ncFr (by simp [setF])), h83, h113, ⟨hI.lab, hI.ptn, hI.last, hI.nc,
      ⟨hrb.1, hB, hI.scr.workperm, ?_⟩, mash_lt _ _⟩, hrb.2⟩
  · simp [setF, cellS, mS]
  · simp [setF, ncFr, cellS, mS]; exact hl.hint
  · simp [setF, ncFr, cellS, mS]; exact hl.maxpos
  · have := mash_lt s.longcode (bmin + cell1)
    simp only [cellS, mS]; omega

end Track3.Refine.Nc
