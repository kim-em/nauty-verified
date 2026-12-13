import Track4.Fn.T3Refine.NcCountBlocks

/-!
# `.Ln_split` and the pure bucket-window facts (K4)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The member loop's pure invariant: `int` ranges; after the first member the window
`[bmin, bmax]` inside the bucket, its cells in `[0, i - cell1]`. -/
structure NcMI (P : TP) (cell1 i : Nat) (cnt bk : Nat → Int) (bmin bmax : Nat) : Prop where
  hcnt : ∀ j < P.n, I32 (cnt j)
  hbk : ∀ j < P.n + 2, I32 (bk j)
  hwin : cell1 < i → bmin ≤ bmax ∧ bmax ≤ P.n + 1 ∧
    ∀ j, bmin ≤ j → j ≤ bmax → 0 ≤ bk j ∧ bk j ≤ ((i - cell1 : Nat) : Int)

theorem NcMI.first {P : TP} {cell1 : Nat} {cnt bk : Nat → Int} {bmin bmax c : Nat}
    (h : NcMI P cell1 cell1 cnt bk bmin bmax) (hc : c ≤ P.n + 1) (hn : P.n < 1073741824) :
    NcMI P cell1 (cell1 + 1) (upd cnt cell1 c) (upd bk c 1) c c := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun _ => ⟨Nat.le_refl _, hc, fun j h1 h2 => ?_⟩⟩
  · simp only [upd]; split
    · constructor <;> omega
    · exact h.hcnt j hj
  · simp only [upd]; split
    · constructor <;> omega
    · exact h.hbk j hj
  · have : j = c := by omega
    subst this; simp [upd]

theorem NcMI.step {P : TP} {cell1 i : Nat} {cnt bk : Nat → Int} {bmin bmax c : Nat}
    (h : NcMI P cell1 i cnt bk bmin bmax) (hci : cell1 < i) (hin : i < P.n) (hc : c ≤ P.n + 1)
    (hn : P.n < 1073741824) :
    let z := members.zeroUp (members.zeroDown bk bmin c) bmax c
    (0 ≤ z c ∧ z c ≤ P.n) ∧
    NcMI P cell1 (i + 1) (upd cnt i c) (upd z c (z c + 1)) (min bmin c) (max bmax c) := by
  intro z
  obtain ⟨hw1, hw2, hw3⟩ := h.hwin hci
  have hz : ∀ j, min bmin c ≤ j → j ≤ max bmax c → 0 ≤ z j ∧ z j ≤ ((i - cell1 : Nat) : Int) := by
    intro j h1 h2
    simp only [z, members.zeroUp, members.zeroDown]
    split
    · omega
    · split
      · omega
      · exact hw3 j (by omega) (by omega)
  have hzo : ∀ j, ¬ (min bmin c ≤ j ∧ j ≤ max bmax c) → z j = bk j := by
    intro j hj
    simp only [z, members.zeroUp, members.zeroDown]
    rw [if_neg (by omega), if_neg (by omega)]
  have hzc := hz c (Nat.min_le_right _ _) (Nat.le_max_right _ _)
  have hic : ((i - cell1 : Nat) : Int) ≤ P.n := by omega
  refine ⟨⟨hzc.1, by omega⟩, fun j hj => ?_, fun j hj => ?_, fun _ => ⟨by omega, by omega,
    fun j h1 h2 => ?_⟩⟩
  · simp only [upd]; split
    · constructor <;> omega
    · exact h.hcnt j hj
  · simp only [upd]; split
    · rename_i e; subst e; constructor <;> omega
    · by_cases hw : min bmin c ≤ j ∧ j ≤ max bmax c
      · have := hz j hw.1 hw.2; constructor <;> omega
      · rw [hzo j hw]; exact h.hbk j hj
  · simp only [upd]; split
    · rename_i e; subst e; constructor <;> omega
    · have := hz j h1 h2; constructor <;> omega

variable [WellFormedLayout t3Prog]
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem nc_split (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 : Nat) (nx : Int) (ha : At t P s fr d) (hc1 : cell1 < 2147483648) (hnx : I32 nx)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 nx) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNElem ∧
      At t P s (ncFr fr cell1 nx) st.data ∧ st.data.regs.rdi.toBitVec = P.pB ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r9 = d.regs.r9 ∧ st.data.regs.r10 = d.regs.r10 ∧
      st.data.regs.r11 = d.regs.r11 ∧ st.data.regs.r12 = d.regs.r12 ∧ st.data.regs.r13 = d.regs.r13 ∧
      st.data.regs.r14 = d.regs.r14 ∧ st.data.regs.r15 = d.regs.r15 ∧ st.data.regs.rbx = d.regs.rbx ∧
      st.data.regs.rbp = d.regs.rbp)
      ⟨d, tA kNSplit⟩ := by
  have h1 := fr_load ha.mem SF.cell1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp; exact slot_eq ha.rsp SF.cell1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h8, toInt_ofNat64 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load (fr_store' ha.mem ha.rsp .cell1 (k := 104) rfl _) .next) ?_
    tsimp; exact slot_eq ha.rsp .next rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [h10, BitVec.toInt_ofInt, show nx.bmod (2 ^ 64) = nx by rw [Int.bmod_def]; obtain ⟨h1, h2⟩ := hnx; split <;> omega]
  have hm := fr_store' (fr_store' ha.mem ha.rsp .cell1 (k := 104) rfl (cell1 : Int)) ha.rsp .next (k := 112) rfl nx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .bucket) ?_
    tsimp; exact slot_eq ha.rsp .bucket rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm, (ha.fix.set .cell1 rfl _).set .next rfl _⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  simp [nc_ofInt8, setF, ha.fix.bucket]

end Track3.Refine
