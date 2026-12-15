import Track4.Fn.T3Refine.RcntLoop

/-!
# `t3_rcnt`: a count block is its count, then the `count[i]` store

A count block of loop `v` at `k` (`k ∈ rcK v`, the first, eq and mm copies) computes
`rax = vcount … lab[i]` by the store at `k + rcB v - 1` (`RcCnt`, proved per loop in
`RcntPair` / `RcntWin` / `RcntWg`); `rc_store` is that store (`movl %eax, (%r14,%r8,4)`), once for
the fifteen copies; `rc_member` turns `RcCnt` into `RcLoop`'s `RcMem`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem NcKeepW.at' {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepW d d') (ha : At t P s fr d) : At t P s fr d' :=
  ha.ncCongr h.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1

theorem NcKeepW.mapN' {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d d' : MachineData}
    (h : NcKeepW d d') (hN : MapN P sp ws fr d) : MapN P sp ws fr d' :=
  hN.ncCongr h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1

section
variable [WellFormedLayout t3rcntProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `count[i]` store** of every count block (directive `q`). -/
theorem rc_store (q : Nat) (hq : q = 9 ∨ q = 25 ∨ q = 43 ∨ q = 69 ∨ q = 85 ∨ q = 103 ∨ q = 127 ∨
      q = 147 ∨ q = 169 ∨ q = 197 ∨ q = 221 ∨ q = 247 ∨ q = 303 ∨ q = 355 ∨ q = 409)
    (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (i c : Nat)
    (ha : At t P s fr d) (hF : Fx P) (hi : i < P.n) (hc : c < 2 ^ 31)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (q + 1) ∧
      At t P { s with count := upd s.count i (c : Int) } fr st.data ∧
      st.data.regs = d.regs ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, cA q⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  have hm1 := count_store ha.mem hi c
  obtain ⟨F2, hF2⟩ := count_load ha.mem hi
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp; rw [h14, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    tsimp
    rw [h14, h8, hax, idx_addrK 4 i (by omega), ← cellAddr, nc_low32n (by omega)]
    exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm1, ha.fix⟩, rfl, rfl, rfl⟩

/-- Loop `v`'s three count blocks: `rax = vcount … x` (`x = lab[i]`) at the store, `Q` kept. -/
def RcCnt (v : Nat) (t : MachineData) (P : TP) (sp : Spl) (Q : MachineData → Prop) : Prop :=
  ∀ k, (k = rcF v ∨ k = rcE v + 1 ∨ k = rcM v + 1) →
  ∀ (s : St) (fr : SF → Int) (d : MachineData) (i x : Nat),
    At t P s fr d → MapN P sp s.ws fr d → Q d → i < P.n → x < P.n → s.lab i = x →
    d.regs.r8.toBitVec = BitVec.ofNat 64 i →
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (k + rcB v - 1) ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 (vcount P.par s.ws sp x) ∧
      NcKeepW d st.data ∧ Q st.data)
      ⟨d, cA k⟩

theorem rc_storeIdx {v : Nat} (hv : v < 5) {k : Nat} (hk : k = rcF v ∨ k = rcE v + 1 ∨ k = rcM v + 1) :
    let q := k + rcB v - 1
    q = 9 ∨ q = 25 ∨ q = 43 ∨ q = 69 ∨ q = 85 ∨ q = 103 ∨ q = 127 ∨
      q = 147 ∨ q = 169 ∨ q = 197 ∨ q = 221 ∨ q = 247 ∨ q = 303 ∨ q = 355 ∨ q = 409 := by
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> decide

/-- **`RcCnt` gives `RcMem`**: the block, the store, the invariant's step (`NcCI.step`). -/
theorem rc_member (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (sp : Spl) (s0 : St)
    (fr : SF → Int) (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n)
    (Q : MachineData → Prop) (hQ : ∀ d d' : MachineData, Q d → d'.regs = d.regs → Q d')
    (hcnt : RcCnt v t P sp Q) :
    RcMem v t P sp s0 fr cell1 cell2 r Q := by
  intro k hk i cnt bminI bmaxI d hi hCI ha hN hq h8
  have hnl : P.n < 1073741824 := hF.nlt
  obtain ⟨hc, hCI'⟩ := hCI.step hi hnl
  have hin : i < P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hin
  have hlv : s0.lab i = (((s0.lab i).toNat : Nat) : Int) := by omega
  refine eventually_trans _ _ _ _ (hcnt k hk { s0 with count := cnt } fr d i (s0.lab i).toNat ha hN hq
    hin (by omega) hlv h8) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hax1, hk1, hq1⟩
  simp only at hpc1 hax1 hk1 hq1
  subst hpc1
  refine eventually_weaken _ _ _ _ ?_ (rc_store _ (rc_storeIdx hv hk) t P _ fr d1 i _ (hk1.at' ha) hF hin
    (by omega) (by rw [hk1.2.1]; exact h8) (by rw [hk1.2.2.2.2.2.2.2.1]; exact hN.r14) hax1)
  rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, hr2, hrom2, hdf2⟩
  simp only at hpc2 ha2 hr2 hrom2 hdf2
  have e : k + rcB v - 1 + 1 = k + rcB v := by
    rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [rcB] <;> omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hk1
  refine ⟨by rw [hpc2, e], _, hc, by rw [hr2]; exact hax1, hCI', ha2, by rw [hr2, a2], by rw [hr2, a4],
    by rw [hr2, a5], ⟨by rw [hr2, a1], by rw [hr2, a3], by rw [hr2, a6], by rw [hr2, a7], by rw [hr2, a8],
    by rw [hr2, a9], by rw [hr2, a10], by rw [hr2, a11], by rw [hrom2, a13], by rw [hdf2, a14]⟩,
    hQ _ _ hq1 hr2⟩

end

end Track3.Refine
