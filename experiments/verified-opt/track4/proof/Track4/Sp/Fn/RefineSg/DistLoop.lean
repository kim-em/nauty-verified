import Track4.Sp.Fn.RefineSg.DistH
import Track4.Sp.Fn.RefineSg.DistX

/-!
# `refine_sg`'s distance split: the cell loop in the process

`dl_loop`: from the head (226) with `DistanceState level s0 s first`, by induction on
`n - first`; singletons by `dh_229`, nontrivial cells by `CellSeg`; at `first = n` the state is
`Refinement.distance level s0` and `dx_317` leaves to the head (335) or the finish (692).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt splitCounts DistanceState)
open NautyVerified.Proofs.Sparse.Refine (distStep)
open NautyVerified.Spec.SortC (iterF)

theorem dl_stop {n level : Nat} {s : RefineSt n} {first : Nat} (h : n ≤ first) :
    ∀ F, iterF (distStep level) F (s, first) = (s, first)
  | 0 => rfl
  | F + 1 => by simp only [iterF, distStep, show first ≥ n from h, ite_true]

/-- A singleton cell: `cellend[first] = first`. -/
theorem dl_single {n level : Nat} {before s : RefineSt n} {first : Nat}
    (hds : DistanceState level before s first) (hf : first < n) (hp : s.ptn[first]! ≤ level) :
    s.cellend[first]! = first := by
  have hc1 := (hds.cell hf).1
  rcases Nat.lt_or_ge (s.cellend[first]! + 1 - first) 2 with h | h
  · have := (hds.cell hf).2.1; omega
  · exact absurd hp (Nat.not_le.2 (hc1.2.2.1 first (Nat.le_refl _) (by omega)))

/-- A nontrivial cell: `first < cellend[first]`. -/
theorem dl_cell {n level : Nat} {before s : RefineSt n} {first : Nat}
    (hds : DistanceState level before s first) (hf : first < n) (hp : level < s.ptn[first]!) :
    first < s.cellend[first]! := by
  have hc1 := (hds.cell hf).1
  rcases Nat.lt_or_ge first s.cellend[first]! with h | h
  · exact h
  · exfalso
    have : s.cellend[first]! = first := by have := (hds.cell hf).2.1; omega
    have hend := hc1.2.2.2
    rw [this, Nat.add_sub_cancel_left, Nat.add_sub_cancel] at hend
    omega

/-- The loop's continuation at `v1 = n`. -/
def DOut (t : MachineData) (P : RP) (s0 : RefineSt P.n) (os : OS) (Q : Proc → Prop) : Prop :=
  ∀ V m, DM t P (Hex.GraphIso.Nauty.Sparse.Refinement.distance P.level s0) V m →
    DistanceState P.level s0 (Hex.GraphIso.Nauty.Sparse.Refinement.distance P.level s0) P.n →
    RomInv sparseImage.romMem sparseBit 512 m →
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 317⟩, os, none⟩

/-- The loop's model invariant at `first`. -/
def DInv (P : RP) (s0 s : RefineSt P.n) (first : Nat) : Prop :=
  DistanceState P.level s0 s first ∧ ∃ F, P.n ≤ F + first ∧
    Hex.GraphIso.Nauty.Sparse.Refinement.distance P.level s0 =
      (iterF (distStep P.level) F (s, first)).1

/-- **One turn from `L40adf0` (229)**, `first < n`, given the loop from every later head. -/
theorem dl_body (hC : CellSeg) (hSI : SortindirectSpec) {t : MachineData} {P : RP}
    {s0 : RefineSt P.n} {os : OS} {Q : Proc → Prop} (hF : Fixed t P) (hv0 : s0.Valid P.level)
    (hd0 : ∀ v, v < P.n → s0.hits[v]! ≤ P.n) (first : Nat) (s : RefineSt P.n) (V : BV)
    (m : MachineData) (hlt : first < P.n) (hI : DInv P s0 s first) (hL : LH t P s first V m)
    (hrom : RomInv sparseImage.romMem sparseBit 512 m)
    (ih : ∀ first' s' V' m', first < first' → DInv P s0 s' first' → LH t P s' first' V' m' →
      RomInv sparseImage.romMem sparseBit 512 m' →
      Eventually (Proc.step sparseImage) Q ⟨⟨m', sA 226⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 229⟩, os, none⟩ := by
  obtain ⟨hds, F, hFn, hr⟩ := hI
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  refine pro_lift (xfer (fun A m' => ∃ V',
      (m'.pc = A 226 ∧ s.ptn[first]! ≤ P.level ∧ LH t P s (first + 1) V' m'.data) ∨
      (m'.pc = A 238 ∧ C238 t P s first V' m'.data)) 229 (by omega) m
    fun {_} _ => dh_229 t P s first V m hF hL hlt) hrom ?_
  rintro ⟨m2, pc2⟩ ⟨V2, ⟨hpc2, hp, hL2⟩ | ⟨hpc2, hc⟩⟩ hrom2
  · obtain rfl : pc2 = _ := hpc2
    have he := dl_single hds hlt hp
    refine ih (first + 1) s V2 m2 (by omega) ⟨hds.singleton hlt he, F', by omega, ?_⟩ hL2 hrom2
    rw [hr]
    simp only [iterF, distStep, show ¬ first ≥ P.n by omega, ite_false, he, Nat.lt_irrefl]
  · obtain rfl : pc2 = _ := hpc2
    have hlt' := dl_cell hds hlt hc.pf
    have hce := (hds.cell hlt).2.2
    refine hC hSI t P s0 s first V2 m2 os Q hF hc hds hv0 hd0 fun V3 m3 hD3 h13 => ?_
    refine ih (s.cellend[first]! + 1) (splitCounts P.level first true s) V3 m3 (by omega)
      ⟨hds.counts hv0 hd0 hlt, F', by omega, ?_⟩ ⟨hD3, h13, by omega⟩ hD3.at_.mach.rom
    rw [hr]
    simp only [iterF, distStep, show ¬ first ≥ P.n by omega, ite_false, hlt', ite_true]

/-- **The cell loop** from its head (226), by induction on `n - first`. -/
theorem dl_loop (hC : CellSeg) (hSI : SortindirectSpec) {t : MachineData} {P : RP}
    {s0 : RefineSt P.n} {os : OS} {Q : Proc → Prop} (hF : Fixed t P) (hv0 : s0.Valid P.level)
    (hd0 : ∀ v, v < P.n → s0.hits[v]! ≤ P.n) (kOut : DOut t P s0 os Q) :
    ∀ (k first : Nat) (s : RefineSt P.n) (V : BV) (m : MachineData), P.n - first ≤ k →
      DInv P s0 s first → LH t P s first V m → RomInv sparseImage.romMem sparseBit 512 m →
      Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 226⟩, os, none⟩ := by
  intro k
  induction k with
  | zero =>
    intro first s V m hk hI hL hrom
    refine pro_lift (xfer (fun A m' => LH t P s first V m'.data ∧
        ((m'.pc = A 229 ∧ first < P.n) ∨ (m'.pc = A 317 ∧ first = P.n))) 226 (by omega) m
      fun {_} _ => dh_226 t P s first V m hF hL) hrom ?_
    rintro ⟨m1, pc⟩ ⟨hL1, ⟨-, hlt⟩ | ⟨hpc, he⟩⟩ hrom1
    · omega
    · obtain rfl : pc = _ := hpc
      subst he
      obtain ⟨hds, F, -, hr⟩ := hI
      rw [dl_stop (Nat.le_refl _)] at hr
      simp only at hr
      rw [← hr] at hL1 hds
      exact kOut V m1 hL1.dm hds hrom1
  | succ k ih =>
    intro first s V m hk hI hL hrom
    refine pro_lift (xfer (fun A m' => LH t P s first V m'.data ∧
        ((m'.pc = A 229 ∧ first < P.n) ∨ (m'.pc = A 317 ∧ first = P.n))) 226 (by omega) m
      fun {_} _ => dh_226 t P s first V m hF hL) hrom ?_
    rintro ⟨m1, pc⟩ ⟨hL1, ⟨hpc, hlt⟩ | ⟨hpc, he⟩⟩ hrom1
    · obtain rfl : pc = _ := hpc
      exact dl_body hC hSI hF hv0 hd0 first s V m1 hlt hI hL1 hrom1
        fun first' s' V' m' h1 hI' hL' hrom' => ih first' s' V' m' (by omega) hI' hL' hrom'
    · obtain rfl : pc = _ := hpc
      subst he
      obtain ⟨hds, F, -, hr⟩ := hI
      rw [dl_stop (Nat.le_refl _)] at hr
      simp only at hr
      rw [← hr] at hL1 hds
      exact kOut V m1 hL1.dm hds hrom1

/-- **The distance split's entry** (196-223, `distvals` at 211): `DELELEMENT(active, ACTIVE[0])`,
`HITS = distvals(g, lab[ACTIVE[0]])`, `nactive = 0`, to `L40adf0` (229) with `v1 = 0`. -/
def EntrySeg : Prop :=
  DistvalsSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) (os : OS)
    (Q : Proc → Prop),
    Fixed t P → DistIn t P st V s →
    (∀ V' m, LH t P (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st) 0 V' m →
      Eventually (Proc.step sparseImage) Q ⟨⟨m, sA 229⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, sA 196⟩, os, none⟩

/-- **`SegDist`** from the entry and the cell split. -/
theorem segDist_of (hE : EntrySeg) (hC : CellSeg) : SegDist DistvalsSpec SortindirectSpec := by
  intro hDV hSI t P st V s os Q hF hD r kH kF
  have hn0 := hF.nm.n0
  let s0 := Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st
  have hq0 : 0 < st.queue.size := by rw [hD.q1]; omega
  have hlq : st.lab[st.queue[0]!]! < P.n :=
    Hex.GraphIso.Nauty.Sparse.perm_bound hD.sti.valid.lab (pk_queue_lt hD.sti hq0)
  have hv0 : s0.Valid P.level := hD.sti.valid.distance_start P.G hD.q1
  have hd0 : ∀ v, v < P.n → s0.hits[v]! ≤ P.n := fun v hv =>
    (Hex.GraphIso.Nauty.Sparse.distvals_correct P.G ⟨st.lab[st.queue[0]!]!, hlq⟩).bound ⟨v, hv⟩
  have hb0 := hD.sti.budget
  refine hE hDV t P st V s os Q hF hD fun V' m hL => ?_
  have kOut : DOut t P s0 os Q := by
    intro V2 m2 hD2 hds hrom2
    have hsti : StI P (Hex.GraphIso.Nauty.Sparse.Refinement.distance P.level s0) :=
      ⟨hds.valid, dist_budget hds.step hb0, hD2.lc, dist_qle hds.valid⟩
    refine pro_lift (xfer (BotOut t P _) 317 (by omega) m2
      fun {_} _ => dx_317 t P _ V2 m2 hF hD2 hsti) hrom2 ?_
    rintro ⟨m3, pc⟩ (⟨hpc, hq, V3, hH⟩ | ⟨hpc, hq, V3, hFE⟩) _
    · obtain rfl : pc = _ := hpc
      exact kH V3 m3 hq hH
    · obtain rfl : pc = _ := hpc
      exact kF V3 m3 hq hFE
  refine dl_body hC hSI hF hv0 hd0 0 s0 V' m hn0 ⟨DistanceState.initial hv0, P.n, by omega,
    NautyVerified.Proofs.Sparse.Refine.distance_eq P.level s0⟩ hL hL.dm.at_.mach.rom
    fun first' s' V2 m2 _ hI hL2 hrom2 =>
      dl_loop hC hSI hF hv0 hd0 kOut (P.n - first') first' s' V2 m2 (Nat.le_refl _) hI hL2 hrom2

end Track4.Sp.Fn.RefineSg
