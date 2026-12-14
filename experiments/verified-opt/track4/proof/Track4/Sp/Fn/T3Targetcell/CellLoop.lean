import Track4.Sp.Fn.T3Targetcell.Cell

/-!
# The cell loop `.Lsc_C` (composition, agent SC)

`SegC'`: `SegC` with the loop invariant abstracted: any `I` that gives `CInv` and is kept by
`cellStep` (with `CellOk` at each counted cell). `SegC` is `SegC'` at `I = CInv P nnt`
(`segC_of'`). The composer uses `SegC'` with SM's `Inv n lab c` (`PureMain.Inv`), which
`cellStep` keeps (`count_sim`); the frozen `SegC`'s `hpres` quantifies over every `CInv`
state, which the pure side does not provide.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-- `cellStep`'s `(best, maxcnt)` stays in bounds. -/
theorem sc_cellStep_bm (P : TP) (nnt i : Nat) (mx : Int) (best : Nat) (s : St)
    (hok : CellOk P nnt s (s.w4 i).toNat) (h2 : nnt ≤ P.n) (hmx1 : -1 ≤ mx) (hmx2 : mx ≤ P.n)
    (hb : best < nnt) (hi : i < nnt) :
    -1 ≤ (cellStep P.par i (best, mx) s).1.2 ∧ (cellStep P.par i (best, mx) s).1.2 ≤ P.n ∧
      (cellStep P.par i (best, mx) s).1.1 < nnt := by
  by_cases hd : P.par.d (s.w4 i).toNat > (best, mx).2
  · rw [sc_cellStep_pos P.par i (best, mx) s hd]
    have hc := sc_kLoop_cnt P.par s.w1 (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).2 0 (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).1 0
    have h1 := hok.1
    split
    · rename_i h; dsimp only at h ⊢; refine ⟨by omega, by simp only [TP.par_d, TP.par_v] at *; omega, hi⟩
    · exact ⟨hmx1, hmx2, hb⟩
  · rw [sc_cellStep_neg P.par i (best, mx) s hd]; exact ⟨hmx1, hmx2, hb⟩

section
variable [WellFormedLayout t3sProg]

/-- **C** with an abstract invariant `I` (implies `CInv`, kept by `cellStep`). -/
def SegC' : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat) (I : St → Prop),
    Fx P → At t P s fr d → MapC P nnt i mx best d → I s → (∀ s', I s' → CInv P nnt s') →
    (∀ i' bm s', I s' → i' < nnt →
      CellOk P nnt s' (s'.w4 i').toNat ∧ I (cellStep P.par i' bm s').2) →
    i < nnt → -1 ≤ mx → mx ≤ P.n → best < nnt →
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kBest ∧
        At t P (cellLoop P.par nnt (nnt - i) i (best, mx) s).2 fr st.data ∧
        ∃ i', MapC P nnt i' (cellLoop P.par nnt (nnt - i) i (best, mx) s).1.2
          (cellLoop P.par nnt (nnt - i) i (best, mx) s).1.1 st.data)
      ⟨d, tA kC⟩

/-- **`SegC'` from `SegCell`**, by induction on the cells left. -/
theorem segC'_of (hCell : SegCell) : SegC' := by
  intro t P s fr d nnt i mx best I hfx hat hmap hI hIC hpres hi hmx1 hmx2 hb
  obtain ⟨k, hk⟩ : ∃ k, nnt - i = k := ⟨_, rfl⟩
  induction k generalizing s d i mx best with
  | zero => omega
  | succ k ih =>
    rw [hk]
    have hok := hpres i (best, mx) s hI hi
    have hci := hIC s hI
    refine eventually_trans _ _ _ _
      (hCell t P s fr d nnt i mx best hfx hat hmap hci hok.1 hi hmx1 hmx2 hb) ?_
    rintro ⟨d1, pc1⟩ (⟨hge, hpc, hat1, hm1⟩ | ⟨hlt, hat1, hm1, (⟨hi1, hpc⟩ | ⟨hi1, hpc⟩)⟩)
    · have e : cellLoop P.par nnt (k + 1) i (best, mx) s = ((best, mx), s) := by
        rw [cellLoop]; exact if_pos hge
      rw [e]
      exact .done _ ⟨hpc, hat1, i, hm1⟩
    · have e : cellLoop P.par nnt (k + 1) i (best, mx) s =
          cellLoop P.par nnt k (i + 1) (cellStep P.par i (best, mx) s).1
            (cellStep P.par i (best, mx) s).2 := by
        rw [cellLoop, if_neg (Int.not_le.2 hlt)]
      obtain rfl : pc1 = tA kC := hpc
      have hbm := sc_cellStep_bm P nnt i mx best s hok.1 (by have := hci.nnt2; omega) hmx1 hmx2
        hb hi
      rw [e]
      have := ih (cellStep P.par i (best, mx) s).2 d1 (i + 1) _ _ hat1 hm1 hok.2 hi1 hbm.1
        hbm.2.1 hbm.2.2 (by omega)
      rwa [show nnt - (i + 1) = k by omega] at this
    · obtain rfl : k = 0 := by omega
      have e : cellLoop P.par nnt (0 + 1) i (best, mx) s = cellStep P.par i (best, mx) s := by
        rw [cellLoop, if_neg (Int.not_le.2 hlt)]; rfl
      rw [e]
      exact .done _ ⟨hpc, hat1, i + 1, hm1⟩

/-- The frozen `SegC` from `SegC'` (`I = CInv P nnt`). -/
theorem segC_of' (hC : SegC') : SegC := by
  intro t P s fr d nnt i mx best hfx hat hmap hci hpres hi hmx1 hmx2 hb
  exact hC t P s fr d nnt i mx best (CInv P nnt) hfx hat hmap hci (fun _ h => h) hpres hi hmx1
    hmx2 hb

end

end Track3.SpTargetcell
