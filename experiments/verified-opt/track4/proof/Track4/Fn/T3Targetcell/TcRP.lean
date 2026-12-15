import Track4.Fn.T3Targetcell.TcRPA

/-!
# `TSegP`: `t3_tcR`'s P loop (KB; ported from the it10 `SegP`)

`kbp_iter` (one pass: `kbp_body1`, `kbp_body2`), `kbp_loop` (induction on `pairRow`'s fuel, with the
bucket bound `0 ≤ bucket[v] ≤ v2` for the cells `v1 ≤ v < v2` not yet bumped), `segP_ok`.
-/

namespace Track3.Targetcell
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3tcRProg]
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem kb_pairRow_stop (P : Par) (wp : Nat → Int) (nnt a b v2 : Nat) :
    ∀ (k v1 : Nat) (bk : Nat → Int) (c2 : Int), ¬ v1 < v2 →
      pairRow P wp nnt a b v2 k v1 bk c2 = (bk, c2)
  | 0, _, _, _, _ => rfl
  | k + 1, v1, bk, c2, h => by simp only [pairRow, if_neg h]

theorem kbPd_eq (P : TP) (r a b : Nat) :
    ((kbPd P r a b : Nat) : Int) = if adj P.par r a != adj P.par r b then 1 else 0 := by
  unfold kbPd; split <;> rfl

theorem kbPd_le (P : TP) (r a b : Nat) : kbPd P r a b ≤ 1 := by
  unfold kbPd; split <;> decide

/-- **P** in `t3_tcR` (head `.Ltr_P`, bottom-tested, `rcx` v1, `rdx` c2): the two-position row,
by `jmp .Ltc_R_store` to `rXP` with `rdx` = the row's count (the old `SegP`). -/
def TSegP : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (k nnt a b v2 v1 : Nat) (c2 : Int) (bk' : Nat → Int) (c2' : Int),
    Fx P → At t P s fr d → FrNnt P fr nnt → MapP P nnt a b v2 v1 c2 d → RInv P nnt v2 s →
    v1 < v2 → v2 < nnt → a < P.n → b < P.n → 0 ≤ c2 → c2 ≤ v1 → v2 - v1 ≤ k →
    pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2 = (bk', c2') →
    Eventually (step1 t3tcRProg.toExecutable)
      (fun st => st.pc = rXP ∧ At t P { s with bucket := bk' } fr st.data ∧
        MapR P v2 st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofInt 64 c2')
      ⟨d, rA rP⟩

/-- One pass of the P loop. -/
theorem kbp_iter (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (nnt a b v2 v1 : Nat) (c2 : Int)
    (hF : Fx P) (ha : At t P s fr d) (hm : MapP P nnt a b v2 v1 c2 d)
    (hv1 : v1 < v2) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n)
    (hw : 0 ≤ s.workperm (nnt + v1) ∧ s.workperm (nnt + v1) < P.n)
    (hbk : 0 ≤ s.bucket v1 ∧ s.bucket v1 ≤ v2) :
    Eventually (step1 t3tcRProg.toExecutable)
      (fun q => (v1 + 1 < v2 ∧ q.pc = rA rP ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapP P nnt a b v2 (v1 + 1) (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) q.data) ∨
        (v2 = v1 + 1 ∧ q.pc = rXP ∧
          At t P { s with bucket := (upd s.bucket v1
            (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b)) } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b)))
      ⟨d, rA rP⟩ := by
  refine eventually_trans _ _ _ _ (kbp_body1 t P s fr d nnt a b v2 v1 c2 hF ha hm hv1 hv2 hnn han hbn hw hbk) ?_
  rintro ⟨qd, qpc⟩ ⟨hpc, hA, hM, hax⟩
  simp only at hpc
  subst hpc
  exact kbp_body2 t P s fr qd nnt a b v2 v1 c2 _ hF hA hM hax (kbPd_le _ _ _ _) hv1 hv2 hnn hbk

/-- The P loop, by induction on the fuel. -/
theorem kbp_loop (t : MachineData) (P : TP) (fr : SF → Int) (nnt a b v2 : Nat)
    (hF : Fx P) (hv2 : v2 < nnt) (hnn : 2 * nnt ≤ P.n) (han : a < P.n) (hbn : b < P.n) :
    ∀ (k v1 : Nat) (s : St) (c2 : Int) (d : MachineData),
      At t P s fr d → MapP P nnt a b v2 v1 c2 d → v1 < v2 → v2 - v1 ≤ k →
      (∀ v, v1 ≤ v → v < v2 → 0 ≤ s.bucket v ∧ s.bucket v ≤ v2) →
      (∀ v < v2, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n) →
      Eventually (step1 t3tcRProg.toExecutable)
        (fun q => q.pc = rXP ∧
          At t P { s with bucket := (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).1 } fr q.data ∧
          MapR P v2 q.data ∧ q.data.regs.rdx.toBitVec =
            BitVec.ofInt 64 (pairRow P.par s.workperm nnt a b v2 k v1 s.bucket c2).2)
        ⟨d, rA rP⟩ := by
  intro k
  induction k with
  | zero => intro v1 s c2 d _ _ h1 h2; omega
  | succ k ih =>
    intro v1 s c2 d ha hm hv1 hk hbk hw
    have e : pairRow P.par s.workperm nnt a b v2 (k + 1) v1 s.bucket c2 =
        pairRow P.par s.workperm nnt a b v2 k (v1 + 1)
          (upd s.bucket v1 (s.bucket v1 + kbPd P (s.workperm (nnt + v1)).toNat a b))
          (c2 + kbPd P (s.workperm (nnt + v1)).toNat a b) := by
      simp only [pairRow, if_pos hv1, kbPd_eq]
    rw [e]
    refine eventually_trans _ _ _ _ (kbp_iter t P s fr d nnt a b v2 v1 c2 hF ha hm hv1 hv2 hnn han hbn
      (hw v1 hv1) (hbk v1 (Nat.le_refl _) hv1)) ?_
    rintro ⟨qd, qpc⟩ (⟨hc, hpc, hA, hM⟩ | ⟨hc, hpc, hA, hR, hdx⟩)
    · simp only at hpc
      subst hpc
      exact ih (v1 + 1) _ _ qd hA hM hc (by omega)
        (fun v h1 h2 => by
          simp only [upd, if_neg (show v ≠ v1 by omega)]; exact hbk v (by omega) h2)
        hw
    · rw [kb_pairRow_stop _ _ _ _ _ _ k (v1 + 1) _ _ (by omega)]
      exact .done _ ⟨hpc, hA, hR, hdx⟩

/-- The cached first vertices `workperm[nnt + v]` (`v < nnt`) are vertices. -/
theorem kb_rinv_wp2 {P : TP} {nnt v2 : Nat} {s : St} (hF : Fx P) (hI : RInv P nnt v2 s) :
    ∀ v < nnt, 0 ≤ s.workperm (nnt + v) ∧ s.workperm (nnt + v) < P.n := by
  intro v hv
  have h1 := hI.wpS v hv
  rw [hI.wpC v hv]
  have hlt : (s.workperm v).toNat < P.n := by
    have : s.workperm v < (P.n : Int) := by omega
    exact (Int.toNat_lt h1.1).mpr this
  exact hF.lab _ hlt

/-- **P** (`TSegP`). -/
theorem tsegP_ok : TSegP := by
  intro t P s fr d k nnt a b v2 v1 c2 bk' c2' hF ha _ hm hI hv1 hv2 han hbn _ _ hk hpr
  have h := kbp_loop t P fr nnt a b v2 hF hv2 hI.nnt2 han hbn k v1 s c2 d ha hm hv1 hk
    (fun v _ h2 => hI.bk v (by omega)) (fun v hv => kb_rinv_wp2 hF hI v (by omega))
  rw [hpr] at h
  exact h

end Track3.Targetcell
