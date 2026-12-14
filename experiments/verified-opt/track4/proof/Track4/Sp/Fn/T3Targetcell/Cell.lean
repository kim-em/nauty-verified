import Track4.Sp.Fn.T3Targetcell.SegTail
import Track4.Sp.Fn.T3Targetcell.SegFirst

/-!
# One cell of `.Lsc_C` (composition, agent SC)

`segCell_of`: `SegCell` from the nine segments of one cell (`SegChead`, `SegN0`, `SegFirst'`,
`SegN`, `SegFlush`, `SegK0`, `SegK`, `SegCmp'`, `SegCnext'`), with the model's `cellStep`
unfolded by `sc_cellStep_pos`/`sc_cellStep_neg` and `hitPhase` by `sc_hitPhase_none`/`_some`.
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

/-! ## The model, one cell -/

theorem sc_n0Loop_spec (P : Par) (w2 : Nat → Int) : ∀ (tl ep : Nat) (c : Int) (t' ep' : Nat),
    n0Loop P w2 tl ep = some (c, t', ep') →
    t' + 1 ≤ tl ∧ ep' + t' = ep + tl ∧ c ≠ (P.n : Int) ∧
      ∃ j, ep ≤ j ∧ j < ep + tl ∧ c = w2 (P.e j).toNat
  | 0, _, _, _, _, h => by simp [n0Loop] at h
  | tl + 1, ep, c, t', ep', h => by
    rw [n0Loop] at h
    by_cases hc : w2 (P.e ep).toNat ≠ (P.n : Int)
    · rw [if_pos hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by omega, by omega, hc, ep, by omega, by omega, rfl⟩
    · rw [if_neg hc] at h
      obtain ⟨a, b, c1, j, j1, j2, j3⟩ := sc_n0Loop_spec P w2 tl (ep + 1) c t' ep' h
      exact ⟨by omega, by omega, c1, j, by omega, by omega, j3⟩

theorem sc_kLoop_cnt (P : Par) (w1 : Nat → Int) : ∀ (k h : Nat) (w3 : Nat → Int) (cnt : Nat),
    (kLoop P w1 k h (w3, cnt)).2 ≤ cnt + k
  | 0, _, _, _ => by simp [kLoop]
  | k + 1, h, w3, cnt => by
    rw [kLoop]
    have := sc_kLoop_cnt P w1 k (h + 1) (upd w3 (w3 (P.n / 2 + h)).toNat 0)
      (if w3 (w3 (P.n / 2 + h)).toNat < w1 (P.n / 2 + (w3 (P.n / 2 + h)).toNat) then cnt + 1
        else cnt)
    refine Nat.le_trans this ?_
    split <;> omega

theorem sc_cellStep_neg (P : Par) (i : Nat) (bm : Nat × Int) (s : St)
    (hd : ¬ P.d (s.w4 i).toNat > bm.2) : cellStep P i bm s = (bm, s) := by
  unfold cellStep; dsimp only; rw [if_neg hd]

theorem sc_cellStep_pos (P : Par) (i : Nat) (bm : Nat × Int) (s : St)
    (hd : P.d (s.w4 i).toNat > bm.2) : cellStep P i bm s =
      (if ((kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat (P.v (s.w4 i).toNat)).2 0
          ((hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat (P.v (s.w4 i).toNat)).1, 0)).2 : Int) >
          bm.2 then
        (i, ((kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat (P.v (s.w4 i).toNat)).2
          0 ((hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat (P.v (s.w4 i).toNat)).1, 0)).2 : Int))
        else bm,
       { s with w3 := (kLoop P s.w1 (hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat
          (P.v (s.w4 i).toNat)).2 0 ((hitPhase P s.w2 s.w3 (P.d (s.w4 i).toNat).toNat
          (P.v (s.w4 i).toNat)).1, 0)).1 }) := by
  unfold cellStep; dsimp only; rw [if_pos hd]
  split <;> rfl

theorem sc_hitPhase_none (P : Par) (w2 w3 : Nat → Int) (t ep : Nat)
    (h : n0Loop P w2 t ep = none) : hitPhase P w2 w3 t ep = (w3, 0) := by
  unfold hitPhase; rw [h]

theorem sc_hitPhase_some (P : Par) (w2 w3 : Nat → Int) (t ep : Nat) (c : Int) (t' ep' : Nat)
    (h : n0Loop P w2 t ep = some (c, t', ep')) : hitPhase P w2 w3 t ep =
      (upd (nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).1
        (nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).2.2.1.toNat
        (i32 ((nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).1
          (nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).2.2.1.toNat +
          ((nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).2.2.2 : Int))),
       (nLoop P w2 t' ep' (upd w3 (P.n / 2) c) 1 c 1).2.1) := by
  unfold hitPhase; rw [h]

theorem sc_i32_bounds (v : Int) : -2147483648 ≤ i32 v ∧ i32 v < 2147483648 := by
  unfold i32
  have h1 := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 := BitVec.toInt_lt (x := BitVec.ofInt 32 v)
  simp only [Nat.reduceSub, Nat.reducePow] at h1 h2
  omega

theorem sc_hitsI_upd {nnt : Nat} {w3 : Nat → Int} (h : HitsI nnt w3) (k : Nat) (v : Int) :
    HitsI nnt (upd w3 k (i32 v)) := fun c hc => by
  unfold upd
  split
  · exact sc_i32_bounds v
  · exact h c hc

/-! ## The machine, one cell -/

section
variable [WellFormedLayout t3sProg]

/-- `.Lsc_K0` and `.Lsc_K`: the stack pass from `kK0` (`rbx` hc), to `.Lsc_cmp`. -/
theorem sc_count (hK0 : SegK0) (hK : SegK) (t : MachineData) (P : TP) (s : St) (fr : Nat → Int)
    (d : MachineData) (nnt i : Nat) (mx : Int) (best hc : Nat) (W : Nat → Int)
    (hfx : Fx P) (hat : At t P { s with w3 := W } fr d) (hmap : MapC P nnt i mx best d)
    (hrbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 hc) (hhc : hc ≤ nnt) (h2 : 2 * nnt ≤ P.n)
    (hsz : ∀ c < nnt, 0 ≤ s.w1 (P.n / 2 + c) ∧ s.w1 (P.n / 2 + c) ≤ P.n)
    (hst : ∀ x < hc, 0 ≤ W (P.n / 2 + x) ∧ W (P.n / 2 + x) < nnt) (hhits : HitsI nnt W) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kCmp ∧
        At t P { s with w3 := (kLoop P.par s.w1 hc 0 (W, 0)).1 } fr st.data ∧
        MapC P nnt i mx best st.data ∧
        st.data.regs.rbp.toBitVec = BitVec.ofNat 64 (kLoop P.par s.w1 hc 0 (W, 0)).2)
      ⟨d, tA kK0⟩ := by
  refine eventually_trans _ _ _ _ (hK0 t P _ fr d nnt i mx best hc hfx hat hmap hrbx hhc h2) ?_
  rintro ⟨d1, pc1⟩ ⟨hat1, (⟨rfl, hpc, hmap1, hrbp⟩ | ⟨hne, hpc, hmapk⟩)⟩
  · exact .done _ ⟨hpc, hat1, hmap1, hrbp⟩
  · obtain rfl : pc1 = tA kK := hpc
    exact hK t P { s with w3 := W } fr d1 nnt i mx best 0 hc 0 hfx hat1 hmapk h2 hsz
      ⟨hhc, hst, hhits⟩ (by omega) (Nat.le_refl _)

/-- The hit pass from `.Lsc_N0` (N0, first, N, flush), to `.Lsc_K0` with `rbx` hc. -/
theorem sc_hit (hN0 : SegN0) (hFi : SegFirst') (hN : SegN) (hFl : SegFlush) (t : MachineData)
    (P : TP) (s : St) (fr : Nat → Int) (d : MachineData) (nnt i : Nat) (mx : Int)
    (best ep tl : Nat) (hfx : Fx P) (hat : At t P s fr d) (hmap : MapN0 P nnt i mx best ep tl d)
    (hci : CInv P nnt s) (htl : 0 < tl) (hep : ep + tl ≤ P.nde) (htl2 : tl < 2147483648)
    (hhc : (hitPhase P.par s.w2 s.w3 tl ep).2 ≤ nnt) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => st.pc = tA kK0 ∧
        At t P { s with w3 := (hitPhase P.par s.w2 s.w3 tl ep).1 } fr st.data ∧
        MapC P nnt i mx best st.data ∧
        st.data.regs.rbx.toBitVec = BitVec.ofNat 64 (hitPhase P.par s.w2 s.w3 tl ep).2 ∧
        HitsI nnt (hitPhase P.par s.w2 s.w3 tl ep).1)
      ⟨d, tA kN0⟩ := by
  have h2 := hci.nnt2
  refine eventually_trans _ _ _ _ (hN0 t P s fr d nnt i mx best ep tl hfx hat hmap hci htl hep) ?_
  rintro ⟨d1, pc1⟩ ⟨hat1, (⟨hnone, hpc, hmap1, hrbx⟩ | ⟨c, t', ep', hsome, hpc, hmap1, hrax⟩)⟩
  · rw [sc_hitPhase_none _ _ _ _ _ hnone]
    exact .done _ ⟨hpc, hat1, hmap1, hrbx, fun c hc => by
      have := hci.hits c hc; show -2147483648 ≤ s.w3 c ∧ s.w3 c < 2147483648; omega⟩
  obtain rfl : pc1 = tA kFirst := hpc
  obtain ⟨hlt, hsum, hcn, j, hj1, hj2, hcj⟩ := sc_n0Loop_spec _ _ _ _ _ _ _ hsome
  have hev := hfx.ev j (by omega)
  have hc0 : 0 ≤ c ∧ c < nnt := by
    have hcell := hci.cell (P.ev j).toNat (by omega)
    simp only [TP.par_e, TP.par_n] at hcj hcn
    rw [← hcj] at hcell
    rcases hcell with h | h
    · exact absurd h hcn
    · exact h
  rw [sc_hitPhase_some _ _ _ _ _ _ _ _ hsome] at hhc ⊢
  refine eventually_trans _ _ _ _
    (hFi t P s fr d1 nnt i mx best ep' t' c hfx hat1 hmap1 hrax hc0.1 hc0.2 h2 (by omega)) ?_
  rintro ⟨d2, pc2⟩ ⟨hat2, hmap2, (⟨ht', hpc2⟩ | ⟨rfl, hpc2⟩)⟩
  · obtain rfl : pc2 = tA kN := hpc2
    have hW : HitsI nnt (upd s.w3 (P.n / 2) c) := fun c' hc' => by
      unfold upd; rw [if_neg (by omega)]; have := hci.hits c' hc'; omega
    refine eventually_trans _ _ _ _ (hN t P s fr d2 nnt i mx best ep' t' 1 c 1
      (upd s.w3 (P.n / 2) c) hfx hat2 hmap2 hci hW hc0.1 hc0.2 (Nat.le_refl _) (by omega) ht'
      (by omega) h2 hhc) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hat3, hh3, hmap3, hcur0, hcur1⟩
    obtain rfl : pc3 = tA kFlush := hpc3
    refine eventually_weaken _ _ _ _ ?_ (hFl t P s fr d3 nnt i mx best _ 0 _ _ _ _ hfx hat3 hmap3
      hcur0 hcur1 h2)
    rintro ⟨d4, pc4⟩ ⟨hpc4, hat4, hmap4, hrbx4⟩
    exact ⟨hpc4, hat4, hmap4, hrbx4, sc_hitsI_upd hh3 _ _⟩
  · obtain rfl : pc2 = tA kFlush := hpc2
    have hW : HitsI nnt (upd s.w3 (P.n / 2) c) := fun c' hc' => by
      unfold upd; rw [if_neg (by omega)]; have := hci.hits c' hc'; omega
    refine eventually_weaken _ _ _ _ ?_ (hFl t P s fr d2 nnt i mx best ep' 0 1 c 1
      (upd s.w3 (P.n / 2) c) hfx hat2 hmap2 hc0.1 hc0.2 h2)
    rintro ⟨d4, pc4⟩ ⟨hpc4, hat4, hmap4, hrbx4⟩
    exact ⟨hpc4, hat4, hmap4, hrbx4, sc_hitsI_upd hW _ _⟩

/-- **`SegCell` from the nine segments of one cell.** -/
theorem segCell_of (hCh : SegChead) (hN0 : SegN0) (hFi : SegFirst') (hN : SegN)
    (hFl : SegFlush) (hK0 : SegK0) (hK : SegK) (hCmp : SegCmp') (hCn : SegCnext') : SegCell := by
  intro t P s fr d nnt i mx best hfx hat hmap hci hok hi hmx1 hmx2 hb
  have h2 := hci.nnt2
  have hu := hci.first i hi
  have hun : (s.w4 i).toNat < P.n := by omega
  have hdv := hfx.dv _ hun
  have hvv := hfx.vv _ hun
  have tail : ∀ d1 : MachineData, P.dv (s.w4 i).toNat > mx → mx < (nnt : Int) →
      At t P { s with w3 := (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).1 } fr d1 → MapC P nnt i mx best d1 →
      d1.regs.rbx.toBitVec = BitVec.ofNat 64 (hitPhase P.par s.w2 s.w3
        (P.dv (s.w4 i).toNat).toNat (P.vv (s.w4 i).toNat)).2 →
      HitsI nnt (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).1 →
      Eventually (step1 t3sProg.toExecutable)
        (fun st =>
          ((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ At t P s fr st.data ∧
            MapC P nnt i mx best st.data) ∨
          (mx < (nnt : Int) ∧ At t P (cellStep P.par i (best, mx) s).2 fr st.data ∧
            MapC P nnt (i + 1) (cellStep P.par i (best, mx) s).1.2
              (cellStep P.par i (best, mx) s).1.1 st.data ∧
            ((i + 1 < nnt ∧ st.pc = tA kC) ∨ (nnt ≤ i + 1 ∧ st.pc = tA kBest))))
        ⟨d1, tA kK0⟩ := by
    intro d1 hd hmxn hat1 hmap1 hrbx1 hh1
    refine eventually_trans _ _ _ _ (sc_count hK0 hK t P s fr d1 nnt i mx best _ _ hfx hat1
      hmap1 hrbx1 hok.1 h2 hci.size hok.2 hh1) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hat2, hmap2, hrbp2⟩
    obtain rfl : pc2 = tA kCmp := hpc2
    have hcnt := sc_kLoop_cnt P.par s.w1 (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).2 0 (hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat
        (P.vv (s.w4 i).toNat)).1 0
    have hok1 := hok.1
    refine eventually_trans _ _ _ _ (hCmp t P _ fr d2 nnt i mx best _ hfx hat2 hmap2 hrbp2 hmx1
      hmx2 (by omega)) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hat3, hm3⟩
    obtain rfl : pc3 = tA kCnext := hpc3
    have hcs := sc_cellStep_pos P.par i (best, mx) s hd
    rcases hm3 with ⟨hlt, hm3⟩ | ⟨hge, hm3⟩
    · refine eventually_weaken _ _ _ _ ?_ (hCn t P _ fr d3 nnt i _ i hfx hat3 hm3 hi h2)
      rintro st ⟨hat4, hmap4, hpc4⟩
      right
      rw [hcs]
      split
      · exact ⟨hmxn, hat4, hmap4, hpc4⟩
      · rename_i h; exact absurd hlt h
    · refine eventually_weaken _ _ _ _ ?_ (hCn t P _ fr d3 nnt i mx best hfx hat3 hm3 hi h2)
      rintro st ⟨hat4, hmap4, hpc4⟩
      right
      rw [hcs]
      split
      · rename_i h; exact absurd h (Int.not_lt.2 hge)
      · exact ⟨hmxn, hat4, hmap4, hpc4⟩
  refine eventually_trans _ _ _ _ (hCh t P s fr d nnt i mx best hfx hat hmap hci hi hmx1 hmx2) ?_
  rintro ⟨d1, pc1⟩ ⟨hat1, (⟨hge, hpc, hm1⟩ | ⟨hlt, hle, hpc, hm1⟩ |
    ⟨hlt, hgt, hle0, hpc, hm1, hrbx⟩ | ⟨hlt, hgt, hpos, hpc, hm1⟩)⟩
  · exact .done _ (Or.inl ⟨hge, hpc, hat1, hm1⟩)
  · obtain rfl : pc1 = tA kCnext := hpc
    refine eventually_weaken _ _ _ _ ?_ (hCn t P s fr d1 nnt i mx best hfx hat1 hm1 hi h2)
    rintro st ⟨hat2, hm2, hpc2⟩
    right
    rw [sc_cellStep_neg P.par i (best, mx) s (Int.not_lt.2 hle)]
    exact ⟨hlt, hat2, hm2, hpc2⟩
  · obtain rfl : pc1 = tA kK0 := hpc
    have h0 : (P.dv (s.w4 i).toNat).toNat = 0 := by omega
    have hHP : hitPhase P.par s.w2 s.w3 (P.dv (s.w4 i).toNat).toNat (P.vv (s.w4 i).toNat) =
        (s.w3, 0) := by rw [h0]; rfl
    refine tail d1 hgt hlt ?_ hm1 ?_ ?_
    · rw [hHP]; exact hat1
    · rw [hHP]; exact hrbx
    · rw [hHP]; intro c hc; have := hci.hits c hc
      show -2147483648 ≤ s.w3 c ∧ s.w3 c < 2147483648; omega
  · obtain rfl : pc1 = tA kN0 := hpc
    refine eventually_trans _ _ _ _ (sc_hit hN0 hFi hN hFl t P s fr d1 nnt i mx best _ _ hfx hat1
      hm1 hci (by omega) (by omega) (by omega) hok.1) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hat2, hm2, hrbx2, hh2⟩
    obtain rfl : pc2 = tA kK0 := hpc2
    exact tail d2 hgt hlt hat2 hm2 hrbx2 hh2

end

end Track3.SpTargetcell
