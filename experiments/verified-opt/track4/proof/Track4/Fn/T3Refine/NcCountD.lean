import Track4.Fn.T3Refine.RcntPair
import Track4.Fn.T3Refine.RcntWin
import Track4.Fn.T3Refine.RcntWg

/-!
# `.Ln_split` to `.Ln_counted` over the dense image (iteration 13)

`seg_ncCountL`: `t7_split`, then by mode the count loop in `t3_rcnt` (pair: loop 0; window: the
`wn` dispatch `rc_wdisp` to loop `rcVar wn`) or in `t3_rsel` (`rs_loop`), back to `.Ln_counted`
and `t7_end`: post `NcLEnd`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList setF_ne)

open Track4.Dense (denseProg)

attribute [local instance] L54 L72 L76

set_option linter.deprecated false

theorem rcX_eq {v : Nat} (hv : v < 5) : rcXE v = tA kNCounted ∧ rcXM v = tA kNCounted := by
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := jmp_rcx
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp only [rcXE, rcXM, rcdE, rcdM, rcM1, rcM, rcD, rcE, rcF, rcB, Nat.reduceAdd, kNCounted]
  · exact ⟨j1, j2⟩
  · exact ⟨j3, j4⟩
  · exact ⟨j5, j6⟩
  · exact ⟨j7, j8⟩
  · exact ⟨j9, j10⟩

set_option maxRecDepth 100000 in
/-- **`.Ln_split` to `NcLEnd`** (at `.Ln_counted` after `rdi = bucket`), every mode. -/
theorem seg_ncCountL (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d) (hm3 : fr .mode ≠ 3) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hnx : I32 next)
    (h12 : cell1 < cell2) (h2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 next)
    (hr : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 = some r) :
    Eventually (step1 denseProg.toExecutable) (NcLEnd t P sp s (ncFr fr cell1 next) cell1 cell2 r)
      ⟨d, tA kNSplit⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  refine eventually_trans _ _ _ _ (lift54 (t7_split t P sp s fr d cell1 next ha hN hm3 (by omega) hnx h8 h10)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hdi, e10, e11, e8, e9, e12, e13, e14, e15, ebx, ebp⟩
  simp only at hpc ha1 hdi e10 e11 e8 e9 e12 e13 e14 e15 ebx ebp
  have hN1 : MapN P sp s.ws (ncFr fr cell1 next) d1 :=
    (hN.ncCongr e12 e14 ebx e13 e15 ebp).ncFr (by simp [ncFr, setF])
  have hCI0 : NcCI P s.ws sp s.lab s.bucket cell1 cell2 r cell1 s.count 2147483647 (-1) :=
    ⟨hcI, Or.inl ⟨rfl, rfl, rfl, hr⟩⟩
  have h81 : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := by rw [e8]; exact h8
  have h91 : d1.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by rw [e9]; exact h9
  -- the end of a `t3_rcnt` loop
  have hend : ∀ v < 5, ∀ st, RcEnd v t P sp s (ncFr fr cell1 next) cell1 cell2 r st →
      Eventually (step1 denseProg.toExecutable) (NcLEnd t P sp s (ncFr fr cell1 next) cell1 cell2 r) st := by
    rintro v hv ⟨d2, pc2⟩ ⟨hpc2, cnt, bminI, bmaxI, hCI', ha2, hN2, h92, h102, h112⟩
    have hpc2' : pc2 = tA kNCounted := by
      rcases hpc2 with h | h <;> (simp only at h; rw [h])
      · exact (rcX_eq hv).1
      · exact (rcX_eq hv).2
    subst hpc2'
    exact lift54 (t7_end t P sp s (ncFr fr cell1 next) cell1 cell2 r cnt bminI bmaxI d2 h12 hCI' ha2 hN2
      h92 h102 h112)
  rcases hpc with ⟨hm2, hpc⟩ | ⟨hm2, hpc⟩
  · cases hp : sp.pair
    · -- window mode: `.Lrc_w`, the `wn` dispatch, loop `rcVar sp.wn`
      rw [hp] at hpc
      have hpc' : pc1 = cA 53 := by simp only [Bool.false_eq_true, ↓reduceIte] at hpc; rw [hpc]; exact jmp_rcw
      subst hpc'
      have hw1 : sp.wn ≠ 1 := fun e => hm2 (by simp [ncMode, hp, e])
      have hv : rcVar sp.wn < 5 := rc_var_lt sp.wn
      refine eventually_trans _ _ _ _ (lift76 (rc_wdisp t P sp s (ncFr fr cell1 next) d1 hN1 hS hF hp hw1)) ?_
      rintro ⟨d2, pc2⟩ ⟨hpc2, hk2⟩
      simp only at hpc2 hk2
      subst hpc2
      refine eventually_trans _ _ _ _ (lift76 <| rc_loop _ hv t P sp s (ncFr fr cell1 next) cell1 cell2 r hF h2 h12
        (fun _ => True) (fun _ _ _ _ => trivial)
        (rc_member _ hv t P sp s (ncFr fr cell1 next) cell1 cell2 r hF hlab h2 _ (fun _ _ _ _ => trivial)
          (rc_cntW t P sp hF hS hp hw1))
        s.count _ _ d2 hCI0 ⟨rfl, rfl⟩ (hk2.at' ha1) (hk2.mapN' hN1) trivial (by rw [hk2.2.1]; exact h81)
        (by rw [hk2.2.2.1]; exact h91)) ?_
      intro st hst
      exact hend _ hv st hst
    · -- pair mode: `.Lrc_p`, loop 0
      rw [hp] at hpc
      have hpc' : pc1 = cA 0 := by simp only [↓reduceIte] at hpc; rw [hpc]; exact jmp_rcp
      subst hpc'
      have hm1 : ncMode sp = 1 := by
        unfold ncMode at hm2 ⊢; rw [if_pos hp] at hm2 ⊢; split <;> simp_all
      refine eventually_trans _ _ _ _ (lift76 <| rc_loop 0 (by decide) t P sp s (ncFr fr cell1 next) cell1
        cell2 r hF h2 h12 (fun d => d.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M))
        (fun _ _ h e => by rw [e]; exact h)
        (rc_member 0 (by decide) t P sp s (ncFr fr cell1 next) cell1 cell2 r hF hlab h2 _
          (fun _ _ h e => by rw [e]; exact h) (rc_cntP t P sp hF hS hp hm2))
        s.count _ _ d1 hCI0 ⟨rfl, rfl⟩ ha1 hN1 (hdi hm1) h81 h91) ?_
      intro st hst
      exact hend 0 (by decide) st hst
  · -- mode 2: `.Ln_s2` to `t3_rsel`
    have hpc' : pc1 = sA 12 := by rw [hpc]; exact jmp_rsl
    subst hpc'
    refine eventually_trans _ _ _ _ (lift72 (rs_loop t P sp s (ncFr fr cell1 next) cell1 cell2 r hF hS hlab
      h2 h12 hm2 s.count _ _ d1 hCI0 ⟨rfl, rfl⟩ ha1 hN1 h81 h91)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, cnt, bminI, bmaxI, hCI', ha2, hN2, h92, h102, h112⟩
    have hpc2' : pc2 = tA kNCounted := by
      rcases hpc2 with h | h <;> (simp only at h; rw [h]) <;> first | exact jmp_cnt1 | exact jmp_cnt2
    subst hpc2'
    exact lift54 (t7_end t P sp s (ncFr fr cell1 next) cell1 cell2 r cnt bminI bmaxI
      d2 h12 hCI' ha2 hN2 h92 h102 h112)

end Track3.Refine.Nc
