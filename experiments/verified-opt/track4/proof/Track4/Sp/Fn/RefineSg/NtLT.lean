import Track4.Sp.Fn.RefineSg.NtLTA
import Track4.Sp.Fn.RefineSg.NtLTB
import Track4.Sp.Fn.RefineSg.NtLTC
import Track4.Sp.Fn.RefineSg.NtLTM
import Track4.Sp.Fn.RefineSg.NtLTN
import HexGraphIso.Nauty.Sparse.SortProps

/-!
# `NtTailSeg` (998 → 674): the assembly

`lt_998` to `sortindirect` (`lt_si`), `lt_1014` (`v2` queued, 1033 | 1154), `lt_1033`/`lt_1154`,
`lt_1037`, the fragment loop (`lt_loop`), the exit (`lt_1104`) and the replace (`lt_1109`,
`lt_1122`); the model by `lt_tail_eq`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (fragStep runStep replace tail big)
open NautyVerified.Spec.SortC (iterF)
open Track4.Sp.Fn.SortStmt (sortindirectA)

set_option linter.unusedSimpArgs false

section Pure
variable {n : Nat}

theorem lt_big_lt (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) (h : v2 - first < v3 - v2) :
    big first false (ltS2 σ v2 v3 last) v2 v3 =
      ((ltS2 σ v2 v3 last).hash (v3 - v2), some σ.queue.size, v3 - v2) := by
  unfold big
  simp [h, RefineSt.push, RefineSt.hash]

theorem lt_big_ge (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) (h : ¬ v2 - first < v3 - v2) :
    big first false (ltS2 σ v2 v3 last) v2 v3 = (ltS2 σ v2 v3 last, none, v2 - first) := by
  unfold big
  simp [h]

theorem lt_labLt (σ : RefineSt n) (v3 last N : Nat) (hsz : σ.lab.size = N)
    (hlt : ∀ q < N, σ.lab[q]! < N) (hb : last ≤ N) (h3 : v3 ≤ last) :
    ∀ q < N, (ltL σ v3 last)[q]! < N := by
  intro q hq
  have hs := Hex.GraphIso.Nauty.Sparse.Sort.indirect_size σ.lab σ.hits v3 (last - v3)
  have hp := Hex.GraphIso.Nauty.Sparse.Sort.indirect_perm σ.lab σ.hits v3 (last - v3)
    (by omega)
  have hq' : q < (ltL σ v3 last).size := by rw [hs]; omega
  have hmem : (ltL σ v3 last)[q]! ∈ σ.lab.toList := by
    rw [getElem!_pos (ltL σ v3 last) q hq']
    exact hp.mem_iff.mp (Array.getElem_mem_toList hq')
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hmem
  rw [← he]
  have hj' : j < σ.lab.size := by simpa using hj
  have := hlt j (by omega)
  rw [getElem!_pos σ.lab j hj'] at this
  simpa using this

end Pure

section
variable [WellFormedLayout refineSgProg]

/-- **From 1014 (back from `sortindirect`) to the join 674.** -/
theorem lt_main (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (σ : RefineSt P.n)
    (first v2 v3 last : Nat) (V : BV) (m : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : LtTR t P T i σ first v2 v3 last V m) (hp : NlTailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ ∃ V',
        NlE t P T i (tail P.level first last false σ v2 v3) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1014⟩ := by
  have hv3 := hp.v3l
  have hln := hp.ln
  have h23 := hp.v23
  have hf2 := hp.fv2
  have hqb := hp.qb
  have hncb := hp.ncb
  have hn1 := hF.nm.nlt
  rw [lt_tail_eq P.level first last σ v2 v3 (by omega)]
  generalize hst0 : ((big first false (ltS2 σ v2 v3 last) v2 v3).1,
      (big first false (ltS2 σ v2 v3 last) v2 v3).2.1,
      (big first false (ltS2 σ v2 v3 last) v2 v3).2.2, v3 - 1) = st0
  -- the loop from the head at `st0`
  have hI0 : LTI P.n (ltL σ v3 last) σ.hits (σ.queue.size + 1) σ.numcells (v3 - 1) last st0 := by
    subst hst0
    by_cases hc : v2 - first < v3 - v2
    · rw [lt_big_lt first σ v2 v3 last hc]
      refine ⟨⟨rfl, rfl, hp.csSz, hp.ptnSz,
        Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide), ?_⟩,
        lt_labLt σ v3 last P.n hp.labSz hp.labLt hln (by omega), by simp only; omega,
        fun p hp' => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        replace hj : j < σ.queue.size + 1 := by simpa [RefineSt.push, RefineSt.hash] using hj
        show (σ.queue.push v2)[j]! < P.n
        rw [push_getElem! _ _ _ (by omega)]
        split
        · omega
        · exact hp.qe j (by omega)
      · simp only [Option.some.injEq] at hp'
        subst hp'; simp [RefineSt.push, RefineSt.hash]
      all_goals simp [RefineSt.push, RefineSt.hash] <;> omega
    · rw [lt_big_ge first σ v2 v3 last hc]
      refine ⟨⟨rfl, rfl, hp.csSz, hp.ptnSz,
        Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide), ?_⟩,
        lt_labLt σ v3 last P.n hp.labSz hp.labLt hln (by omega), by simp only; omega,
        fun p hp' => by simp at hp', ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        replace hj : j < σ.queue.size + 1 := by simpa [RefineSt.push, RefineSt.hash] using hj
        show (σ.queue.push v2)[j]! < P.n
        rw [push_getElem! _ _ _ (by omega)]
        split
        · omega
        · exact hp.qe j (by omega)
      all_goals simp [RefineSt.push, RefineSt.hash] <;> omega
  have hk0 : st0.2.2.2 = v3 - 1 := by rw [← hst0]
  have hL : ∀ (V1 : BV) (m1 : MachineData),
      FH t P T i first last st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 V1 m1 →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧ ∃ V',
          NlE t P T i (replace first false (iterF (fragStep P.level last false) (last - v3) st0).1
            (iterF (fragStep P.level last false) (last - v3) st0).2.1) V' m'.data)
        ⟨m1, refineSgProg.toExecutable.addrOf 1045⟩ := by
    intro V1 m1 hH
    refine eventually_trans _ _ _ _ (lt_loop t P T i first last (ltL σ v3 last) σ.hits
      (σ.queue.size + 1) σ.numcells (v3 - 1) hF hln (by omega) (by omega) (last - v3) st0 V1 m1
      (by rw [hk0]; omega) (by rw [hk0]; omega) hI0 hH) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hX⟩
    obtain rfl : pc2 = _ := hpc2
    have hI := lt_LTI_iter P.level last hln (last - v3) st0 hI0
    generalize iterF (fragStep P.level last false) (last - v3) st0 = R at hX hI ⊢
    have hRq := hI.q; have hRk := hI.kl
    have hqR : R.1.queue.size ≤ P.n := by omega
    refine eventually_trans _ _ _ _ (lt_1104 t P T i first last R.1 R.2.1 V2 m2 hF hX
      (fun p hp' => by have := hI.bp p hp'; omega) hI.ok.code) ?_
    rintro ⟨m3, pc3⟩ ⟨V3, ⟨hpc3, hnone, hE3⟩ | ⟨hpc3, p, hpe, hK3⟩⟩
    · obtain rfl : pc3 = _ := hpc3
      rw [hnone, lt_replace_none]
      exact .done _ ⟨rfl, V3, hE3⟩
    · obtain rfl : pc3 = _ := hpc3
      rw [hpe]
      have hpq := hI.bp p hpe
      refine eventually_trans _ _ _ _ (lt_1109 t P T i first R.1 p V3 m3 hF hK3 (by omega)) ?_
      rintro ⟨m4, pc4⟩ ⟨V4, ⟨hpc4, hmt, hE4⟩ | ⟨hpc4, hmf, hK4⟩⟩
      · obtain rfl : pc4 = _ := hpc4
        rw [lt_replace_mem first R.1 p hmt]
        exact .done _ ⟨rfl, V4, hE4⟩
      · obtain rfl : pc4 = _ := hpc4
        rw [lt_replace_some first R.1 p hmf]
        refine eventually_trans _ _ _ _ (lt_1122 t P T i first R.1 p V4 m4 hF hK4 (by omega) hpq hqR
          (hI.ok.qe p hpq)) ?_
        rintro ⟨m5, pc5⟩ ⟨hpc5, hK5⟩
        obtain rfl : pc5 = _ := hpc5
        refine eventually_trans _ _ _ _ (lt_1132 t P T i first R.1 p V4 m5 hF hK5 (by omega) hpq hqR
          (hI.ok.qe p hpq)) ?_
        rintro ⟨m6, pc6⟩ ⟨V6, hpc6, hE6⟩
        obtain rfl : pc6 = _ := hpc6
        exact .done _ ⟨rfl, V6, hE6⟩
  have hq1 : (ltS2 σ v2 v3 last).queue.size = σ.queue.size + 1 := by
    simp [RefineSt.push, RefineSt.hash]
  refine eventually_trans _ _ _ _ (lt_1014 t P T i σ first v2 v3 last V m hAd hF hR hp) ?_
  rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc1, hc, hB⟩ | ⟨hpc1, hc, hB⟩⟩
  · obtain rfl : pc1 = _ := hpc1
    refine eventually_trans _ _ _ _ (lt_1033 t P T i first last _ σ.queue.size v2 v3 V1 m1 hF hB
      hv3 hln hf2 h23 hq1) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hJ⟩
    obtain rfl : pc2 = _ := hpc2
    refine eventually_trans _ _ _ _ (lt_1037 t P T i first last _ none (v2 - first) (v3 - 1) V2 m2
      hF hJ (by omega)) ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hH⟩
    obtain rfl : pc3 = _ := hpc3
    refine hL V3 m3 ?_
    rw [← hst0, lt_big_ge first σ v2 v3 last hc]; exact hH
  · obtain rfl : pc1 = _ := hpc1
    refine eventually_trans _ _ _ _ (lt_1154 t P T i first last _ σ.queue.size v2 v3 V1 m1 hF hB
      hv3 hln hf2 h23 hq1 (Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide))) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hJ⟩
    obtain rfl : pc2 = _ := hpc2
    refine eventually_trans _ _ _ _ (lt_1037 t P T i first last _ (some σ.queue.size) (v3 - v2)
      (v3 - 1) V2 m2 hF hJ (by simp [RefineSt.push, RefineSt.hash]; omega)) ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hH⟩
    obtain rfl : pc3 = _ := hpc3
    refine hL V3 m3 ?_
    rw [← hst0, lt_big_lt first σ v2 v3 last hc]; exact hH

end

/-- **`NtTailSeg`.** -/
theorem ntTailSeg : NtTailSeg := by
  intro hSI t P T i σ first v2 v3 last V m os Q hF hT hp hk
  refine pro_lift (xfer (fun A m' => m'.pc = A 1014 + -16638 ∧
      ∃ V', LtTK t P T i σ first v2 v3 last V' (A 1014) m'.data) 998 (by omega) m
    fun {_} _ => lt_998 t P T i σ first v2 v3 last V m hF hT hp) hT.cm.at_.mach.rom ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hK⟩ hrom1
  obtain rfl : pc1 = _ := hpc
  have e : sA (min 1014 1555) + -16638 = Int64.ofInt sortindirectA := tS1013
  rw [e]
  refine lt_si hSI hF hK hp hrom1 fun V2 m2 hR => ?_
  refine pro_lift (xfer (fun A m' => m'.pc = A 674 ∧ ∃ V',
      NlE t P T i (tail P.level first last false σ v2 v3) V' m'.data) 1014 (by omega) m2
    fun {_} hAd => lt_main t P T i σ first v2 v3 last V2 m2 hAd hF hR hp) hR.at_.mach.rom ?_
  rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hE3⟩ _
  obtain rfl : pc3 = _ := hpc3
  exact hk V3 m3 hE3

end Track4.Sp.Fn.RefineSg
