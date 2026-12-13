import Track4.Sp.Fn.RefineSg.DistCTL
import Track4.Sp.Fn.RefineSg.DistCTJ
import Track4.Sp.Fn.RefineSg.DistCTK
import Track4.Sp.Fn.RefineSg.DistCTB
import HexGraphIso.Nauty.Sparse.SortProps

/-!
# `TailSeg` (1371-1525): the assembly

`dt_1371` to `sortindirect` (`dt_si`), `dt_1383` (`bigpos`, 1520 | 1402), `dt_1406`, the fragment
loop (`dt_loop`), the replace (`dt_1474`, `dt_1517`, `dt_1487`); the model by `dt_tail_eq`.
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

theorem dt_dtB_lt (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) (h : v2 - first < v3 - v2) :
    dtB first σ v2 v3 last = (dtS σ v2 v3 last, some σ.queue.size, v3 - v2, v3 - 1) := by
  unfold dtB big
  simp [h, RefineSt.push]

theorem dt_dtB_ge (first : Nat) (σ : RefineSt n) (v2 v3 last : Nat) (h : ¬ v2 - first < v3 - v2) :
    dtB first σ v2 v3 last = (dtS σ v2 v3 last, none, v2 - first, v3 - 1) := by
  unfold dtB big
  simp [h]

theorem dt_FI_iter {L H : Array Nat} (level last : Nat) (hln : last ≤ n) :
    ∀ (F : Nat) (st : RefineSt n × Option Nat × Nat × Nat), FI n L H st →
      FI n L H (iterF (fragStep level last true) F st)
  | 0, _, h => h
  | F + 1, ⟨s, bp, bs, k⟩, h => by
    by_cases hk : k ≥ last - 1
    · rw [dt_frag_done level last _ hk]; exact h
    · rw [dt_frag_next level last s bp bs k hk F]
      exact dt_FI_iter level last hln F _ (dt_FI_step level last s bp bs k h (by omega) hln)

theorem dt_labLt (σ : RefineSt n) (v3 last N : Nat) (hsz : σ.lab.size = N)
    (hlt : ∀ q < N, σ.lab[q]! < N) (hb : last ≤ N) (h3 : v3 ≤ last) :
    ∀ q < N, (dtL σ v3 last)[q]! < N := by
  intro q hq
  have hs := Hex.GraphIso.Nauty.Sparse.Sort.indirect_size σ.lab σ.hits v3 (last - v3)
  have hp := Hex.GraphIso.Nauty.Sparse.Sort.indirect_perm σ.lab σ.hits v3 (last - v3)
    (by omega)
  have hq' : q < (dtL σ v3 last).size := by rw [hs]; omega
  have hmem : (dtL σ v3 last)[q]! ∈ σ.lab.toList := by
    rw [getElem!_pos (dtL σ v3 last) q hq']
    exact hp.mem_iff.mp (Array.getElem_mem_toList hq')
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  rw [← he]
  have hi' : i < σ.lab.size := by simpa using hi
  have := hlt i (by omega)
  rw [getElem!_pos σ.lab i hi'] at this
  simpa using this

end Pure

section
variable [WellFormedLayout refineSgProg]

/-- **From 1383 (back from `sortindirect`) to the head 226.** -/
theorem dt_main (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat) (V : BV)
    (m : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : DR t P σ first v2 v3 last V m) (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
        DM t P (tail P.level first last true σ v2 v3) V' m'.data ∧
        m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last)
      ⟨m, refineSgProg.toExecutable.addrOf 1383⟩ := by
  have hv3 := hp.v3l
  have hln := hp.ln
  have h23 := hp.v23
  have hf2 := hp.fv2
  have hqn := dt_qlt hp
  rw [dt_tail_eq P.level first last σ v2 v3 (by omega)]
  have hfin := hp.qfin
  rw [dt_tail_eq P.level first last σ v2 v3 (by omega), dt_replace_q] at hfin
  -- the loop from the head at `dtB`
  have hL : ∀ (V1 : BV) (m1 : MachineData),
      DtFH t P first last (dtB first σ v2 v3 last) V1 m1 →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
          DM t P (replace first true (dtR P.level first σ v2 v3 last).1
            (dtR P.level first σ v2 v3 last).2.1) V' m'.data ∧
          m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last)
        ⟨m1, refineSgProg.toExecutable.addrOf 1411⟩ := by
    intro V1 m1 hH
    have hFI0 : FI P.n (dtL σ v3 last) σ.hits (dtB first σ v2 v3 last) := by
      refine ⟨by rw [dt_dtB1]; rfl, by rw [dt_dtB1]; rfl, by rw [dt_dtB1]; exact hp.csSz,
        by rw [dt_dtB1]; exact hp.ptnSz, ?_, ?_, ?_⟩
      · rw [dt_dtB1]
        intro i hi
        replace hi : i < σ.queue.size + 1 := by simpa [RefineSt.push] using hi
        show (σ.queue.push v2)[i]! < P.n
        rw [push_get! _ _ _ hi]
        split
        · exact hp.qe i (by assumption)
        · omega
      · intro p hp'
        by_cases hc : v2 - first < v3 - v2
        · rw [dt_dtB_lt first σ v2 v3 last hc] at hp' ⊢
          simp only [Option.some.injEq] at hp'
          subst hp'; simp [RefineSt.push]
        · rw [dt_dtB_ge first σ v2 v3 last hc] at hp'; simp at hp'
      · by_cases hc : v2 - first < v3 - v2
        · rw [dt_dtB_lt first σ v2 v3 last hc]; simp only; omega
        · rw [dt_dtB_ge first σ v2 v3 last hc]; simp only; omega
    have hLI : LI P.n (dtL σ v3 last) σ.hits (dtB first σ v2 v3 last) :=
      ⟨hFI0, dt_labLt σ v3 last P.n hp.labSz hp.labLt hln (by omega), hp.hitsLe⟩
    have hk0 : (dtB first σ v2 v3 last).2.2.2 = v3 - 1 := by unfold dtB; rfl
    refine eventually_trans _ _ _ _ (dt_loop t P first last (dtL σ v3 last) σ.hits hF hln
      (last - v3) (dtB first σ v2 v3 last) V1 m1 (by rw [hk0]; omega) (by rw [hk0]; omega) hLI
      hfin hH) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hX⟩
    obtain rfl : pc2 = _ := hpc2
    have hFI := dt_FI_iter P.level last hln (last - v3) _ hFI0
    change FI P.n (dtL σ v3 last) σ.hits (dtR P.level first σ v2 v3 last) at hFI
    change DtFX t P first last (dtR P.level first σ v2 v3 last).1
      (dtR P.level first σ v2 v3 last).2.1 V2 m2 at hX
    change (dtR P.level first σ v2 v3 last).1.queue.size ≤ P.n at hfin
    refine eventually_trans _ _ _ _ (dt_1474 t P first last _ _ V2 m2 hF hX (by omega)
      (fun p hp' => by have := hFI.bp p hp'; omega)) ?_
    rintro ⟨m3, pc3⟩ (⟨hpc3, hrep, hD3, h14⟩ | ⟨hpc3, p, hpe, hmf, hJ⟩)
    · obtain rfl : pc3 = _ := hpc3
      rw [hrep]
      exact dt_1517 t P last _ V2 m3 hD3 h14
    · obtain rfl : pc3 = _ := hpc3
      rw [hpe]
      have hpq := hFI.bp p hpe
      exact dt_1487 t P first last _ p V2 m3 hF hJ (by omega) hpq hfin (hFI.qe p hpq) hmf
  refine eventually_trans _ _ _ _ (dt_1383 t P σ first v2 v3 last V m hF hR hp) ?_
  rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc1, hc, hE⟩ | ⟨hpc1, hc, hE⟩⟩
  · obtain rfl : pc1 = _ := hpc1
    refine eventually_trans _ _ _ _ (dt_1520 t P σ first v2 v3 last _ _ V1 m1 hF hE hp) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, hE2⟩
    obtain rfl : pc2 = _ := hpc2
    refine eventually_trans _ _ _ _ (dt_1406 t P σ first v2 v3 last _ _ V1 m2 hAd hF hE2 hp) ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hH⟩
    obtain rfl : pc3 = _ := hpc3
    refine hL V3 m3 ?_
    rw [dt_dtB_lt first σ v2 v3 last hc]; exact hH
  · obtain rfl : pc1 = _ := hpc1
    refine eventually_trans _ _ _ _ (dt_1402 t P σ first v2 v3 last V1 m1 hF hE hp) ?_
    rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hE2⟩
    obtain rfl : pc2 = _ := hpc2
    refine eventually_trans _ _ _ _ (dt_1406 t P σ first v2 v3 last _ _ V2 m2 hAd hF hE2 hp) ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hH⟩
    obtain rfl : pc3 = _ := hpc3
    refine hL V3 m3 ?_
    rw [dt_dtB_ge first σ v2 v3 last hc]; exact hH

end

/-- **`TailSeg`.** -/
theorem tailSeg_of : TailSeg := by
  intro hSI t P σ first v2 v3 last V m os Q hF hT hp hk
  refine pro_lift (xfer (fun A m' => m'.pc = A 1383 + -18060 ∧
      ∃ V', DK t P σ first v2 v3 last V' (A 1383) m'.data) 1371 (by omega) m
    fun {_} _ => dt_1371 t P σ first v2 v3 last V m hF hT hp) hT.dm.at_.mach.rom ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hK⟩ hrom1
  obtain rfl : pc1 = _ := hpc
  have e : sA (min 1383 1555) + -18060 = Int64.ofInt sortindirectA := tS1382
  rw [e]
  refine dt_si hSI hF hK hp hrom1 fun V2 m2 hR => ?_
  refine pro_lift (xfer (fun A m' => m'.pc = A 226 ∧ ∃ V',
      DM t P (tail P.level first last true σ v2 v3) V' m'.data ∧
      m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last) 1383 (by omega) m2
    fun {_} hAd => dt_main t P σ first v2 v3 last V2 m2 hAd hF hR hp) hR.at_.mach.rom ?_
  rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hD3, h13⟩ _
  obtain rfl : pc3 = _ := hpc3
  exact hk V3 m3 hD3 h13

end Track4.Sp.Fn.RefineSg
