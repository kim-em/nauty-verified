import Track4.Sp.Fn.RefineSg.DistCID
import Track4.Sp.Fn.RefineSg.DistCIG

/-!
# `InstSeg` (1292 → 226 | 1371)

The pieces `ia_1292`, `ia_1302`, `ia_1306`, `ia_1310`, `ia_1315`, `ia_1527` + the starts loop
(`ia_loop`, induction on `v3 - k`), `ia_1319`, and for two fragments `ia_1332`, `ia_1336`,
`ia_1346`, `ia_1355`, glued along `install2` (`ia_ins_eq`) and `finish` (`ia_fin2`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (install2 tail finish_split)

set_option maxRecDepth 100000

/-- `InstSeg`'s post. -/
abbrev DiIQ [WellFormedLayout refineSgProg] (t : MachineData) (P : RP) (s : RefineSt P.n)
    (first last : Nat) (st : MinSt) : MachineState → Prop :=
  fun m' => ∃ V',
    (m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧
      (last = st.2.1 ∨ last = st.2.2.2.1) ∧
      DM t P (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last true
        (mstate s first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data ∧
      m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last) ∨
    (m'.pc = refineSgProg.toExecutable.addrOf (min 1371 1555) ∧
      last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
      T1371 t P (NautyVerified.Proofs.Sparse.Refine.Count.install2 P.level first
        (((mstate s first st.2.2.2.2).hash st.2.2.1).hash st.2.1) st.2.1 st.2.2.2.1)
        first st.2.1 st.2.2.2.1 last V' m'.data)

section
variable [WellFormedLayout refineSgProg]

/-- **The starts loop** from `k`, by induction on `v3 - k`. -/
theorem ia_loop (t : MachineData) (P : RP) (s : RefineSt P.n) (first last : Nat) (st : MinSt)
    (hF : Fixed t P) (hp : InstPre P s first last st) :
    ∀ (F k : Nat) (V : BV) (m : MachineData), st.2.2.2.1 - k ≤ F → st.2.1 ≤ k →
      k < st.2.2.2.1 →
      DiI19 t P (iaS s first st (iaL s first st k)) first st.2.1 st.2.2.2.1 last V m →
      m.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * k) →
      m.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * st.2.2.2.1) →
      m.regs.r10.toBitVec = P.p1 →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1319 1555) ∧ ∃ V',
          DiI19 t P (iaS s first st (iaL s first st st.2.2.2.1)) first st.2.1 st.2.2.2.1 last V'
            m'.data)
        ⟨m, refineSgProg.toExecutable.addrOf 1536⟩ := by
  intro F
  induction F with
  | zero => intro k V m hk h1 h2; omega
  | succ F ih =>
    intro k V m hk h1 h2 hS hsi hdx h10
    have hkn : k < P.n := by have := hp.v3l; have := hp.ln; omega
    have hlab : (iaS s first st (iaL s first st k)).lab[k]! < P.n := hp.labLt k hkn
    have hsz : (iaS s first st (iaL s first st k)).cellstart.size = P.n := by
      show (iaL s first st k).size = P.n
      rw [iaL_size]; exact hp.csSz
    refine eventually_trans _ _ _ _ (ia_1537 t P _ first st.2.1 st.2.2.2.1 last k V m hF hS hsi hdx
      h10 h1 h2 (by have := hp.v3l; have := hp.ln; omega) hlab hsz) ?_
    have e : ({ iaS s first st (iaL s first st k) with
        cellstart := (iaS s first st (iaL s first st k)).cellstart.set!
          (iaS s first st (iaL s first st k)).lab[k]! st.2.1 } : RefineSt P.n) =
        iaS s first st (iaL s first st (k + 1)) := by
      rw [iaL_succ s first st h1]
    rintro ⟨m1, pc1⟩ ⟨V1, hS1, ⟨hpc, hk1, hsi1, hdx1, h101⟩ | ⟨hpc, hk1⟩⟩
    · obtain rfl : pc1 = _ := hpc
      rw [e] at hS1
      exact ih (k + 1) V1 m1 (by omega) (by omega) hk1 hS1 hsi1 hdx1 h101
    · obtain rfl : pc1 = _ := hpc
      rw [e, hk1] at hS1
      exact .done _ ⟨rfl, V1, hS1⟩

end

set_option maxHeartbeats 4000000 in
/-- **`InstSeg`**. -/
theorem instSeg : InstSeg := by
  intro _ t P s first last st V m hAd hF hM hp
  show Eventually _ (DiIQ t P s first last st) _
  have h12 := hp.fv2
  have h23 := hp.v23
  have h3l := hp.v3l
  have hln := hp.ln
  have hn1 := hF.nm.nlt
  have hfn : first < P.n := by omega
  have hv2n : st.2.1 < P.n := by omega
  have hl2 : last ≠ st.2.1 := by omega
  -- the queue has room
  have hq : (iaS s first st (iaB s first st)).queue.size < P.n := by
    show (iaI P.level s first st).queue.size < P.n
    by_cases h3 : last = st.2.2.2.1
    · have hqf := hp.qfin
      rw [ia_fin2 P.level first last s st hl2 h3] at hqf
      split at hqf <;>
        · simp only [RefineSt.push, Array.size_push] at hqf
          omega
    · have hqf := hp.qfin
      rw [finish_split, if_neg (by simpa using hl2)] at hqf
      simp only [eq_self_iff_true, if_true, ↓reduceIte] at hqf
      exact ia_qlt P.level first last (iaI P.level s first st) st.2.1 st.2.2.2.1 h3 hqf
  -- 1319 onwards
  have k1319 : ∀ (V' : BV) (m' : MachineData),
      DiI19 t P (iaS s first st (iaB s first st)) first st.2.1 st.2.2.2.1 last V' m' →
      Eventually (step1 refineSgProg.toExecutable) (DiIQ t P s first last st)
        ⟨m', refineSgProg.toExecutable.addrOf 1319⟩ := by
    intro V' m' hS
    refine eventually_trans _ _ _ _ (ia_1319 t P _ first st.2.1 st.2.2.2.1 last V' m' hF hS h12 h23
      h3l hln hq hp.ptnSz (((iaH s first st).cellend.set! first (st.2.1 - 1)).set! st.2.1
        (st.2.2.2.1 - 1))) ?_
    rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, h3, hT⟩ | ⟨hpc, h3, hT⟩⟩
    · obtain rfl : pc1 = _ := hpc
      exact .done _ ⟨V1, Or.inr ⟨rfl, hl2, h3, hT⟩⟩
    · obtain rfl : pc1 = _ := hpc
      have hT' : T1371 t P (iaI P.level s first st) first st.2.1 st.2.2.2.1 last V1 m1 := hT
      have hfin := ia_fin2 P.level first last s st hl2 h3
      have hqI : (iaI P.level s first st).queue.size < P.n := hq
      refine eventually_trans _ _ _ _ (ia_1332 t P _ first st.2.1 st.2.2.2.1 last V1 m1 hF hT' h12
        h23 (by omega)) ?_
      have k1355 : ∀ (V2 : BV) (m2 : MachineData),
          ¬ (st.2.1 - first ≤ st.2.2.2.1 - st.2.1 ∧ (iaI P.level s first st).active.mem first = false) →
          T1371 t P (iaI P.level s first st) first st.2.1 st.2.2.2.1 last V2 m2 →
          Eventually (step1 refineSgProg.toExecutable) (DiIQ t P s first last st)
            ⟨m2, refineSgProg.toExecutable.addrOf 1355⟩ := by
        intro V2 m2 hc hT2
        refine eventually_trans _ _ _ _ (ia_1355 t P _ first st.2.1 st.2.2.2.1 last V2 m2 hF hT2
          hv2n hqI) ?_
        rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hD3, h13⟩
        obtain rfl : pc3 = _ := hpc3
        refine .done _ ⟨V3, Or.inl ⟨rfl, Or.inr h3, ?_, h13⟩⟩
        rw [hfin, if_neg hc]; exact hD3
      rintro ⟨m2, pc2⟩ ⟨hT2, ⟨hpc2, hc⟩ | ⟨hpc2, hc⟩⟩
      · obtain rfl : pc2 = _ := hpc2
        exact k1355 V1 m2 (fun h => hc h.1) hT2
      · obtain rfl : pc2 = _ := hpc2
        refine eventually_trans _ _ _ _ (ia_1336 t P _ first st.2.1 st.2.2.2.1 last V1 m2 hF hT2
          hfn) ?_
        rintro ⟨m3, pc3⟩ (⟨hpc3, hmem, hT3⟩ | ⟨hpc3, hmem, hI3⟩)
        · obtain rfl : pc3 = _ := hpc3
          exact k1355 V1 m3 (fun h => by rw [hmem] at h; exact absurd h.2 (by decide)) hT3
        · obtain rfl : pc3 = _ := hpc3
          refine eventually_trans _ _ _ _ (ia_1346 t P _ first st.2.1 st.2.2.2.1 last V1 m3 hF hI3
            hfn (by omega) hqI) ?_
          rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hD4, h13⟩
          obtain rfl : pc4 = _ := hpc4
          refine .done _ ⟨V4, Or.inl ⟨rfl, Or.inr h3, ?_, by rw [h3]; exact h13⟩⟩
          rw [hfin, if_pos ⟨hc, hmem⟩]; exact hD4
  -- 1310 onwards
  have k1310 : ∀ (V' : BV) (m' : MachineData),
      DiIP t P (iaS s first st (iaA s first st)) first st.2.1 st.2.2.2.1 last V' m' →
      Eventually (step1 refineSgProg.toExecutable) (DiIQ t P s first last st)
        ⟨m', refineSgProg.toExecutable.addrOf 1310⟩ := by
    intro V' m' hS
    have hsz : (iaS s first st (iaA s first st)).cellstart.size = P.n := by
      show (iaA s first st).size = P.n
      rw [iaA_size]; exact hp.csSz
    refine eventually_trans _ _ _ _ (ia_1310 t P _ first st.2.1 st.2.2.2.1 last V' m' hF hS h23 h3l
      hln) ?_
    rintro ⟨m1, pc1⟩ ⟨hS1, ⟨hpc, hc⟩ | ⟨hpc, hc⟩⟩
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (ia_1315 t P _ first st.2.1 st.2.2.2.1 last V' m1 hAd hF hS1
        hv2n (hp.labLt _ hv2n) hsz) ?_
      rintro ⟨m2, pc2⟩ ⟨hpc2, V2, hS2⟩
      obtain rfl : pc2 = _ := hpc2
      refine k1319 V2 m2 ?_
      rw [iaB_one s first st hc]; exact hS2
    · obtain rfl : pc1 = _ := hpc
      refine eventually_trans _ _ _ _ (ia_1527 t P _ first st.2.1 st.2.2.2.1 last V' m1 hAd hF hS1
        h23 h3l hln) ?_
      rintro ⟨m2, pc2⟩ ⟨hpc2, hS2, hsi, hdx, h10⟩
      obtain rfl : pc2 = _ := hpc2
      rw [← iaL_self s first st] at hS2
      refine eventually_trans _ _ _ _ (ia_loop t P s first last st hF hp (st.2.2.2.1 - st.2.1)
        st.2.1 V' m2 (Nat.le_refl _) (Nat.le_refl _) h23 hS2 hsi hdx h10) ?_
      rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hS3⟩
      obtain rfl : pc3 = _ := hpc3
      refine k1319 V3 m3 ?_
      rw [iaB_lit s first st hc]; exact hS3
  -- the front
  refine eventually_trans _ _ _ _ (ia_1292 t P s first last st V m hF hM hp) ?_
  rintro ⟨m1, pc1⟩ ⟨hpc, V1, hS1⟩
  obtain rfl : pc1 = _ := hpc
  refine eventually_trans _ _ _ _ (ia_1302 t P _ first st.2.1 st.2.2.2.1 last V1 m1 hF hS1 h12 h23
    h3l hln) ?_
  rintro ⟨m2, pc2⟩ ⟨hS2, ⟨hpc, hc⟩ | ⟨hpc, hc⟩⟩
  · obtain rfl : pc2 = _ := hpc
    refine eventually_trans _ _ _ _ (ia_1306 t P _ first st.2.1 st.2.2.2.1 last V1 m2 hAd hF hS2 hfn
      (hp.labLt _ hfn) hp.csSz) ?_
    rintro ⟨m3, pc3⟩ ⟨hpc3, V3, hS3⟩
    obtain rfl : pc3 = _ := hpc3
    refine k1310 V3 m3 ?_
    rw [iaA_one s first st hc]; exact hS3
  · obtain rfl : pc2 = _ := hpc
    refine k1310 V1 m2 ?_
    rw [iaA_ne s first st hc]; exact hS2

#print axioms instSeg

end Track4.Sp.Fn.RefineSg
