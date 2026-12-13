import Track4.Sp.Fn.RefineSg.NtLIB
import Track4.Sp.Fn.RefineSg.NtLIC
import Track4.Sp.Fn.RefineSg.NtLID
import Track4.Sp.Fn.RefineSg.NtLIE
import Track4.Sp.Fn.RefineSg.NtLIG

/-!
# `refine_sg`'s cell loop: `NtInsSeg` (614 → 674 | 998)

`ntInsSeg`: 614
(`ni_614`) → one fragment: the join; else 627 (`ni_627`) → 633 (`ni_633`) → 637 (`ni_637`) or
982 (`ni_982`, `ni_sloop`) → 640 (`ni_640`, `ni_645`) → more fragments: 998; else two fragments: 655
(`ni_655`) → 736 (`ni_736`, `v2` queued) or 658 (`ni_658`) → 736 or 669 (`ni_669`, `first`
queued) → the join. The model: `ni_fin1`, `ni_fin2` (`Count.finish_split`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (startsLit)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem niA_one {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) (h : st.2.1 = first + 1) :
    (niH b first st).cellstart.set! (niH b first st).lab[first]! n = niA b first st := by
  show _ = if st.2.1 == first + 1 then _ else _
  rw [if_pos (by simpa using h)]
  try rfl

theorem niA_not {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) (h : st.2.1 ≠ first + 1) :
    niA b first st = (niH b first st).cellstart := by
  show (if st.2.1 == first + 1 then _ else _) = _
  rw [if_neg (by simpa using h)]
  try rfl

theorem niA_size {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt) :
    (niA b first st).size = b.cellstart.size := by
  have e : (niH b first st).cellstart.size = b.cellstart.size := rfl
  show (if st.2.1 == first + 1 then (niH b first st).cellstart.set! (niH b first st).lab[first]! n
    else (niH b first st).cellstart).size = _
  split
  · rw [Array.size_set!]; exact e
  · exact e

theorem niB_one' {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt)
    (h : st.2.2.2.1 = st.2.1 + 1) :
    (niA b first st).set! (niH b first st).lab[st.2.1]! n = niB b first st := by
  show _ = if st.2.2.2.1 == st.2.1 + 1 then _ else _
  rw [if_pos (by simpa using h)]
  try rfl

theorem niB_loop' {n : Nat} (b : RefineSt n) (first : Nat) (st : MinSt)
    (h : st.2.2.2.1 ≠ st.2.1 + 1) :
    csL { niH b first st with cellstart := niA b first st } st.2.1 st.2.2.2.1 = niB b first st := by
  rw [csL_eq]
  show _ = if st.2.2.2.1 == st.2.1 + 1 then _ else _
  rw [if_neg (by simpa using h)]
  try rfl

section
variable [WellFormedLayout refineSgProg]

/-- **`NtInsSeg`**. -/
theorem ntInsSeg : NtInsSeg := by
  intro _ t P T i b first last st V m hF hM hp
  have hf2 := hp.fv2
  have h23 := hp.v23
  have h3l := hp.v3l
  have hln := hp.ln
  have hn1 := hF.nm.nlt
  have hq : b.queue.size < P.n := by have := hp.qb; omega
  have hlab : ∀ k, k < P.n → st.2.2.2.2[k]! < P.n := hp.labLt
  have hcs : (niH b first st).cellstart.size = P.n := hp.csSz
  have hA : (niA b first st).size = P.n := by rw [niA_size]; exact hp.csSz
  refine eventually_trans _ _ _ _ (ni_614 t P T i b first last st V m hF hM hp) ?_
  rintro ⟨m1, pc1⟩ ⟨V1, ⟨hpc, hl, hE⟩ | ⟨hpc, hl, hS⟩⟩
  · obtain rfl : pc1 = _ := hpc
    exact .done _ ⟨V1, Or.inl ⟨rfl, Or.inl hl, by rw [ni_fin1 _ _ _ _ _ hl]; exact hE⟩⟩
  obtain rfl : pc1 = _ := hpc
  -- from 640 on
  have k640 : ∀ (V3 : BV) (m3 : MachineData),
      IS4 t P T i { niH b first st with cellstart := niB b first st } first st.2.1 st.2.2.2.1 last
        V3 m3 →
      Eventually (step1 refineSgProg.toExecutable)
        (fun m' => ∃ V',
          (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
            (last = st.2.1 ∨ last = st.2.2.2.1) ∧
            NlE t P T i (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last false
              (mstate b first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data) ∨
          (m'.pc = refineSgProg.toExecutable.addrOf (min 998 1555) ∧
            last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
            NlT998 t P T i (nlIns P.level b first st) first st.2.1 st.2.2.2.1 last V' m'.data))
        ⟨m3, refineSgProg.toExecutable.addrOf 640⟩ := by
    intro V3 m3 hS3
    refine eventually_trans _ _ _ _ (ni_640 t P T i _ first st.2.1 st.2.2.2.1 last V3 m3 hF hS3) ?_
    rintro ⟨m4, pc4⟩ ⟨hpc4, hI⟩
    obtain rfl : pc4 = _ := hpc4
    refine eventually_trans _ _ _ _ (ni_645 t P T i _ first st.2.1 st.2.2.2.1 last _ m4 hF hI
      hp.ptnSz hf2 h23 h3l hln hq) ?_
    rintro ⟨m5, pc5⟩ ⟨V4, ⟨hpc5, hl3, hT⟩ | ⟨hpc5, hl3, hD, hbp⟩⟩
    · obtain rfl : pc5 = _ := hpc5
      exact .done _ ⟨V4, Or.inr ⟨rfl, hl, hl3, hT⟩⟩
    obtain rfl : pc5 = _ := hpc5
    have hD' : ID t P T i (nlIns P.level b first st) first st.2.1 V4 m5 := hD
    have e := ni_fin2 P.level first last b st hl hl3
    have hq' : (nlIns P.level b first st).queue.size < P.n := hq
    have k736 : ∀ (V5 : BV) (m5 : MachineData),
        ID t P T i (nlIns P.level b first st) first st.2.1 V5 m5 →
        ¬ (st.2.1 - first ≤ st.2.2.2.1 - st.2.1 ∧
          (nlIns P.level b first st).active.mem first = false) →
        Eventually (step1 refineSgProg.toExecutable)
          (fun m' => ∃ V',
            (m'.pc = refineSgProg.toExecutable.addrOf (min 674 1555) ∧
              (last = st.2.1 ∨ last = st.2.2.2.1) ∧
              NlE t P T i (Hex.GraphIso.Nauty.Sparse.CountSort.finish P.level first last false
                (mstate b first st.2.2.2.2) st.1 st.2.1 st.2.2.1 st.2.2.2.1) V' m'.data) ∨
            (m'.pc = refineSgProg.toExecutable.addrOf (min 998 1555) ∧
              last ≠ st.2.1 ∧ last ≠ st.2.2.2.1 ∧
              NlT998 t P T i (nlIns P.level b first st) first st.2.1 st.2.2.2.1 last V' m'.data))
          ⟨m5, refineSgProg.toExecutable.addrOf 736⟩ := by
      intro V5 m5 hD5 hc
      refine eventually_trans _ _ _ _
        (ni_736 t P T i _ first st.2.1 V5 m5 hF hD5 (by omega) hq') ?_
      rintro ⟨m6, pc6⟩ ⟨hpc6, V6, hE6⟩
      obtain rfl : pc6 = _ := hpc6
      exact .done _ ⟨V6, Or.inl ⟨rfl, Or.inr hl3, by rw [e, if_neg hc]; exact hE6⟩⟩
    refine eventually_trans _ _ _ _
      (ni_655 t P T i _ first st.2.1 st.2.2.2.1 V4 m5 hF hD' hbp hf2 h23 (by omega)) ?_
    rintro ⟨m6, pc6⟩ ⟨hD6, ⟨hpc6, hlt⟩ | ⟨hpc6, hlt⟩⟩
    · obtain rfl : pc6 = _ := hpc6
      exact k736 _ m6 hD6 (fun h => by omega)
    obtain rfl : pc6 = _ := hpc6
    refine eventually_trans _ _ _ _ (ni_658 t P T i _ first st.2.1 _ m6 hF hD6 (by omega)) ?_
    rintro ⟨m7, pc7⟩ ⟨hD7, ⟨hpc7, hmem⟩ | ⟨hpc7, hmem, hcx, hdx, hsi⟩⟩
    · obtain rfl : pc7 = _ := hpc7
      exact k736 _ m7 hD7 (fun h => by rw [hmem] at h; exact Bool.noConfusion h.2)
    obtain rfl : pc7 = _ := hpc7
    refine eventually_trans _ _ _ _
      (ni_669 t P T i _ first st.2.1 _ m7 hF hD7 (by omega) hq' hcx hdx hsi) ?_
    rintro ⟨m8, pc8⟩ ⟨hpc8, V8, hE8⟩
    obtain rfl : pc8 = _ := hpc8
    exact .done _ ⟨V8, Or.inl ⟨rfl, Or.inr hl3, by rw [e, if_pos ⟨by omega, hmem⟩]; exact hE8⟩⟩
  -- 627 → 632: the first fragment's start
  refine eventually_trans _ _ _ _ (ni_627 t P T i _ first st.2.1 st.2.2.2.1 last V1 m1 hF hS hcs
    (by omega) (hlab _ (by omega)) (by omega)) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc2, V2, h2⟩
  obtain rfl : pc2 = _ := hpc2
  have hSA : IS t P T i { niH b first st with cellstart := niA b first st } first st.2.1
      st.2.2.2.1 last V2 m2 := by
    rcases h2 with ⟨hc, hS2⟩ | ⟨hc, hS2⟩
    · exact hS2.cs _ (niA_one b first st hc)
    · exact hS2.recs _ (niA_not b first st hc)
  refine eventually_trans _ _ _ _
    (ni_633 t P T i _ first st.2.1 st.2.2.2.1 last V2 m2 hF hSA (by omega) (by omega)) ?_
  rintro ⟨m3, pc3⟩ ⟨hS3, ⟨hpc3, h3⟩ | ⟨hpc3, h3⟩⟩
  · obtain rfl : pc3 = _ := hpc3
    refine eventually_trans _ _ _ _ (ni_637 t P T i _ first st.2.1 st.2.2.2.1 last V2 m3 hF hS3
      hA (by omega) (hlab _ (by omega))) ?_
    rintro ⟨m4, pc4⟩ ⟨hpc4, V4, hS4⟩
    obtain rfl : pc4 = _ := hpc4
    exact k640 V4 m4 (hS4.cs _ (niB_one' b first st h3))
  obtain rfl : pc3 = _ := hpc3
  refine eventually_trans _ _ _ _
    (ni_982 t P T i _ first st.2.1 st.2.2.2.1 last V2 m3 hF hS3 h23 (by omega)) ?_
  rintro ⟨m4, pc4⟩ ⟨hpc4, hL⟩
  obtain rfl : pc4 = _ := hpc4
  refine eventually_trans _ _ _ _ (ni_sloop t P T i _ first st.2.1 st.2.2.2.1 last hF hA
    (by omega) hlab (st.2.2.2.1 - st.2.1) st.2.1 V2 m4 (Nat.le_refl _) (Nat.le_refl _) h23 hL) ?_
  rintro ⟨m5, pc5⟩ ⟨hpc5, V5, hS5⟩
  obtain rfl : pc5 = _ := hpc5
  exact k640 V5 m5 (hS5.cs _ (niB_loop' b first st h3))

end

end Track4.Sp.Fn.RefineSg
