import Track4.Fn.Search.Firstpath.ChildPure
import NautyVerified.Spec.Recover
import HexGraphIso.Nauty.Policy.ReturnOrigin

/-!
# `firstpathnode0` after the child: pure facts

* `SInv.reopenK`: the `ptn` rescan of `recover` keeps `SInv` (at `level ≥ 1`).
* `node_short_autos`: a node returning a short-prune request leaves a nonempty workspace
  (verbatim port of Clight `Proofs/Search/Node/ProcFacts.lean`, not importable here).
-/

namespace Track4Sweep

open Hex.GraphIso Hex.GraphIso.Nauty NautyVerified.Spec
open Track4.NautyState (SInv nautyInf)

variable {n : Nat}

/-- The partially rescanned `ptn` (the first `k` positions). -/
abbrev reopenK (level k : Nat) (st : Search n) : Search n :=
  { st with ptn := (List.range k).foldl (reopen nautyInf level) st.ptn }

theorem SInv.reopenK {st : Search n} (h : SInv st) {level : Nat} (hl : 1 ≤ level) (k : Nat) :
    SInv (reopenK level k st) := by
  obtain ⟨hs, hv⟩ := reopen_fold (inf := nautyInf) (level := level) h.ptnSize h.ptnVals k
  exact { h with
    ptnSize := hs
    ptnVals := hv
    ptnLast := by
      show ((List.range k).foldl (reopen nautyInf level) st.ptn)[n - 1]! ≤ 1
      rw [reopen_fold_le (by have := h.ptnLast; omega) k]
      exact h.ptnLast }

theorem reopen_succ (level k : Nat) (p : Array Nat) :
    (List.range (k + 1)).foldl (reopen nautyInf level) p =
      reopen nautyInf level ((List.range k).foldl (reopen nautyInf level) p) k := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem autos_pos_of_back {out : Search n} {p : VSet n × VSet n} (h : out.autos.back? = some p) :
    0 < out.autos.size := by
  rcases Nat.eq_zero_or_pos out.autos.size with h0 | h0
  · rw [Array.size_eq_zero_iff] at h0
    rw [h0] at h
    simp at h
  · exact h0

/-- A node call returning a short prune leaves a nonempty workspace. -/
theorem node_short_autos (first : Bool) (ctx : Ctx n) (inf tcLevel fuel level nc : Nat)
    (st : Search n) {target : Nat}
    (hcap : 0 < (node first ctx inf tcLevel fuel level nc st).2.wsCap)
    (he : (node first ctx inf tcLevel fuel level nc st).1 = .unwind target true) :
    0 < (node first ctx inf tcLevel fuel level nc st).2.autos.size := by
  rcases (node_origin first ctx inf tcLevel fuel level nc st he).admission hcap with h | h
  · exact autos_pos_of_back h.1
  · exact autos_pos_of_back h.1

/-- `DELELEMENT` on a set's words (a copy of `Fn/Refine/Step1.lean`'s `sp_setRep_erase`, which is
not imported here). -/
theorem setRep_eraseW {M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (h : SetRep ws M s)
    {v : Nat} (x : BitVec 64) (hx : x = ~~~bitAt (v % 64) &&& ws (v / 64)) :
    SetRep (fun w => if w = v / 64 then x else ws w) M (s.erase v) := by
  subst hx
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem]
  by_cases hw : u / 64 = v / 64
  · rw [_root_.if_pos hw, BitVec.getMsbD_and, BitVec.getMsbD_not,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huv : u = v
    · subst huv; simp
    · have : u % 64 ≠ v % 64 := fun h' => huv (by omega)
      simp [this, Ne.symm huv, Nat.mod_lt u (by decide : 64 > 0)]
  · rw [_root_.if_neg hw]
    have : u ≠ v := fun h' => hw (by rw [h'])
    simp [Ne.symm this]

end Track4Sweep
