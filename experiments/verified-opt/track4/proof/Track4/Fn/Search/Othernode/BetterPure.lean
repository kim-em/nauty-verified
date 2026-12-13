import Track4.Fn.Search.Othernode.BetterStats
import Track4.Fn.Search.Othernode.BetterSeg

/-!
# `othernode0`: the better leaf's state equations (pure)

`obetSt level sr st` against `obcuSt level st` (the state after the `statsblk` stores):
`SInv`, the statics (`oinstB`), the `statsblk`, the untouched arrays.
-/

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Search
open Hex.GraphIso.Nauty (Search)

theorem obetSt_sinv {n : Nat} (level sr : Nat) (st : Search n) (hi : SInv st)
    (hl : level < 2 ^ 31) (hln : level ≤ n) (hsr : sr ≤ n) : SInv (obetSt level sr st) := by
  have hi1 : SInv (if level > st.maxlevel then { st with maxlevel := level } else st) := by
    split
    · exact { hi with maxlevelLe := hln }
    · exact hi
  unfold obetSt
  generalize (if level > st.maxlevel then { st with maxlevel := level } else st) = st1 at hi1
  unfold Hex.GraphIso.Nauty.install
  obtain ⟨a1, _, a3, a4, a5, _, _, _, _, _, a11, a12⟩ := hi1.scalars
  exact { hi1 with
    codesSmall := fun j hj => ⟨(hi1.codesSmall j hj).1,
      (codes_set hi1.rest (by decide : Hex.GraphIso.Nauty.codeSentinel < 32768)).2 j hj⟩
    samerows := hsr
    canonlabSize := hi1.labSize
    canoncodeSize := by simp only [Array.size_set!]; exact hi1.canoncodeSize
    scalars := ⟨a1, by omega, a3, a4, a5, (by first | omega | (dsimp only; omega) | (dsimp only; simp only [Int.ofNat_eq_coe]; omega)), (by first | omega | (dsimp only; omega) | (dsimp only; simp only [Int.ofNat_eq_coe]; omega)), (by first | omega | (dsimp only; omega) | (dsimp only; simp only [Int.ofNat_eq_coe]; omega)), (by first | omega | (dsimp only; omega) | (dsimp only; simp only [Int.ofNat_eq_coe]; omega)), by omega,
      a11, a12⟩ }

theorem obet_bss {n : Nat} (S : SLoc) (st : Search n) (nsp : Bool) (head : BitVec 64)
    (fr : NautyF → Int) (level sr : Nat) :
    oinstB (bssOf S n (obcuSt level st) nsp head fr) level (sr : Int) =
      bssOf S n (obetSt level sr st) nsp head fr := by
  unfold obetSt obcuSt Hex.GraphIso.Nauty.install
  split <;> (funext g; cases g <;> rfl)

theorem obet_stats {n : Nat} (p : BitVec 64) (st : Search n) (pre : Bool) (level sr : Nat) :
    StatsAt p (obetSt level sr st) pre = StatsAt p (obcuSt level st) pre := by
  unfold obetSt obcuSt Hex.GraphIso.Nauty.install
  split <;> rfl

theorem obet_arrx {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (level sr : Nat) : OArrX S ctx (obetSt level sr st) = OArrX S ctx (obcuSt level st) := by
  unfold obetSt obcuSt Hex.GraphIso.Nauty.install
  split <;> rfl

theorem obet_fields {n : Nat} (st : Search n) (level sr : Nat) :
    (obetSt level sr st).lab = (obcuSt level st).lab ∧
    (obetSt level sr st).canong = (obcuSt level st).canong ∧
    (obetSt level sr st).samerows = sr ∧
    (obetSt level sr st).canonlab = (obcuSt level st).lab ∧
    (obetSt level sr st).canoncode =
      (obcuSt level st).canoncode.set! (level + 1) Hex.GraphIso.Nauty.codeSentinel ∧
    (obcuSt level st).samerows = st.samerows ∧ (obcuSt level st).lab = st.lab := by
  unfold obetSt obcuSt Hex.GraphIso.Nauty.install
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Track4.Search.Othernode
