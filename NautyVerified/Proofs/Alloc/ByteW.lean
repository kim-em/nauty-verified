import NautyVerified.Logic.AgreesArr
import NautyVerified.Logic.SameContents

/-!
# Footprint writes are plain

`agreesB_of_writeAll`: a footprint call's result memory (`writeAll`, up to
`SameContents.Same`) is `AgreesB` with its entry memory: `writeAll` stores plain bytes only.
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers CompCert4Lean.Lib.Maps
open NautyVerified NautyVerified.Logic
open NautyVerified.Hybrid.Footprint (Agrees AgreesB)

/-- A `storebytes` of plain bytes writes only plain bytes. -/
theorem byteW_storebytes {m m' : mem} {b : block} {o : Z} {ys : List byte}
    (e : Mem.storebytes m b o (ys.map memval.Byte) = some m') : Hybrid.Footprint.ByteW m m' := by
  intro b' z
  rw [Mem.storebytes_mem_contents _ _ _ _ _ e]
  by_cases eb : b' = b
  · subst eb
    rw [PMap.gss]
    by_cases hin : ZArith.BinInt.Z.le o z ∧
        ZArith.BinInt.Z.lt z (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat (ys.map memval.Byte).length))
    · have hplain : ∀ x ∈ ys.map memval.Byte, ∃ y, x = memval.Byte y := fun x hx =>
        let ⟨y, _, hy⟩ := List.mem_map.1 hx; ⟨y, hy.symm⟩
      exact .inr (hplain _ (Mem.setN_in _ _ _ _ hin))
    · refine .inl (Mem.setN_other _ _ _ _ fun r hr eq => ?_)
      subst eq
      exact hin hr
  · exact .inl (by rw [PMap.gso _ _ eb])

/-- A footprint's `writeAll` writes only plain bytes. -/
theorem byteW_writeAll : ∀ {m : mem} {ls : List Hybrid.Footprint.Loc} {outs : List (List byte)}
    {m' : mem}, Hybrid.Footprint.writeAll m ls outs = some m' → Hybrid.Footprint.ByteW m m'
  | _, [], [], _, e => by
    simp only [Hybrid.Footprint.writeAll, Option.some.injEq] at e; subst e
    exact Hybrid.Footprint.ByteW.refl _
  | m, l :: ls, out :: outs, m', e => by
    simp only [Hybrid.Footprint.writeAll] at e
    split at e
    · split at e
      · split at e
        · rename_i m₁ hs
          exact (byteW_storebytes hs).trans (byteW_writeAll e)
        · cases e
      · cases e
    · exact byteW_writeAll e
  | _, [], _ :: _, _, e => by simp [Hybrid.Footprint.writeAll] at e
  | _, _ :: _, [], _, e => by simp [Hybrid.Footprint.writeAll] at e

/-- A footprint call's result memory, up to `Same`: `AgreesB` with the entry memory. -/
theorem agreesB_of_writeAll {m m' m'' : mem} {ls : List Hybrid.Footprint.Loc}
    {outs : List (List byte)} (e : Hybrid.Footprint.writeAll m ls outs = some m'')
    (hs : Hybrid.SameContents.Same m' m'') : AgreesB m ls m' := by
  have ha := Hybrid.Footprint.writeAll_agrees e
  have hb := byteW_writeAll e
  refine ⟨⟨hs.access.trans ha.access, hs.next.trans ha.next, fun b o h => ?_⟩, fun b z => ?_⟩
  · exact (hs.contents b o).trans (ha.outside b o h)
  · rcases hb b z with h | h
    · exact .inl ((hs.contents b z).trans h)
    · exact .inr (by rw [hs.contents b z]; exact h)

end NautyVerified.Proofs.Alloc
