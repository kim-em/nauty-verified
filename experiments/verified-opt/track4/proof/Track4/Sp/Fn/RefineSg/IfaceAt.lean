import Track4.Sp.Fn.RefineSg.Iface

/-!
# `SegPick` / `SegTrivial` at a trivial-pass entry `e` (sparse iteration 7)

In the sparse ELF of iteration 7 the pick enters the trivial pass at `t3s_tp950` (`0x40deda`,
sparse F) instead of gcc's 770. `SegPickAt e` / `SegTrivialAt SI e`: `SegPick` / `SegTrivial`
with `sA 770` replaced by `e` (`segPick_eq`, `segTrivial_eq`: the old ones at `e = sA 770`).
(A separate file, so that adding them does not rebuild everything importing `Iface`.)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

/-- `SegPick` with the trivial exit at `e`. -/
def SegPickAt (e : Int64) : Prop :=
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData),
    Fixed t P → Head t P st V s →
    Eventually (step1 sparseProg.toExecutable)
      (fun s' =>
        (s'.pc = sA 692 ∧ P.n ≤ st.numcells ∧ ∃ V', FinEntry t P st V' s'.data) ∨
        (st.numcells < P.n ∧
          ∃ V', PassIn t P (preSplit (Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st) st)
              st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]! V' s'.data ∧
            ((s'.pc = e ∧
                st.ptn[st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]!]! ≤
                  P.level) ∨
             (s'.pc = sA 443 ∧
                P.level <
                  st.ptn[st.queue[Hex.GraphIso.Nauty.Sparse.RefineSt.position P.level st]!]! ∧
               s'.data.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V'.st1 + 1)))))
      ⟨s, sA 335⟩

/-- `SegTrivial` entered at `e`. -/
def SegTrivialAt (SortintsSpec : Prop) (e : Int64) : Prop :=
  SortintsSpec →
  ∀ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (s : MachineData)
    (os : OS) (Q : Proc → Prop),
    Fixed t P → PassIn t P st split V s → st.ptn[split]! ≤ P.level →
    let r := Hex.GraphIso.Nauty.Sparse.splitSingleton P.g P.level split (withScrX st V.w3)
    (∀ V' s', PassEnd t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 683⟩, os, none⟩) →
    (∀ V' s', BotIn t P r V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', sA 686⟩, os, none⟩) →
    Eventually (Proc.step sparseImage) Q ⟨⟨s, e⟩, os, none⟩

theorem segPick_eq : SegPick = SegPickAt (sA 770) := rfl

theorem segTrivial_eq (SI : Prop) : SegTrivial SI = SegTrivialAt SI (sA 770) := rfl

end Track4.Sp.Fn.RefineSg
