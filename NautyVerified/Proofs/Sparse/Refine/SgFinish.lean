import NautyVerified.Proofs.Sparse.Refine.SgPost
import NautyVerified.Proofs.Sparse.Refine.Code

/-!
# `refine_sg`'s call of `refine_sg_pure` and the copy back

`wp_callCopy`: `longcode = refine_sg_pure(&nv_sg_arg); *numcells = nv_sg_arg.numcells;
vmark1_val = nv_sg_arg.mv1; vmark2_val = nv_sg_arg.mv2; *code = CLEANUP(longcode);`
leaves the main loop's result in memory (`Mem`, through `Mem.ofWrites`), from
`refine_sg_pure`'s contract (`funSpecB`) and `RunHex`.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source NautyVerified.Proofs.Sparse
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Spec.SortC (iterF)

attribute [local instance] NautyEnv.sparse

local notation "N" => Block.nvSgArg

theorem Ok.nS {n : Nat} {L : Loc} (hok : Ok n L) {z : block} (h : z ∈ L.rblocks) :
    ¬ (L.writes z ∨ z = N) := fun e => e.elim (hok.rw z h) (hok.sgr z h)

/-- `Mem` after a change of `refine_sg`'s written blocks and `nv_sg_arg` that keeps every
block's permissions, given the new contents. -/
theorem Mem.ofWrites {n : Nat} {m m' : mem} {L : Loc} {G : Hex.SparseGraph n} {t t' : RefineSt n}
    {S S' : Scr} (hok : Ok n L) (hm : Mem m L G t S)
    (hu : Unch m m' (fun z => L.writes z ∨ z = N)) (hk : Alloc.KeepA m m')
    (lab : ArrayAt m' .Mint32 L.bl L.lb (ints t'.lab) n)
    (ptn : ArrayAt m' .Mint32 L.bp L.pb (ints t'.ptn) n)
    (nc : ArrayAt m' .Mint32 L.bn L.nb (fun _ => .Vint (ir t'.numcells)) 1)
    (act : ArrayAt m' .Mint64 L.ba L.ab (longs S'.aw) L.M)
    (actRep : Spec.SetRep (fun w => bv64 (S'.aw w)) L.M t'.active)
    (code : ∃ kv, ArrayAt m' .Mint32 L.bk L.kb kv 1)
    (w1 : ArrayAt m' .Mint32 L.b1 0 S'.w1 L.c1) (w2 : ArrayAt m' .Mint32 L.b2 0 S'.w2 L.c2)
    (w3 : ArrayAt m' .Mint32 L.b3 0 (ints S'.w3) n) (hi : W3Hi m' L n)
    (w4 : ArrayAt m' .Mint32 L.b4 0 S'.w4 L.c4)
    (v1 : Mem.load .Mint16signed m' Block.vmark1Val (zOfInt 0) = some (.Vint (ir S'.st1)))
    (s1 : 1 ≤ S'.st1 ∧ S'.st1 ≤ 32000)
    (a1 : ArrayAt m' .Mint16signed L.mb1 0 (markVals S'.mk1) L.mc1)
    (b1 : ∀ i < L.mc1, 0 ≤ S'.mk1 i ∧ S'.mk1 i ≤ S'.st1)
    (v2 : Mem.load .Mint16signed m' Block.vmark2Val (zOfInt 0) = some (.Vint (ir S'.st2)))
    (s2 : 1 ≤ S'.st2 ∧ S'.st2 ≤ 32000)
    (a2 : ArrayAt m' .Mint16signed L.mb2 0 (markVals S'.mk2) L.mc2)
    (b2 : ∀ i < L.mc2, 0 ≤ S'.mk2 i ∧ S'.mk2 i ≤ S'.st2) :
    Mem m' L G t' S' where
  graph := hm.graph.unch hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
    (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
  lab := lab
  ptn := ptn
  nc := nc
  act := act
  actRep := actRep
  code := code
  d1 := hm.d1.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d2 := hm.d2.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d3 := hm.d3.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  d4 := hm.d4.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks])) fun _ => hk _
  w1 := w1
  w2 := w2
  w3 := w3
  hi := hi
  w4 := w4
  k1 :=
    { dyn := hm.k1.dyn.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
        fun _ => hk _
      valLd := v1
      valW := ⟨fun z hz => (hk _).perm z _ (hm.k1.valW.1 z hz), hm.k1.valW.2⟩
      val1 := s1.1
      val32 := s1.2
      arr := a1
      bounds := b1
      bval := hm.k1.bval }
  k2 :=
    { dyn := hm.k2.dyn.keep hu (hok.nS (by simp [Loc.rblocks])) (hok.nS (by simp [Loc.rblocks]))
        fun _ => hk _
      valLd := v2
      valW := ⟨fun z hz => (hk _).perm z _ (hm.k2.valW.1 z hz), hm.k2.valW.2⟩
      val1 := s2.1
      val32 := s2.2
      arr := a2
      bounds := b2
      bval := hm.k2.bval }
  bit := fun q hq => by
    rw [hu.load _ _ _ (hok.nS (z := Block.bit) (by simp [Loc.rblocks]))]; exact hm.bit q hq
  left := fun q hq => by
    erw [hu.load _ _ _ (hok.nS (z := (NautyEnv.leftbit : block)) (by simp [Loc.rblocks]))]
    exact hm.left q hq

end NautyVerified.Proofs.Sparse.Refine
