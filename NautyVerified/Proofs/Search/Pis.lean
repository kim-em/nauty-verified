import NautyVerified.Proofs.Search.Step

/-!
# The search state across a change of `nv_pis`

`nv_pis` (`E.pis`) is one of the search's fixed globals: `FixedG.pis` says it
holds plain bytes and is writable, which the harness's callback needs for
`nv_put_ints`, and the callback changes only it. `SearchAtG.unch_pis`: the
search state survives a change of `nv_pis` alone that keeps it `PisOk`;
`SearchAtG.chg_pis`: a search function may change it.
-/

namespace NautyVerified.Proofs.Search

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open NautyVerified NautyVerified.Logic NautyVerified.Program
open NautyVerified.Proofs.Dispatch (Ops DispatchRep)
open Hex.GraphIso.Nauty

/-- `env_ne` for a goal `¬ (· = E.y) E.x`. -/
macro "pis_ne" : tactic => `(tactic| ((try dsimp only); env_ne))

/-- Every entry of a list literal of `E`'s blocks is not `E.pis`. -/
macro "all_pis_ne" : tactic =>
  `(tactic| ((simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true,
      and_true]; repeat' constructor) <;> pis_ne))

section Generic

variable {ge : genv} [E : NautyEnv ge] {O : Ops}

theorem FixedG.unch_pis {D : DispatchRep ge O} {n : Nat} {m m' : mem} {S : SLoc}
    (h : FixedG D n m S) (hu : Unch m m' (· = E.pis)) (hp : IO.PisOk m' E.pis) :
    FixedG D n m' S := by
  obtain ⟨v1, f1⟩ := h.mininv
  obtain ⟨v2, f2⟩ := h.maxinv
  obtain ⟨v3, f3⟩ := h.invarg
  have h20 : ¬ (· = E.pis) E.dispatch := by pis_ne
  exact ⟨h.g.unch hu (by pis_ne), h.canong.unch hu (by pis_ne), h.orbits.unch hu (by pis_ne),
    h.stats.unch hu (by pis_ne), h.workspace.unch hu (by pis_ne), h.worktop.unch hu (by pis_ne),
    h.mm.unch hu (by pis_ne), h.nn.unch hu (by pis_ne), h.getcanon.unch hu (by pis_ne),
    h.digraph.unch hu (by pis_ne), h.writeautoms.unch hu (by pis_ne),
    h.domarkers.unch hu (by pis_ne), h.doschreier.unch hu (by pis_ne),
    h.tcLevel.unch hu (by pis_ne), h.invarproc.unch hu (by pis_ne),
    h.usernodeproc.unch hu (by pis_ne), h.userlevelproc.unch hu (by pis_ne),
    h.usercanonproc.unch hu (by pis_ne), h.userautomproc.unch hu (by pis_ne),
    h.dIsautom.unch hu h20, h.dTestcanlab.unch hu h20, h.dUpdatecan.unch hu h20,
    h.dRefine.unch hu h20, h.dRefine1.unch hu h20, h.dCheapautom.unch hu h20,
    h.dTargetcell.unch hu h20, hu.access _ _ _ _ (by pis_ne) h.kill,
    h.allocM.unch hu (by pis_ne), ⟨v1, f1.unch hu (by pis_ne)⟩, ⟨v2, f2.unch hu (by pis_ne)⟩,
    ⟨v3, f3.unch hu (by pis_ne)⟩, h.dFreedyn.unch hu h20, h.dCleanup.unch hu h20, hp⟩

theorem pis_mem_env : E.pis ∈ (envSearch : List block) := by simp

theorem pis_mem_blocksG {D : DispatchRep ge O} {S : SLoc} {gl : D.GLoc} {cl : D.CLoc} :
    E.pis ∈ S.blocksG D gl cl :=
  SLoc.mem_blocksG_of D (.inr (.inr (.inr (.inr (.inl pis_mem_env)))))

/-- `nv_pis` is one of the blocks a search function may change. -/
theorem SearchAtG.chg_pis {D : DispatchRep ge O} {n : Nat} {m : mem} {S : SLoc} {gl : D.GLoc}
    {cl : D.CLoc} {G : O.Gr n} {st : SearchState n (O.Canon n)} {pre nsp : Bool}
    (h : SearchAtG D m S gl cl G st pre nsp) : S.ChgG D gl cl E.pis := by
  have hd := h.lit
  exact ⟨pis_mem_blocksG, by sep_ne hd, by sep_ne hd⟩

/-- `SearchAtG` across a change of `nv_pis` alone, which leaves it `PisOk`. -/
theorem SearchAtG.unch_pis {D : DispatchRep ge O} {n : Nat} {m m' : mem} {S : SLoc}
    {gl : D.GLoc} {cl : D.CLoc} {G : O.Gr n} {st : SearchState n (O.Canon n)} {pre nsp : Bool}
    (h : SearchAtG D m S gl cl G st pre nsp) (hu : Unch m m' (· = E.pis))
    (hv : ∀ z, Mem.valid_block m z → Mem.valid_block m' z) (hp : IO.PisOk m' E.pis) :
    SearchAtG D m' S gl cl G st pre nsp := by
  have hd := h.lit
  have hP : ∀ y, y = E.pis → y ∈ envSearch := fun y hy => hy ▸ pis_mem_env
  have hD : ∀ z ∈ D.globs, ¬ (· = E.pis) z := fun z hz e =>
    h.globs_ne hz (.inr (.inr (.inr (.inr (hP E.pis rfl))))) e
  exact { h with
    fixed := h.fixed.unch_pis hu hp
    scalars := h.scalars.unch hu (by all_pis_ne)
    stats := h.stats.unch hu (by (try dsimp only); sep_ne hd)
    arrays := h.arrays.unch hu
      (by
        simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | pis_ne | ((try dsimp only); sep_ne hd))
      (fun z hz e => h.graph_ne hz (.inr (.inr (.inr (.inl (hP E.pis rfl))))) e)
      (fun z hz e => h.canon_ne hz (.inr (.inr (.inr (.inl (hP E.pis rfl))))) e)
    dyns := h.dyns.unch hu (by
      simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | pis_ne | ((try dsimp only); sep_ne hd) | exact hD _ D.wsP_mem | exact hD _ D.wsS_mem)
    work := (h.work.unch hu (fun z hz => hD z (D.wglobs_sub z hz)) ⟨by pis_ne, by pis_ne⟩
      (fun z hz e => h.work_not hz (e ▸ pis_mem_blocksG)) hv).1
    tables := h.tables.unch hu (by pis_ne) (by pis_ne) (by pis_ne) fun z hz _ => hD z hz }

end Generic

end NautyVerified.Proofs.Search
