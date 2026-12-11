import Candidate

/-! Compare the ordinary guarded SWAR candidate against the pinned stock Clight. -/

namespace NautyVerified.Optimization.StableCandidate
open NautyVerified.Source CompCert4Lean

open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Common.AST CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

private abbrev original := NautyVerified.Source.dense.locals

private def unchanged (id : Common.AST.ident) : Bool :=
  !(id == Candidate.dense.id.refine || id == Candidate.dense.id.refine1 || id == Candidate.dense.id.«naugraph:nv_popcount»)

private abbrev originalDefs := original.prog_defs.filter (unchanged ∘ Prod.fst)

private abbrev candidateDefs := Candidate.dense.locals.prog_defs.filter (unchanged ∘ Prod.fst)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
-- Every global definition apart from the refinement functions, the added
-- helper and the removed table is identical to its stock definition.
kernel_rfl unchanged_defs : candidateDefs = originalDefs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
kernel_rfl same_definition_order :
    Candidate.dense.locals.prog_defs.map Prod.fst = original.prog_defs.map Prod.fst

kernel_rfl same_public : Candidate.dense.locals.prog_public = original.prog_public

kernel_rfl same_layouts : Candidate.dense.locals.prog_types = original.prog_types
kernel_rfl same_entry : Candidate.dense.locals.prog_main = original.prog_main

kernel_rfl same_fresh : Candidate.dense.fresh = NautyVerified.Source.dense.fresh

kernel_rfl popcount_id :
    Candidate.dense.id.«naugraph:nv_popcount» = NautyVerified.Source.dense.id.«naugraph:bytecount»

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
kernel_rfl same_symbols :
    (globalenv Candidate.dense.locals).genv_genv.genv_symb = (globalenv original).genv_genv.genv_symb

end NautyVerified.Optimization.StableCandidate
