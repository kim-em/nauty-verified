import NautyVerified.Build.SparseRTL
import NautyVerified.Build.DenseRTL
import NautyVerified.Build.SparseAllocationIndex
import NautyVerified.Build.SparseAllocation.Addgenerator
import NautyVerified.Build.SparseAllocation.Addpermutation
import NautyVerified.Build.SparseAllocation.Addpermutationunmarked
import NautyVerified.Build.SparseAllocation.AllocError
import NautyVerified.Build.SparseAllocation.Applyperm
import NautyVerified.Build.SparseAllocation.Breakout
import NautyVerified.Build.SparseAllocation.CheapautomSg
import NautyVerified.Build.SparseAllocation.Clearfreelists
import NautyVerified.Build.SparseAllocation.Clearvector
import NautyVerified.Build.SparseAllocation.Condaddgenerator
import NautyVerified.Build.SparseAllocation.Deleteunmarked
import NautyVerified.Build.SparseAllocation.Delpermnode
import NautyVerified.Build.SparseAllocation.Doref
import NautyVerified.Build.SparseAllocation.Dumpschreier
import NautyVerified.Build.SparseAllocation.EmitGenerator
import NautyVerified.Build.SparseAllocation.Expandschreier
import NautyVerified.Build.SparseAllocation.ExtraAutom
import NautyVerified.Build.SparseAllocation.ExtraLevel
import NautyVerified.Build.SparseAllocation.Filterschreier
import NautyVerified.Build.SparseAllocation.Findpermutation
import NautyVerified.Build.SparseAllocation.Firstpathnode0
import NautyVerified.Build.SparseAllocation.Firstterminal
import NautyVerified.Build.SparseAllocation.Fmperm
import NautyVerified.Build.SparseAllocation.Fmptn
import NautyVerified.Build.SparseAllocation.Freeschreier
import NautyVerified.Build.SparseAllocation.Getorbits
import NautyVerified.Build.SparseAllocation.Getorbitsmin
import NautyVerified.Build.SparseAllocation.Grouporder
import NautyVerified.Build.SparseAllocation.Initschreier
import NautyVerified.Build.SparseAllocation.Itos
import NautyVerified.Build.SparseAllocation.Longprune
import NautyVerified.Build.SparseAllocation.Maketargetcell
import NautyVerified.Build.SparseAllocation.NautilCheck
import NautyVerified.Build.SparseAllocation.NautilFreedyn
import NautyVerified.Build.SparseAllocation.Nauty
import NautyVerified.Build.SparseAllocation.NautyCheck
import NautyVerified.Build.SparseAllocation.NautyFreedyn
import NautyVerified.Build.SparseAllocation.NautyZalloc
import NautyVerified.Build.SparseAllocation.Newgroup
import NautyVerified.Build.SparseAllocation.Newpermnode
import NautyVerified.Build.SparseAllocation.Newschreier
import NautyVerified.Build.SparseAllocation.Nextelement
import NautyVerified.Build.SparseAllocation.NvPutCore
import NautyVerified.Build.SparseAllocation.Orbjoin
import NautyVerified.Build.SparseAllocation.Othernode0
import NautyVerified.Build.SparseAllocation.Permset
import NautyVerified.Build.SparseAllocation.Processnode
import NautyVerified.Build.SparseAllocation.Pruneset
import NautyVerified.Build.SparseAllocation.Putstring
import NautyVerified.Build.SparseAllocation.RanInit
import NautyVerified.Build.SparseAllocation.RanInit2
import NautyVerified.Build.SparseAllocation.RanInitTime
import NautyVerified.Build.SparseAllocation.RanNextran
import NautyVerified.Build.SparseAllocation.Recover
import NautyVerified.Build.SparseAllocation.SchreierCheck
import NautyVerified.Build.SparseAllocation.SchreierFails
import NautyVerified.Build.SparseAllocation.SchreierFreedyn
import NautyVerified.Build.SparseAllocation.SchreierGens
import NautyVerified.Build.SparseAllocation.Shortprune
import NautyVerified.Build.SparseAllocation.Sortparallel
import NautyVerified.Build.SparseAllocation.Writegroupsize
import NautyVerified.Build.SparseAllocation.Writemarker
import NautyVerified.Build.SparseAllocation.Writeperm

/-! Share certificates for identical retained RTL bodies between the dense and sparse harnesses. -/

namespace NautyVerified.Build.DenseAllocations

open Lean Elab Command CompCert4Lean Backend Common.AST

/-- Public certificate namespace for a dense C function. The linked RTL
qualifies translation-unit-local names, e.g. `naugraph:bestcell`. -/
def certificateName (key : Name) : Name :=
  `NautyVerified.Build.DenseAllocations ++ Name.mkSimple ((key.getString!.splitOn ":").getLast!)

/- Locate sparse certificates by RTL body. A kernel-checked source equation
links each matching dense global to the precise input of the reused proof. -/
run_cmd
  let saved ← liftCoreM SparseAllocationIndex.certificates
  let mut byBody : Std.HashMap Expr Name := {}
  for (i, g) in sparseRTL.live.prog_defs do
    let .Gfun (.Internal f) := g | continue
    let key := Source.nameLookup Source.sparse.names i
    if let some cert := saved.find? (SparseAllocationIndex.globalPrefix ++ key) then
      byBody := byBody.insert (toExpr f) cert
  for (i, g) in denseRTL.live.prog_defs do
    let .Gfun (.Internal f) := g | continue
    let some cert := byBody[toExpr f]? | continue
    let key := Source.nameLookup Source.dense.names i
    let dest := certificateName key
    let src := Source.rootIdent (`NautyVerified.Build.denseRTL.live.global ++ key)
    let rtl ← liftCoreM <| SparseAllocationIndex.member cert `rtl
    Source.addKernelRfl (dest ++ `rtl_eq) (← Source.elabType (← `($src = .Gfun (.Internal $rtl))))
    for field in [`rtl, `types, `allocated, `regalloc_eq, `validator_accepts, `transf_eq] do
      let original ← resolveGlobalConstNoOverloadCore (cert ++ field)
      modifyEnv fun env => addAlias env (dest ++ field) original

end NautyVerified.Build.DenseAllocations
