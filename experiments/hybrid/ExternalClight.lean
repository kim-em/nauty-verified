import ExternalTarget
import SameCalls
import NautyVerified.Statement.DenseOf
import NautyVerified.Proofs.Top.Nauty

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

set_option maxRecDepth 100000

open CompCert4Lean Cfrontend Clight Ctypes Common.AST Common.Events Common.Globalenvs
open Common.Smallstep Common.ExternalCalls Common.Values NautyVerified.Logic
open NautyVerified.Proofs.Nextelement NautyVerified.Hybrid.SameContents

private abbrev originalProgram := program_of_program Source.dense.locals
private abbrev changedProgram := program_of_program externalSource

private def leafDecl : Clight.fundef := externalDecl leafFunction Source.dense.fn.nextelement
private def cellsDecl : Clight.fundef := externalDecl cellsFunction Source.dense.fn.refine_cells
private def trivDecl : Clight.fundef := externalDecl trivFunction Source.dense.fn.refine_trivial
private def bcDecl : Clight.fundef := externalDecl bcFunction Source.dense.fn.bestcell_core
private def iaDecl : Clight.fundef := externalDecl iaFunction Source.dense.fn.isautom_core
private def rcDecl : Clight.fundef := externalDecl rcFunction Source.dense.fn.refine_core
private def psDecl : Clight.fundef := externalDecl psFunction Source.dense.fn.permset_core
private def puDecl : Clight.fundef := externalDecl puFunction Source.dense.fn.nv_put_core
private def caDecl : Clight.fundef := externalDecl caFunction Source.dense.fn.cheapautom

private noncomputable def changedFun : Clight.fundef → Clight.fundef
  | .External ef ts ty cc => .External ef ts ty cc
  | .Internal fn => by
    classical
    exact if fn = Source.dense.fn.nextelement then leafDecl
      else if fn = Source.dense.fn.refine_cells then cellsDecl
      else if fn = Source.dense.fn.refine_trivial then trivDecl
      else if fn = Source.dense.fn.bestcell_core then bcDecl
      else if fn = Source.dense.fn.isautom_core then iaDecl
      else if fn = Source.dense.fn.refine_core then rcDecl
      else if fn = Source.dense.fn.permset_core then psDecl
      else if fn = Source.dense.fn.nv_put_core then puDecl
      else if fn = Source.dense.fn.cheapautom then caDecl else .Internal fn

-- The parameter identifiers distinguish this function among the fixed globals.
-- The state translation itself compares the entire internal function.
private def identifiesLeaf : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.nextelement.fn_params.map Prod.fst)
  | _ => false

private abbrev originalLeaf : ident × globdef Clight.fundef type :=
  (Source.dense.id.nextelement, .Gfun (.Internal Source.dense.fn.nextelement))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem leafShape_unique :
    originalProgram.prog_defs.filter (identifiesLeaf ∘ Prod.snd) = [originalLeaf] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem leafIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.nextelement) = [originalLeaf] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.nextelement) : g = originalLeaf := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.nextelement) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (leafIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.nextelement) : id = Source.dense.id.nextelement := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.nextelement : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesLeaf ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (leafShape_unique ▸ h))

-- `refine_cells`, `refine_trivial` and `bestcell_core` all take one parameter `a`;
-- their locals distinguish them.
private def identifiesCells : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_cells.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_cells.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_cells.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalCells : ident × globdef Clight.fundef type :=
  (Source.dense.id.refine_cells, .Gfun (.Internal Source.dense.fn.refine_cells))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem cellsShape_unique :
    originalProgram.prog_defs.filter (identifiesCells ∘ Prod.snd) = [originalCells] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem cellsIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_cells) = [originalCells] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_cells_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.refine_cells) : g = originalCells := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_cells) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (cellsIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_cells_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.refine_cells) : id = Source.dense.id.refine_cells := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.refine_cells : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesCells ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (cellsShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem cells_ne_leaf : Source.dense.fn.refine_cells ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

private def identifiesTriv : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_trivial.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalTriv : ident × globdef Clight.fundef type :=
  (Source.dense.id.refine_trivial, .Gfun (.Internal Source.dense.fn.refine_trivial))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem trivShape_unique :
    originalProgram.prog_defs.filter (identifiesTriv ∘ Prod.snd) = [originalTriv] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem trivIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_trivial) = [originalTriv] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_triv_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.refine_trivial) : g = originalTriv := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_trivial) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (trivIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_triv_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.refine_trivial) : id = Source.dense.id.refine_trivial := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.refine_trivial : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesTriv ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (trivShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem triv_ne_leaf : Source.dense.fn.refine_trivial ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem triv_ne_cells : Source.dense.fn.refine_trivial ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

private def identifiesBc : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.bestcell_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalBc : ident × globdef Clight.fundef type :=
  (Source.dense.id.bestcell_core, .Gfun (.Internal Source.dense.fn.bestcell_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcShape_unique :
    originalProgram.prog_defs.filter (identifiesBc ∘ Prod.snd) = [originalBc] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bcIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.bestcell_core) = [originalBc] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_bc_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.bestcell_core) : g = originalBc := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.bestcell_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (bcIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_bc_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.bestcell_core) : id = Source.dense.id.bestcell_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.bestcell_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesBc ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (bcShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bc_ne_leaf : Source.dense.fn.bestcell_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bc_ne_cells : Source.dense.fn.bestcell_core ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem bc_ne_triv : Source.dense.fn.bestcell_core ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

-- `isautom_core` takes `g, perm, digraph, m, n`, as its wrapper `isautom` does; their locals
-- distinguish them.
private def identifiesIa : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.isautom_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.isautom_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.isautom_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalIa : ident × globdef Clight.fundef type :=
  (Source.dense.id.isautom_core, .Gfun (.Internal Source.dense.fn.isautom_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem iaShape_unique :
    originalProgram.prog_defs.filter (identifiesIa ∘ Prod.snd) = [originalIa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem iaIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.isautom_core) = [originalIa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ia_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.isautom_core) : g = originalIa := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.isautom_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (iaIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ia_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.isautom_core) : id = Source.dense.id.isautom_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.isautom_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesIa ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (iaShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_ne_leaf : Source.dense.fn.isautom_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_ne_cells : Source.dense.fn.isautom_core ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_ne_triv : Source.dense.fn.isautom_core ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ia_ne_bc : Source.dense.fn.isautom_core ≠ Source.dense.fn.bestcell_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

-- `refine_core` takes `r`, a `struct nv_ref *`.
private def identifiesRc : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.refine_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.refine_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.refine_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalRc : ident × globdef Clight.fundef type :=
  (Source.dense.id.refine_core, .Gfun (.Internal Source.dense.fn.refine_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rcShape_unique :
    originalProgram.prog_defs.filter (identifiesRc ∘ Prod.snd) = [originalRc] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rcIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_core) = [originalRc] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_rc_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.refine_core) : g = originalRc := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.refine_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (rcIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_rc_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.refine_core) : id = Source.dense.id.refine_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.refine_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesRc ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (rcShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_ne_leaf : Source.dense.fn.refine_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_ne_cells : Source.dense.fn.refine_core ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_ne_triv : Source.dense.fn.refine_core ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_ne_bc : Source.dense.fn.refine_core ≠ Source.dense.fn.bestcell_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem rc_ne_ia : Source.dense.fn.refine_core ≠ Source.dense.fn.isautom_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

-- `permset_core` takes `set1`, `set2`, `m`, `n` and `perm`.
private def identifiesPs : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.permset_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.permset_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.permset_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalPs : ident × globdef Clight.fundef type :=
  (Source.dense.id.permset_core, .Gfun (.Internal Source.dense.fn.permset_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem psShape_unique :
    originalProgram.prog_defs.filter (identifiesPs ∘ Prod.snd) = [originalPs] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem psIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.permset_core) = [originalPs] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ps_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.permset_core) : g = originalPs := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.permset_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (psIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ps_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.permset_core) : id = Source.dense.id.permset_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.permset_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesPs ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (psShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_leaf : Source.dense.fn.permset_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_cells : Source.dense.fn.permset_core ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_triv : Source.dense.fn.permset_core ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_bc : Source.dense.fn.permset_core ≠ Source.dense.fn.bestcell_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_ia : Source.dense.fn.permset_core ≠ Source.dense.fn.isautom_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ps_ne_rc : Source.dense.fn.permset_core ≠ Source.dense.fn.refine_core := by
  intro h
  have := congrArg (fun f : function => f.fn_params.map Prod.fst) h
  revert this
  decide +kernel

-- The dense `nv_put_core` takes `a`, `n`, `j`, `pos` and `buf`.
private def identifiesPu : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.nv_put_core.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalPu : ident × globdef Clight.fundef type :=
  (Source.dense.id.nv_put_core, .Gfun (.Internal Source.dense.fn.nv_put_core))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem puShape_unique :
    originalProgram.prog_defs.filter (identifiesPu ∘ Prod.snd) = [originalPu] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem puIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.nv_put_core) = [originalPu] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_pu_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.nv_put_core) : g = originalPu := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.nv_put_core) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (puIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_pu_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.nv_put_core) : id = Source.dense.id.nv_put_core := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.nv_put_core : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesPu ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (puShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_leaf : Source.dense.fn.nv_put_core ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_cells : Source.dense.fn.nv_put_core ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_triv : Source.dense.fn.nv_put_core ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_bc : Source.dense.fn.nv_put_core ≠ Source.dense.fn.bestcell_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_ia : Source.dense.fn.nv_put_core ≠ Source.dense.fn.isautom_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_rc : Source.dense.fn.nv_put_core ≠ Source.dense.fn.refine_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem pu_ne_ps : Source.dense.fn.nv_put_core ≠ Source.dense.fn.permset_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

-- `cheapautom` takes `ptn`, `level`, `digraph` and `n`.
private def identifiesCa : globdef Clight.fundef type → Bool
  | .Gfun (.Internal fn) =>
    (fn.fn_params.map Prod.fst) == (Source.dense.fn.cheapautom.fn_params.map Prod.fst) &&
    (fn.fn_vars.map Prod.fst) == (Source.dense.fn.cheapautom.fn_vars.map Prod.fst) &&
    (fn.fn_temps.map Prod.fst) == (Source.dense.fn.cheapautom.fn_temps.map Prod.fst)
  | _ => false

private abbrev originalCa : ident × globdef Clight.fundef type :=
  (Source.dense.id.cheapautom, .Gfun (.Internal Source.dense.fn.cheapautom))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem caShape_unique :
    originalProgram.prog_defs.filter (identifiesCa ∘ Prod.snd) = [originalCa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem caIdent_unique :
    originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.cheapautom) = [originalCa] := rfl

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ca_def {g} (mem : g ∈ originalProgram.prog_defs)
    (id : g.1 = Source.dense.id.cheapautom) : g = originalCa := by
  have h : g ∈ originalProgram.prog_defs.filter (fun g => g.1 == Source.dense.id.cheapautom) :=
    List.mem_filter.mpr ⟨mem, by simp [id]⟩
  exact List.mem_singleton.mp (caIdent_unique ▸ h)

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem selected_ca_fun {id} {fn : function}
    (mem : (id, Gfun (.Internal fn)) ∈ originalProgram.prog_defs)
    (same : fn = Source.dense.fn.cheapautom) : id = Source.dense.id.cheapautom := by
  subst fn
  have h : (id, Gfun (Ctypes.Internal Source.dense.fn.cheapautom : Clight.fundef)) ∈
      originalProgram.prog_defs.filter (identifiesCa ∘ Prod.snd) :=
    List.mem_filter.mpr ⟨mem, by rfl⟩
  exact congrArg Prod.fst (List.mem_singleton.mp (caShape_unique ▸ h))

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_leaf : Source.dense.fn.cheapautom ≠ Source.dense.fn.nextelement := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_cells : Source.dense.fn.cheapautom ≠ Source.dense.fn.refine_cells := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_triv : Source.dense.fn.cheapautom ≠ Source.dense.fn.refine_trivial := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_bc : Source.dense.fn.cheapautom ≠ Source.dense.fn.bestcell_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_ia : Source.dense.fn.cheapautom ≠ Source.dense.fn.isautom_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_rc : Source.dense.fn.cheapautom ≠ Source.dense.fn.refine_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_ps : Source.dense.fn.cheapautom ≠ Source.dense.fn.permset_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem ca_ne_pu : Source.dense.fn.cheapautom ≠ Source.dense.fn.nv_put_core := by
  intro h
  have := congrArg (fun f : function => f.fn_temps.map Prod.fst) h
  revert this
  decide +kernel

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem externalized_eq :
    transform_program changedFun originalProgram = changedProgram := by
  classical
  change CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main =
    CompCert4Lean.Common.AST.program.mk _ originalProgram.prog_public originalProgram.prog_main
  congr 1
  change List.map (transform_program_globdef changedFun) originalProgram.prog_defs =
    List.map (fun (id, gd) => (id, replaced id leafDecl cellsDecl trivDecl bcDecl iaDecl rcDecl psDecl puDecl caDecl gd)) originalProgram.prog_defs
  apply List.map_congr_left
  intro g mem
  by_cases key : g.1 = Source.dense.id.nextelement
  · have selected := selected_def mem key
    subst g
    simp [transform_program_globdef, changedFun, replaced]
  · by_cases key' : g.1 = Source.dense.id.refine_cells
    · have selected := selected_cells_def mem key'
      subst g
      simp [transform_program_globdef, changedFun, replaced, cells_ne_leaf, key]
    · by_cases key'' : g.1 = Source.dense.id.refine_trivial
      · have selected := selected_triv_def mem key''
        subst g
        simp [transform_program_globdef, changedFun, replaced, triv_ne_leaf, triv_ne_cells, key, key']
      · by_cases key3 : g.1 = Source.dense.id.bestcell_core
        · have selected := selected_bc_def mem key3
          subst g
          simp [transform_program_globdef, changedFun, replaced, bc_ne_leaf, bc_ne_cells, bc_ne_triv,
            key, key', key'']
        · by_cases key4 : g.1 = Source.dense.id.isautom_core
          · have selected := selected_ia_def mem key4
            subst g
            simp [transform_program_globdef, changedFun, replaced, ia_ne_leaf, ia_ne_cells, ia_ne_triv,
              ia_ne_bc, key, key', key'', key3]
          · by_cases key5 : g.1 = Source.dense.id.refine_core
            · have selected := selected_rc_def mem key5
              subst g
              simp [transform_program_globdef, changedFun, replaced, rc_ne_leaf, rc_ne_cells, rc_ne_triv,
                rc_ne_bc, rc_ne_ia, key, key', key'', key3, key4]
            · by_cases key6 : g.1 = Source.dense.id.permset_core
              · have selected := selected_ps_def mem key6
                subst g
                simp [transform_program_globdef, changedFun, replaced, ps_ne_leaf, ps_ne_cells, ps_ne_triv,
                  ps_ne_bc, ps_ne_ia, ps_ne_rc, key, key', key'', key3, key4, key5]
              · by_cases key7 : g.1 = Source.dense.id.nv_put_core
                · have selected := selected_pu_def mem key7
                  subst g
                  simp [transform_program_globdef, changedFun, replaced, pu_ne_leaf, pu_ne_cells, pu_ne_triv,
                    pu_ne_bc, pu_ne_ia, pu_ne_rc, pu_ne_ps, key, key', key'', key3, key4, key5, key6]
                · by_cases key8 : g.1 = Source.dense.id.cheapautom
                  · have selected := selected_ca_def mem key8
                    subst g
                    simp [transform_program_globdef, changedFun, replaced, ca_ne_leaf, ca_ne_cells, ca_ne_triv, ca_ne_bc, ca_ne_ia, ca_ne_rc, ca_ne_ps, ca_ne_pu, key, key', key'', key3, key4, key5, key6, key7]
                  · obtain ⟨id, gd⟩ := g
                    cases gd with
                    | Gvar v =>
                      simp [transform_program_globdef, replaced, key, key', key'', key3, key4, key5, key6, key7, key8]
                    | Gfun f =>
                      cases f with
                      | External =>
                        simp [transform_program_globdef, changedFun, replaced, key, key', key'', key3, key4, key5,
                          key6, key7, key8]
                      | Internal fn =>
                        have other : fn ≠ Source.dense.fn.nextelement :=
                          fun same => key (selected_fun mem same)
                        have other' : fn ≠ Source.dense.fn.refine_cells :=
                          fun same => key' (selected_cells_fun mem same)
                        have other'' : fn ≠ Source.dense.fn.refine_trivial :=
                          fun same => key'' (selected_triv_fun mem same)
                        have other3 : fn ≠ Source.dense.fn.bestcell_core :=
                          fun same => key3 (selected_bc_fun mem same)
                        have other4 : fn ≠ Source.dense.fn.isautom_core :=
                          fun same => key4 (selected_ia_fun mem same)
                        have other5 : fn ≠ Source.dense.fn.refine_core :=
                          fun same => key5 (selected_rc_fun mem same)
                        have other6 : fn ≠ Source.dense.fn.permset_core :=
                          fun same => key6 (selected_ps_fun mem same)
                        have other7 : fn ≠ Source.dense.fn.nv_put_core :=
                          fun same => key7 (selected_pu_fun mem same)
                        have other8 : fn ≠ Source.dense.fn.cheapautom :=
                          fun same => key8 (selected_ca_fun mem same)
                        simp [transform_program_globdef, changedFun, replaced, other, other', other'', other3,
                          other4, other5, other6, other7, other8, key, key', key'', key3, key4, key5, key6, key7, key8]

open Common.Linking

private def changedRelation (_ : Unit) (f tf : Clight.fundef) : Prop := tf = changedFun f

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem matched :
    match_program_gen changedRelation Eq () originalProgram changedProgram := by
  rw [← externalized_eq]
  refine ⟨?_, rfl, rfl⟩
  change Lib.Coqlib.list_forall2 _ originalProgram.prog_defs (originalProgram.prog_defs.map _)
  generalize originalProgram.prog_defs = ds
  induction ds with
  | nil => exact .nil _
  | cons g gs ih =>
    obtain ⟨id, gd⟩ := g
    refine .cons _ _ ?_ ih
    cases gd with
    | Gfun f => exact ⟨rfl, .match_globdef_fun _ _ _ () _ _ trivial rfl⟩
    | Gvar v =>
      cases v
      exact ⟨rfl, .match_globdef_var _ _ _ _ _ (.match_globvar_intro _ _ _ _ _ _ rfl)⟩

private abbrev oldEnv := globalenv Source.dense.locals
private abbrev newEnv := globalenv externalSource

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem sameSymbols : Senv.equiv (Genv.to_senv oldEnv.genv_genv) (Genv.to_senv newEnv.genv_genv) :=
  Genv.senv_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_eval {e le m} :
    (∀ a v, eval_expr oldEnv e le m a v → eval_expr newEnv e le m a v) ∧
    (∀ a b ofs bf, eval_lvalue oldEnv e le m a b ofs bf → eval_lvalue newEnv e le m a b ofs bf) := by
  apply eval_expr_lvalue_ind
  · exact fun _ _ => .const_int _ _
  · exact fun _ _ => .const_float _ _
  · exact fun _ _ => .const_single _ _
  · exact fun _ _ => .const_long _ _
  · exact fun _ _ _ h => .eval_Etempvar _ _ _ h
  · exact fun _ _ _ _ _ ih => .eval_Eaddrof _ _ _ _ ih
  · exact fun _ _ _ _ _ _ ih h => .unary _ _ _ _ _ ih h
  · exact fun _ _ _ _ _ _ _ _ ih₁ _ ih₂ h => .binary _ _ _ _ _ _ _ ih₁ ih₂ h
  · exact fun _ _ _ _ _ ih h => .cast _ _ _ _ ih h
  · exact fun _ _ => .sizeof_type _ _
  · exact fun _ _ => .alignof_type _ _
  · exact fun _ _ _ _ _ _ ih h => .eval_Elvalue _ _ _ _ _ ih h
  · exact fun _ _ _ h => .eval_Evar_local _ _ _ h
  · intro id loc ty hlocal hglobal
    refine .eval_Evar_global _ _ _ hlocal ?_
    rw [show Genv.find_symbol newEnv.genv_genv id = Genv.find_symbol oldEnv.genv_genv id from sameSymbols.1 id]
    exact hglobal
  · exact fun _ _ _ _ _ ih => .eval_Ederef _ _ _ _ ih
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ih htype hco hoff =>
      .eval_Efield_struct _ _ _ _ _ _ _ _ _ _ ih htype hco hoff
  · exact fun _ _ _ _ _ _ _ _ _ _ _ ih htype hco hoff =>
      .eval_Efield_union _ _ _ _ _ _ _ _ _ _ ih htype hco hoff

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_exprlist {e le m args ts vals}
    (h : eval_exprlist oldEnv e le m args ts vals) : eval_exprlist newEnv e le m args ts vals := by
  induction h with
  | nil => exact .nil
  | cons a rest ty types v1 v2 vs he hc _ ih =>
    exact .cons _ _ _ _ _ _ _ (transfer_eval.1 _ _ he) hc ih


omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_alloc {e m vars e' m'}
    (h : alloc_variables oldEnv e m vars e' m') : alloc_variables newEnv e m vars e' m' := by
  induction h with
  | nil => exact .nil _ _
  | cons _ _ _ _ _ _ _ _ _ heap _ ih => exact .cons _ _ _ _ _ _ _ _ _ heap ih

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_entry {f args m e le m'}
    (h : function_entry2 oldEnv f args m e le m') : function_entry2 newEnv f args m e le m' := by
  cases h with
  | intro vars params disj alloc bind => exact .intro vars params disj (transfer_alloc alloc) bind

omit [SentinelFree] in
private theorem transfer_external (oracle : MachineState → UInt64) {ef args m t v m'}
    (h : external_call Statement.xi ef (Genv.to_senv oldEnv.genv_genv) args m t v m') :
    external_call (hybridCalls oracle) ef (Genv.to_senv newEnv.genv_genv) args m t v m' := by
  have call := external_call_symbols_preserved_proof Statement.xi ef _ _ _ _ _ _ _ sameSymbols h
  have ext {name sg} (c : external_functions_sem Statement.xi name sg
      (Genv.to_senv newEnv.genv_genv) args m t v m') :
      external_functions_sem (hybridCalls oracle) name sg (Genv.to_senv newEnv.genv_genv) args m t v m' := by
    change Statement.extSem name sg _ _ _ _ _ _ at c
    by_cases leaf : name = leafName ∧ sg = leafSignature
    · obtain ⟨rfl, rfl⟩ := leaf
      exact False.elim (by
        have nr : leafName ≠ Statement.nameSysread := by decide +kernel
        have nw : leafName ≠ Statement.nameSyswrite := by decide +kernel
        simp [Statement.extSem, Statement.noSem, nr, nw] at c)
    · by_cases cells : name = cellsName ∧ sg = cellsSignature
      · obtain ⟨rfl, rfl⟩ := cells
        exact False.elim (by
          have nr : cellsName ≠ Statement.nameSysread := by decide +kernel
          have nw : cellsName ≠ Statement.nameSyswrite := by decide +kernel
          simp [Statement.extSem, Statement.noSem, nr, nw] at c)
      · by_cases triv : name = trivName ∧ sg = trivSignature
        · obtain ⟨rfl, rfl⟩ := triv
          exact False.elim (by
            have nr : trivName ≠ Statement.nameSysread := by decide +kernel
            have nw : trivName ≠ Statement.nameSyswrite := by decide +kernel
            simp [Statement.extSem, Statement.noSem, nr, nw] at c)
        · by_cases bc : name = bcName ∧ sg = bcSignature
          · obtain ⟨rfl, rfl⟩ := bc
            exact False.elim (by
              have nr : bcName ≠ Statement.nameSysread := by decide +kernel
              have nw : bcName ≠ Statement.nameSyswrite := by decide +kernel
              simp [Statement.extSem, Statement.noSem, nr, nw] at c)
          · by_cases ia : name = iaName ∧ sg = iaSignature
            · obtain ⟨rfl, rfl⟩ := ia
              exact False.elim (by
                have nr : iaName ≠ Statement.nameSysread := by decide +kernel
                have nw : iaName ≠ Statement.nameSyswrite := by decide +kernel
                simp [Statement.extSem, Statement.noSem, nr, nw] at c)
            · by_cases rc : name = rcName ∧ sg = rcSignature
              · obtain ⟨rfl, rfl⟩ := rc
                exact False.elim (by
                  have nr : rcName ≠ Statement.nameSysread := by decide +kernel
                  have nw : rcName ≠ Statement.nameSyswrite := by decide +kernel
                  simp [Statement.extSem, Statement.noSem, nr, nw] at c)
              · by_cases ps : name = psName ∧ sg = psSignature
                · obtain ⟨rfl, rfl⟩ := ps
                  exact False.elim (by
                    have nr : psName ≠ Statement.nameSysread := by decide +kernel
                    have nw : psName ≠ Statement.nameSyswrite := by decide +kernel
                    simp [Statement.extSem, Statement.noSem, nr, nw] at c)
                · by_cases pu : name = puName ∧ sg = puSignature
                  · obtain ⟨rfl, rfl⟩ := pu
                    exact False.elim (by
                      have nr : puName ≠ Statement.nameSysread := by decide +kernel
                      have nw : puName ≠ Statement.nameSyswrite := by decide +kernel
                      simp [Statement.extSem, Statement.noSem, nr, nw] at c)
                  · by_cases ca : name = caName ∧ sg = caSignature
                    · obtain ⟨rfl, rfl⟩ := ca
                      exact False.elim (by
                        have nr : caName ≠ Statement.nameSysread := by decide +kernel
                        have nw : caName ≠ Statement.nameSyswrite := by decide +kernel
                        simp [Statement.extSem, Statement.noSem, nr, nw] at c)
                    · change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
                        else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
                        else if name = trivName ∧ sg = trivSignature then Footprint.Sem RefineTrivial.spec
                        else if name = bcName ∧ sg = bcSignature then Footprint.Sem BestcellCore.spec
                        else if name = iaName ∧ sg = iaSignature then Footprint.Sem IsautomCore.spec
                        else if name = rcName ∧ sg = rcSignature then Footprint.Sem RefineCore.spec
                        else if name = psName ∧ sg = psSignature then Footprint.Sem PermsetCore.spec
                        else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
                        else if name = caName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
                        else Statement.extSem name sg) _ _ _ _ _ _
                      simpa only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                        ite_eq_right ia, ite_eq_right rc, ite_eq_right ps, ite_eq_right pu, ite_eq_right ca] using c
  have builtin {name sg} (c : builtin_or_external_sem Statement.xi name sg
      (Genv.to_senv newEnv.genv_genv) args m t v m') :
      builtin_or_external_sem (hybridCalls oracle) name sg (Genv.to_senv newEnv.genv_genv) args m t v m' := by
    unfold builtin_or_external_sem at c ⊢
    cases found : Common.Builtins.lookup_builtin_function name sg with
    | some bf => simpa only [found] using c
    | none =>
      simp only [found] at c ⊢
      exact ext c
  cases ef <;> first | exact call | exact ext call | exact builtin call

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_find {v f} (h : Genv.find_funct oldEnv.genv_genv v = some f) :
    Genv.find_funct newEnv.genv_genv v = some (changedFun f) := by
  obtain ⟨_, f', found, rfl, _⟩ :=
    Genv.find_funct_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ _ h
  exact found

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem same_type (f : Clight.fundef) : type_of_fundef (changedFun f) = type_of_fundef f := by
  classical
  cases f with
  | External => rfl
  | Internal fn =>
    by_cases key : fn = Source.dense.fn.nextelement
    · subst fn
      simp [changedFun, leafDecl, externalDecl, type_of_fundef, type_of_function]
    · by_cases key' : fn = Source.dense.fn.refine_cells
      · subst fn
        simp [changedFun, cellsDecl, externalDecl, type_of_fundef, type_of_function, cells_ne_leaf]
      · by_cases key'' : fn = Source.dense.fn.refine_trivial
        · subst fn
          simp [changedFun, trivDecl, externalDecl, type_of_fundef, type_of_function, triv_ne_leaf,
            triv_ne_cells]
        · by_cases key3 : fn = Source.dense.fn.bestcell_core
          · subst fn
            simp [changedFun, bcDecl, externalDecl, type_of_fundef, type_of_function, bc_ne_leaf,
              bc_ne_cells, bc_ne_triv]
          · by_cases key4 : fn = Source.dense.fn.isautom_core
            · subst fn
              simp [changedFun, iaDecl, externalDecl, type_of_fundef, type_of_function, ia_ne_leaf,
                ia_ne_cells, ia_ne_triv, ia_ne_bc]
            · by_cases key5 : fn = Source.dense.fn.refine_core
              · subst fn
                simp [changedFun, rcDecl, externalDecl, type_of_fundef, type_of_function, rc_ne_leaf,
                  rc_ne_cells, rc_ne_triv, rc_ne_bc, rc_ne_ia]
              · by_cases key6 : fn = Source.dense.fn.permset_core
                · subst fn
                  simp [changedFun, psDecl, externalDecl, type_of_fundef, type_of_function, ps_ne_leaf,
                    ps_ne_cells, ps_ne_triv, ps_ne_bc, ps_ne_ia, ps_ne_rc]
                · by_cases key7 : fn = Source.dense.fn.nv_put_core
                  · subst fn
                    simp [changedFun, puDecl, externalDecl, type_of_fundef, type_of_function, pu_ne_leaf,
                      pu_ne_cells, pu_ne_triv, pu_ne_bc, pu_ne_ia, pu_ne_rc, pu_ne_ps]
                  · by_cases key8 : fn = Source.dense.fn.cheapautom
                    · subst fn
                      simp [changedFun, caDecl, externalDecl, type_of_fundef, type_of_function, ca_ne_leaf, ca_ne_cells, ca_ne_triv, ca_ne_bc, ca_ne_ia, ca_ne_rc, ca_ne_ps, ca_ne_pu]
                    · simp [changedFun, key, key', key'', key3, key4, key5, key6, key7, key8]

-- Only a pending call changes its function declaration. Ordinary executions
-- retain the caller body and continuation, including at the leaf return.
private noncomputable def changedState : state → state
  | .Callstate f args k m => .Callstate (changedFun f) args k m
  | s => s

omit [SentinelFree] in
private theorem transfer_step (oracle : MachineState → UInt64) {s t s'}
    (ok : Ordinary s) (h : step2 Statement.xi oldEnv s t s') :
    step2 (hybridCalls oracle) newEnv (changedState s) t (changedState s') := by
  cases h
  case step_assign =>
    exact .step_assign _ _ _ _ _ _ _ _ _ _ _ _ _
      (transfer_eval.2 _ _ _ _ ‹_›) (transfer_eval.1 _ _ ‹_›) ‹_› ‹_›
  case step_set => exact .step_set _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›)
  case step_call =>
    exact .step_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›
      (transfer_eval.1 _ _ ‹_›) (transfer_exprlist ‹_›) (transfer_find ‹_›) ((same_type _).trans ‹_›)
  case step_builtin =>
    exact .step_builtin _ _ _ _ _ _ _ _ _ _ _ _ _ (transfer_exprlist ‹_›) (transfer_external oracle ‹_›)
  case step_ifthenelse =>
    exact .step_ifthenelse _ _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_›
  case step_return_1 =>
    exact .step_return_1 _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_› ‹_›
  case step_switch =>
    exact .step_switch _ _ _ _ _ _ _ _ _ (transfer_eval.1 _ _ ‹_›) ‹_›
  case step_internal_function =>
    rename_i f args k m e le m' entry
    change f ≠ Source.dense.fn.nextelement ∧ _ at ok
    have notCells : f ≠ Source.dense.fn.refine_cells := fun e => by
      obtain ⟨R, mem, hR⟩ := cells_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notTriv : f ≠ Source.dense.fn.refine_trivial := fun e => by
      obtain ⟨R, mem, hR⟩ := triv_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notBc : f ≠ Source.dense.fn.bestcell_core := fun e => by
      obtain ⟨R, mem, hR⟩ := bestcell_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notIa : f ≠ Source.dense.fn.isautom_core := fun e => by
      obtain ⟨R, mem, hR⟩ := isautom_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notRc : f ≠ Source.dense.fn.refine_core := fun e => by
      obtain ⟨R, mem, hR⟩ := refine_core_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notPs : f ≠ Source.dense.fn.permset_core := fun e => by
      obtain ⟨R, mem, hR⟩ := ps_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notPu : f ≠ Source.dense.fn.nv_put_core := fun e => by
      obtain ⟨R, mem, hR⟩ := pu_recorded
      exact ok.2 R mem (hR.trans e.symm)
    have notCa : f ≠ Source.dense.fn.cheapautom := fun e => by
      obtain ⟨R, mem, hR⟩ := ca_recorded
      exact ok.2 R mem (hR.trans e.symm)
    simpa [changedState, changedFun, ok.1, notCells, notTriv, notBc, notIa, notRc, notPs, notPu, notCa, step2] using
      (step_internal_function f args k m e le m' (transfer_entry entry) :
      step2 (hybridCalls oracle) newEnv (.Callstate (.Internal f) args k m) E0 _)
  case step_external_function =>
    exact .step_external_function _ _ _ _ _ _ _ _ _ _ (transfer_external oracle ‹_›)
  all_goals constructor <;> assumption

private theorem external_leaf_call (oracle : MachineState → UInt64) {args m r}
    (cert : LeafResult oldEnv args m r) (k : cont) :
    step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal Source.dense.fn.nextelement) args k m)) E0
      (.Returnstate (.Vint (NautyVerified.Word.ir r)) k m) := by
  classical
  simp only [changedState, changedFun]
  apply step_external_function
  have leaf := external_of_leaf oracle cert (Genv.to_senv newEnv.genv_genv)
  change (if leafName = leafName ∧ leafSignature = leafSignature then LeafExternal oracle
    else if leafName = cellsName ∧ leafSignature = cellsSignature then Footprint.Sem RefineCells.spec
    else if leafName = trivName ∧ leafSignature = trivSignature then Footprint.Sem RefineTrivial.spec
    else if leafName = bcName ∧ leafSignature = bcSignature then Footprint.Sem BestcellCore.spec
    else if leafName = iaName ∧ leafSignature = iaSignature then Footprint.Sem IsautomCore.spec
    else if leafName = rcName ∧ leafSignature = rcSignature then Footprint.Sem RefineCore.spec
    else if leafName = psName ∧ leafSignature = psSignature then Footprint.Sem PermsetCore.spec
    else if leafName = puName ∧ leafSignature = puSignature then Footprint.Sem PutCore.spec
    else if leafName = caName ∧ leafSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
    else Statement.extSem leafName leafSignature) _ _ _ _ _ _
  simpa using leaf

omit [SentinelFree] in
/-- A recorded call of `refine_cells`, `refine_trivial`, `bestcell_core`, `isautom_core`,
`refine_core`, `permset_core`, `nv_put_core` or `cheapautom` is
one step of the corresponding external, to a memory with the contents of the call's exit
memory. -/
private theorem external_recorded_call (oracle : MachineState → UInt64) {R : RecordedFunction}
    (mem : R ∈ Logic.recordedFunctions) {args m v m'} (cert : R.cert oldEnv args m v m') (k : cont)
    (found : Found Source.dense.locals (.Callstate (.Internal R.fn) args k m)) :
    ∃ m'', step2 (hybridCalls oracle) newEnv
      (changedState (.Callstate (.Internal R.fn) args k m)) E0 (.Returnstate v k m'') ∧ Same m' m'' := by
  classical
  rcases recorded_dense mem found with ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ |
    ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩ | ⟨hfn, hcert⟩
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, cells_ne_leaf, ite_false, cellsDecl, externalDecl]
    apply step_external_function
    change (if cellsName = leafName ∧ cellsSignature = leafSignature then LeafExternal oracle
      else if cellsName = cellsName ∧ cellsSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if cellsName = trivName ∧ cellsSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if cellsName = bcName ∧ cellsSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if cellsName = iaName ∧ cellsSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if cellsName = rcName ∧ cellsSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if cellsName = psName ∧ cellsSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if cellsName = puName ∧ cellsSignature = puSignature then Footprint.Sem PutCore.spec
      else if cellsName = caName ∧ cellsSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem cellsName cellsSignature) _ _ _ _ _ _
    have ne : ¬ (cellsName = leafName ∧ cellsSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, triv_ne_leaf, triv_ne_cells, ite_false, trivDecl, externalDecl]
    apply step_external_function
    change (if trivName = leafName ∧ trivSignature = leafSignature then LeafExternal oracle
      else if trivName = cellsName ∧ trivSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if trivName = trivName ∧ trivSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if trivName = bcName ∧ trivSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if trivName = iaName ∧ trivSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if trivName = rcName ∧ trivSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if trivName = psName ∧ trivSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if trivName = puName ∧ trivSignature = puSignature then Footprint.Sem PutCore.spec
      else if trivName = caName ∧ trivSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem trivName trivSignature) _ _ _ _ _ _
    have ne : ¬ (trivName = leafName ∧ trivSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (trivName = cellsName ∧ trivSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, bc_ne_leaf, bc_ne_cells, bc_ne_triv, ite_false, bcDecl,
      externalDecl]
    apply step_external_function
    change (if bcName = leafName ∧ bcSignature = leafSignature then LeafExternal oracle
      else if bcName = cellsName ∧ bcSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if bcName = trivName ∧ bcSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if bcName = bcName ∧ bcSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if bcName = iaName ∧ bcSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if bcName = rcName ∧ bcSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if bcName = psName ∧ bcSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if bcName = puName ∧ bcSignature = puSignature then Footprint.Sem PutCore.spec
      else if bcName = caName ∧ bcSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem bcName bcSignature) _ _ _ _ _ _
    have ne : ¬ (bcName = leafName ∧ bcSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (bcName = cellsName ∧ bcSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne'' : ¬ (bcName = trivName ∧ bcSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, ia_ne_leaf, ia_ne_cells, ia_ne_triv, ia_ne_bc, ite_false,
      iaDecl, externalDecl]
    apply step_external_function
    change (if iaName = leafName ∧ iaSignature = leafSignature then LeafExternal oracle
      else if iaName = cellsName ∧ iaSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if iaName = trivName ∧ iaSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if iaName = bcName ∧ iaSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if iaName = iaName ∧ iaSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if iaName = rcName ∧ iaSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if iaName = psName ∧ iaSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if iaName = puName ∧ iaSignature = puSignature then Footprint.Sem PutCore.spec
      else if iaName = caName ∧ iaSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem iaName iaSignature) _ _ _ _ _ _
    have ne : ¬ (iaName = leafName ∧ iaSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (iaName = cellsName ∧ iaSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne'' : ¬ (iaName = trivName ∧ iaSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne3 : ¬ (iaName = bcName ∧ iaSignature = bcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, rc_ne_leaf, rc_ne_cells, rc_ne_triv, rc_ne_bc, rc_ne_ia,
      ite_false, rcDecl, externalDecl]
    apply step_external_function
    change (if rcName = leafName ∧ rcSignature = leafSignature then LeafExternal oracle
      else if rcName = cellsName ∧ rcSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if rcName = trivName ∧ rcSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if rcName = bcName ∧ rcSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if rcName = iaName ∧ rcSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if rcName = rcName ∧ rcSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if rcName = psName ∧ rcSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if rcName = puName ∧ rcSignature = puSignature then Footprint.Sem PutCore.spec
      else if rcName = caName ∧ rcSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem rcName rcSignature) _ _ _ _ _ _
    have ne : ¬ (rcName = leafName ∧ rcSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (rcName = cellsName ∧ rcSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne'' : ¬ (rcName = trivName ∧ rcSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne3 : ¬ (rcName = bcName ∧ rcSignature = bcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne4 : ¬ (rcName = iaName ∧ rcSignature = iaSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
      ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w
  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, ps_ne_leaf, ps_ne_cells, ps_ne_triv, ps_ne_bc, ps_ne_ia,
      ps_ne_rc, ite_false, psDecl, externalDecl]
    apply step_external_function
    change (if psName = leafName ∧ psSignature = leafSignature then LeafExternal oracle
      else if psName = cellsName ∧ psSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if psName = trivName ∧ psSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if psName = bcName ∧ psSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if psName = iaName ∧ psSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if psName = rcName ∧ psSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if psName = psName ∧ psSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if psName = puName ∧ psSignature = puSignature then Footprint.Sem PutCore.spec
      else if psName = caName ∧ psSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem psName psSignature) _ _ _ _ _ _
    have ne : ¬ (psName = leafName ∧ psSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (psName = cellsName ∧ psSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne'' : ¬ (psName = trivName ∧ psSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne3 : ¬ (psName = bcName ∧ psSignature = bcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne4 : ¬ (psName = iaName ∧ psSignature = iaSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne5 : ¬ (psName = rcName ∧ psSignature = rcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
      ite_eq_right ne5, ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, pu_ne_leaf, pu_ne_cells, pu_ne_triv, pu_ne_bc, pu_ne_ia,
      pu_ne_rc, pu_ne_ps, ite_false, puDecl, externalDecl]
    apply step_external_function
    change (if puName = leafName ∧ puSignature = leafSignature then LeafExternal oracle
      else if puName = cellsName ∧ puSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if puName = trivName ∧ puSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if puName = bcName ∧ puSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if puName = iaName ∧ puSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if puName = rcName ∧ puSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if puName = psName ∧ puSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if puName = puName ∧ puSignature = puSignature then Footprint.Sem PutCore.spec
      else if puName = caName ∧ puSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem puName puSignature) _ _ _ _ _ _
    have ne : ¬ (puName = leafName ∧ puSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne' : ¬ (puName = cellsName ∧ puSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne'' : ¬ (puName = trivName ∧ puSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne3 : ¬ (puName = bcName ∧ puSignature = bcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne4 : ¬ (puName = iaName ∧ puSignature = iaSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne5 : ¬ (puName = rcName ∧ puSignature = rcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne6 : ¬ (puName = psName ∧ puSignature = psSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne, ite_eq_right ne', ite_eq_right ne'', ite_eq_right ne3, ite_eq_right ne4,
      ite_eq_right ne5, ite_eq_right ne6, ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

  · obtain ⟨m'', sem, same⟩ := hcert _ _ _ _ _ cert
    rw [hfn]
    refine ⟨m'', ?_, same⟩
    simp only [changedState, changedFun, ca_ne_leaf, ca_ne_cells, ca_ne_triv, ca_ne_bc, ca_ne_ia, ca_ne_rc, ca_ne_ps, ca_ne_pu, ite_false, caDecl, externalDecl]
    apply step_external_function
    change (if caName = leafName ∧ caSignature = leafSignature then LeafExternal oracle
      else if caName = cellsName ∧ caSignature = cellsSignature then Footprint.Sem RefineCells.spec
      else if caName = trivName ∧ caSignature = trivSignature then Footprint.Sem RefineTrivial.spec
      else if caName = bcName ∧ caSignature = bcSignature then Footprint.Sem BestcellCore.spec
      else if caName = iaName ∧ caSignature = iaSignature then Footprint.Sem IsautomCore.spec
      else if caName = rcName ∧ caSignature = rcSignature then Footprint.Sem RefineCore.spec
      else if caName = psName ∧ caSignature = psSignature then Footprint.Sem PermsetCore.spec
      else if caName = puName ∧ caSignature = puSignature then Footprint.Sem PutCore.spec
      else if caName = caName ∧ caSignature = caSignature then Footprint.Sem CheapautomLeaf.spec
      else Statement.extSem caName caSignature) _ _ _ _ _ _
    have ne0 : ¬ (caName = leafName ∧ caSignature = leafSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne1 : ¬ (caName = cellsName ∧ caSignature = cellsSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne2 : ¬ (caName = trivName ∧ caSignature = trivSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne3 : ¬ (caName = bcName ∧ caSignature = bcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne4 : ¬ (caName = iaName ∧ caSignature = iaSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne5 : ¬ (caName = rcName ∧ caSignature = rcSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne6 : ¬ (caName = psName ∧ caSignature = psSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    have ne7 : ¬ (caName = puName ∧ caSignature = puSignature) := fun h => by
      have := h.1; revert this; decide +kernel
    rw [ite_eq_right ne0, ite_eq_right ne1, ite_eq_right ne2, ite_eq_right ne3, ite_eq_right ne4, ite_eq_right ne5, ite_eq_right ne6, ite_eq_right ne7, ite_eq_left ⟨rfl, rfl⟩]
    cases sem with
    | exec _ _ _ ptrs locs ins _ outs _ c fe l d r ran w =>
      exact .exec _ _ _ _ _ _ _ _ _ c fe l d r ran w

private theorem externalStar (oracle : MachineState → UInt64) {s t s'}
    (run : Steps Statement.xi oldEnv s t s') (found : Found Source.dense.locals s) :
    ∀ {s₂}, SameState (changedState s) s₂ → ∃ s₂', star (step2 (hybridCalls oracle)) newEnv s₂ t s₂' ∧
      SameState (changedState s') s₂' := by
  induction run with
  | refl => exact fun r => ⟨_, .star_refl _, r⟩
  | step ok h _ ih =>
    intro s₂ r
    obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) (transfer_step oracle ok h)
    obtain ⟨s₄, run, r₄⟩ := ih (Found.step h) r₃
    exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
  | leaf cert _ _ ih =>
    intro s₂ r
    obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) (external_leaf_call oracle cert _)
    obtain ⟨s₄, run, r₄⟩ := ih Found.ret r₃
    exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩
  | recorded mem cert _ _ ih =>
    intro s₂ r
    obtain ⟨m'', call, same⟩ := external_recorded_call oracle mem cert _ found
    obtain ⟨s₃, st, r₃⟩ := r.step (hybrid_respects oracle) call
    obtain ⟨s₄, run, r₄⟩ := ih Found.ret (SameState.trans (.ret _ _ same) r₃)
    exact ⟨s₄, .star_step _ _ _ _ _ _ st run rfl, r₄⟩


open NautyVerified.Statement Hex.GraphIso Common.Behaviors

/-- Clight with the original caller bodies and the Kraken leaf external. -/
abbrev externalClight (oracle : MachineState → UInt64) : semantics :=
  semantics2 (hybridCalls oracle) externalSource

omit [SentinelFree] in
private theorem hybridExt_norm (oracle : MachineState → UInt64) {name sg ge args m t v m'}
    (h : external_functions_sem (hybridCalls oracle) name sg ge args m t v m') :
    external_functions_sem (hybridCalls oracle) name sg ge args m (norm t) v m' := by
  change (if name = leafName ∧ sg = leafSignature then LeafExternal oracle
    else if name = cellsName ∧ sg = cellsSignature then Footprint.Sem RefineCells.spec
    else if name = trivName ∧ sg = trivSignature then Footprint.Sem RefineTrivial.spec
    else if name = bcName ∧ sg = bcSignature then Footprint.Sem BestcellCore.spec
    else if name = iaName ∧ sg = iaSignature then Footprint.Sem IsautomCore.spec
    else if name = rcName ∧ sg = rcSignature then Footprint.Sem RefineCore.spec
    else if name = psName ∧ sg = psSignature then Footprint.Sem PermsetCore.spec
    else if name = puName ∧ sg = puSignature then Footprint.Sem PutCore.spec
    else if name = caName ∧ sg = caSignature then Footprint.Sem CheapautomLeaf.spec
    else extSem name sg) _ _ _ _ _ _ at h ⊢
  by_cases leaf : name = leafName ∧ sg = leafSignature
  · simp only [ite_eq_left leaf] at h ⊢
    cases h
    constructor <;> assumption
  · by_cases cells : name = cellsName ∧ sg = cellsSignature
    · simp only [ite_eq_right leaf, ite_eq_left cells] at h ⊢
      cases h
      constructor <;> assumption
    · by_cases triv : name = trivName ∧ sg = trivSignature
      · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_left triv] at h ⊢
        cases h
        constructor <;> assumption
      · by_cases bc : name = bcName ∧ sg = bcSignature
        · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_left bc] at h ⊢
          cases h
          constructor <;> assumption
        · by_cases ia : name = iaName ∧ sg = iaSignature
          · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
              ite_eq_left ia] at h ⊢
            cases h
            constructor <;> assumption
          · by_cases rc : name = rcName ∧ sg = rcSignature
            · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                ite_eq_right ia, ite_eq_left rc] at h ⊢
              cases h
              constructor <;> assumption
            · by_cases ps : name = psName ∧ sg = psSignature
              · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                  ite_eq_right ia, ite_eq_right rc, ite_eq_left ps] at h ⊢
                cases h
                constructor <;> assumption
              · by_cases pu : name = puName ∧ sg = puSignature
                · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                    ite_eq_right ia, ite_eq_right rc, ite_eq_right ps, ite_eq_left pu] at h ⊢
                  cases h
                  constructor <;> assumption
                · by_cases ca : name = caName ∧ sg = caSignature
                  · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                      ite_eq_right ia, ite_eq_right rc, ite_eq_right ps, ite_eq_right pu, ite_eq_left ca] at h ⊢
                    cases h
                    constructor <;> assumption
                  · simp only [ite_eq_right leaf, ite_eq_right cells, ite_eq_right triv, ite_eq_right bc,
                      ite_eq_right ia, ite_eq_right rc, ite_eq_right ps, ite_eq_right pu, ite_eq_right ca] at h ⊢
                    exact extSem_norm h

omit [SentinelFree] in
private theorem hybridCall_norm {oracle : MachineState → UInt64} {ef : Common.AST.external_function} {ge : Common.Globalenvs.Senv.t}
    {vargs : List val} {m : Common.Memory.mem} {t : trace} {v : val} {m' : Common.Memory.mem}
    (h : external_call (hybridCalls oracle) ef ge vargs m t v m') : external_call (hybridCalls oracle) ef ge vargs m (norm t) v m' := by
  have builtin : ∀ name sg, builtin_or_external_sem (hybridCalls oracle) name sg ge vargs m t v m' →
      builtin_or_external_sem (hybridCalls oracle) name sg ge vargs m (norm t) v m' := by
    intro name sg h
    unfold builtin_or_external_sem at h ⊢
    cases hl : Common.Builtins.lookup_builtin_function name sg with
    | some bf =>
      simp only [hl] at h ⊢
      cases h; exact .known_builtin_sem_intro _ _ _ (by assumption)
    | none =>
      simp only [hl] at h ⊢
      exact hybridExt_norm oracle h
  cases ef with
  | EF_external name sg => exact hybridExt_norm oracle h
  | EF_builtin name sg => exact builtin name sg h
  | EF_runtime name sg => exact builtin name sg h
  | EF_inline_asm text sg _ => exact h.elim
  | _ =>
    suffices e : norm t = t by rw [e]; exact h
    first
      | (cases h with
          | volatile_load_sem_intro _ _ _ _ _ hl => cases hl <;> rfl)
      | (cases h with
          | volatile_store_sem_intro _ _ _ _ _ _ hs => cases hs <;> rfl)
      | (cases h <;> rfl)

omit [SentinelFree] in
/-- A step with trace `t` is also a step with trace `norm t`. -/
private theorem hybridStep_norm {oracle : MachineState → UInt64} {ge : genv} {s s' : state} {t : trace} (h : step2 (hybridCalls oracle) ge s t s') :
    step2 (hybridCalls oracle) ge s (norm t) s' := by
  have h0 := h
  cases h with
  | step_builtin f result ef argTypes args k e le m vargs t vres m' hargs hcall =>
    exact .step_builtin f result ef argTypes args k e le m vargs _ vres m' hargs
      (hybridCall_norm hcall)
  | step_external_function ef argTypes resultType cc vargs k m vres t m' hcall =>
    exact .step_external_function ef argTypes resultType cc vargs k m vres _ m'
      (hybridCall_norm hcall)
  | _ => exact h0


omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem transfer_initial {s}
    (init : initial_state Source.dense.locals s) : initial_state externalSource (changedState s) := by
  cases init with
  | intro b f m hm hs hf ht =>
    refine .intro b (changedFun f) m ?_ ?_ ?_ ((same_type f).trans ht)
    · exact Genv.init_mem_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ hm
    · change Genv.find_symbol newEnv.genv_genv Source.dense.locals.prog_main = some b
      rw [show Genv.find_symbol newEnv.genv_genv Source.dense.locals.prog_main =
        Genv.find_symbol oldEnv.genv_genv Source.dense.locals.prog_main from
        sameSymbols.1 Source.dense.locals.prog_main]
      exact hs
    · obtain ⟨_, f', found, rfl, _⟩ :=
        Genv.find_funct_ptr_match _ _ _ _ _ changedRelation Eq () originalProgram changedProgram matched _ _ hf
      exact found

/-- The reference executions of the externalized Clight: for each input text and
    chunking, the verified run of `main` with each recorded call made external. -/
theorem densenauty_external_refRuns (oracle : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins) :
    RefRuns (externalClight oracle) Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf ins
      (Lib.Integers.Int.repr .Z0) (render (expected G)) := by
  intro s cs hs hc
  obtain ⟨m, init⟩ := init_mem_some
  obtain ⟨t, v, last, steps, rfl, ⟨σ, hσ⟩, hok, hw⟩ :=
    Proofs.Top.main_ok G ins s cs hins hn hmax hk hs hc [] m ⟨rfl, init⟩ .Kstop trivial
  obtain ⟨sF, run, final⟩ := externalStar oracle steps (Found.initial (initial_main init)) (SameState.refl _)
  cases final with
  | ret _ _ same₀ =>
  rename_i last'
  have endState : (externalClight oracle).final_state (.Returnstate (.Vint (Word.ir 0)) .Kstop last')
      (Word.ir 0) := .intro _ last'
  exact ⟨_, _, t, transfer_initial (initial_main init), run, endState, by rw [hσ]; rfl, hok, hw⟩

/-- Every input-consistent behavior of the externalized Clight terminates with the
    dense search result and calls the shim only as it accepts. -/
theorem densenauty_external_clight_correct (oracle : MachineState → UInt64)
    {n k : Nat} (G : Colored n k) (hn : 0 < n) (hmax : n ≤ maxN) (hk : k ≤ maxN)
    {ins : List _root_.Int} (hins : Encodes G ins)
    {beh : program_behavior} (runs : program_behaves (externalClight oracle) beh) (input : Consistent ins beh) :
    ∃ t, beh = .Terminates t (Lib.Integers.Int.repr .Z0) ∧ writes t = render (expected G) ∧
      SysOK Source.dense.id.nv_inbuf Source.dense.id.nv_outbuf t :=
  behavior_of_reference_run (L := externalClight oracle)
    (semantics2_determinate (hybridCalls oracle) externalSource) (fun h => hybridStep_norm h)
    (densenauty_external_refRuns oracle G hn hmax hk hins) runs input

end NautyVerified.Hybrid
