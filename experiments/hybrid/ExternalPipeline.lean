import ExternalProgram
import PassCongr
import NautyVerified.Build.DenseBackendRun

namespace NautyVerified.Hybrid

open CompCert4Lean Cfrontend Backend Common.AST Driver.Compiler Common.Errors
open Common.Switch Foundation.Numbers.Rocq.Coq

private def replaceDef (g : ident × globdef (fundef α) V) : ident × globdef (fundef α) V :=
  (g.1, replaced g.1 (.External leafFunction) (.External cellsFunction) (.External trivFunction)
    (.External bcFunction) (.External iaFunction) (.External rcFunction) (.External psFunction) (.External puFunction) (.External caFunction) g.2)

private def replaceLeaf (p : program (fundef α) V) : program (fundef α) V :=
  {p with prog_defs := p.prog_defs.map replaceDef}

-- The pointwise backend passes preserve an external declaration. Reuse their
-- certified results for every other global.
private theorem replaceDefs_pass {f : fundef α → res (fundef β)}
    (ext : f (.External leafFunction) = .OK (.External leafFunction))
    (ext' : f (.External cellsFunction) = .OK (.External cellsFunction))
    (ext'' : f (.External trivFunction) = .OK (.External trivFunction))
    (ext3 : f (.External bcFunction) = .OK (.External bcFunction))
    (ext4 : f (.External iaFunction) = .OK (.External iaFunction))
    (ext5 : f (.External rcFunction) = .OK (.External rcFunction))
    (ext6 : f (.External psFunction) = .OK (.External psFunction))
    (ext7 : f (.External puFunction) = .OK (.External puFunction))
    (ext8 : f (.External caFunction) = .OK (.External caFunction))
    {xs : List (ident × globdef (fundef α) V)}
    {zs : List (ident × globdef (fundef β) V)}
    (h : transf_globdefs (fun _ => f) (fun _ v => .OK v) xs = .OK zs) :
    transf_globdefs (fun _ => f) (fun _ v => .OK v) (xs.map replaceDef) = .OK (zs.map replaceDef) := by
  induction xs generalizing zs with
  | nil => cases h; rfl
  | cons head tail ih =>
    obtain ⟨id, g⟩ := head
    simp only [List.map_cons, replaceDef]
    cases ht : transf_globdefs (fun _ => f) (fun _ v => .OK v) tail with
    | Error e =>
      cases g with
      | Gfun fn => cases hf : f fn <;> simp [transf_globdefs, hf, ht] at h
      | Gvar v => simp [transf_globdefs, transf_globvar, ht] at h
    | OK out =>
      have tailEq := ih ht
      cases g with
      | Gfun fn =>
        cases hf : f fn with
        | Error e => simp [transf_globdefs, hf] at h
        | OK new =>
          simp [transf_globdefs, hf, ht] at h
          subst zs
          by_cases key : id = Source.dense.id.nextelement
          · simp [replaceDef, replaced, key, transf_globdefs, ext, tailEq]
          · by_cases key' : id = Source.dense.id.refine_cells
            · subst key'; simp [replaceDef, replaced, key, transf_globdefs, ext', tailEq]
            · by_cases key'' : id = Source.dense.id.refine_trivial
              · subst key''; simp [replaceDef, replaced, key, key', transf_globdefs, ext'', tailEq]
              · by_cases key3 : id = Source.dense.id.bestcell_core
                · subst key3; simp [replaceDef, replaced, key, key', key'', transf_globdefs, ext3, tailEq]
                · by_cases key4 : id = Source.dense.id.isautom_core
                  · subst key4; simp [replaceDef, replaced, key, key', key'', key3, transf_globdefs, ext4, tailEq]
                  · by_cases key5 : id = Source.dense.id.refine_core
                    · subst key5; simp [replaceDef, replaced, key, key', key'', key3, key4, transf_globdefs, ext5, tailEq]
                    · by_cases key6 : id = Source.dense.id.permset_core
                      · subst key6; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, transf_globdefs, ext6, tailEq]
                      · by_cases key7 : id = Source.dense.id.nv_put_core
                        · subst key7; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, transf_globdefs, ext7, tailEq]
                        · by_cases key8 : id = Source.dense.id.cheapautom
                          · subst key8; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, key7, transf_globdefs, ext8, tailEq]
                          · simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, key7, key8, transf_globdefs, hf, tailEq]
      | Gvar v =>
        cases v
        simp [transf_globdefs, transf_globvar, ht] at h
        subst zs
        by_cases key : id = Source.dense.id.nextelement
        · simp [replaceDef, replaced, key, transf_globdefs, ext, tailEq]
        · by_cases key' : id = Source.dense.id.refine_cells
          · subst key'; simp [replaceDef, replaced, key, transf_globdefs, ext', tailEq]
          · by_cases key'' : id = Source.dense.id.refine_trivial
            · subst key''; simp [replaceDef, replaced, key, key', transf_globdefs, ext'', tailEq]
            · by_cases key3 : id = Source.dense.id.bestcell_core
              · subst key3; simp [replaceDef, replaced, key, key', key'', transf_globdefs, ext3, tailEq]
              · by_cases key4 : id = Source.dense.id.isautom_core
                · subst key4; simp [replaceDef, replaced, key, key', key'', key3, transf_globdefs, ext4, tailEq]
                · by_cases key5 : id = Source.dense.id.refine_core
                  · subst key5; simp [replaceDef, replaced, key, key', key'', key3, key4, transf_globdefs, ext5, tailEq]
                  · by_cases key6 : id = Source.dense.id.permset_core
                    · subst key6; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, transf_globdefs, ext6, tailEq]
                    · by_cases key7 : id = Source.dense.id.nv_put_core
                      · subst key7; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, transf_globdefs, ext7, tailEq]
                      · by_cases key8 : id = Source.dense.id.cheapautom
                        · subst key8; simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, key7, transf_globdefs, ext8, tailEq]
                        · simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, key7, key8, transf_globdefs, transf_globvar, tailEq]

private theorem replace_pass {f : fundef α → res (fundef β)}
    (ext : f (.External leafFunction) = .OK (.External leafFunction))
    (ext' : f (.External cellsFunction) = .OK (.External cellsFunction))
    (ext'' : f (.External trivFunction) = .OK (.External trivFunction))
    (ext3 : f (.External bcFunction) = .OK (.External bcFunction))
    (ext4 : f (.External iaFunction) = .OK (.External iaFunction))
    (ext5 : f (.External rcFunction) = .OK (.External rcFunction))
    (ext6 : f (.External psFunction) = .OK (.External psFunction))
    (ext7 : f (.External puFunction) = .OK (.External puFunction))
    (ext8 : f (.External caFunction) = .OK (.External caFunction))
    {p : program (fundef α) V} {q : program (fundef β) V}
    (pass : transform_partial_program f p = .OK q) :
    transform_partial_program f (replaceLeaf p) = .OK (replaceLeaf q) := by
  unfold transform_partial_program transform_partial_program2 at *
  cases h : transf_globdefs (fun _ => f) (fun _ v => .OK v) p.prog_defs with
  | Error e => simp [h] at pass
  | OK defs =>
    simp [h] at pass
    subst q
    have ht := replaceDefs_pass ext ext' ext'' ext3 ext4 ext5 ext6 ext7 ext8 h
    simp [replaceLeaf, ht]

private theorem replace_total {f : fundef α → fundef β}
    (ext : f (.External leafFunction) = .External leafFunction)
    (ext' : f (.External cellsFunction) = .External cellsFunction)
    (ext'' : f (.External trivFunction) = .External trivFunction)
    (ext3 : f (.External bcFunction) = .External bcFunction)
    (ext4 : f (.External iaFunction) = .External iaFunction)
    (ext5 : f (.External rcFunction) = .External rcFunction)
    (ext6 : f (.External psFunction) = .External psFunction)
    (ext7 : f (.External puFunction) = .External puFunction)
    (ext8 : f (.External caFunction) = .External caFunction) (p : program (fundef α) V) :
    transform_program f (replaceLeaf p) = replaceLeaf (transform_program f p) := by
  unfold transform_program replaceLeaf
  simp only [List.map_map]
  congr 1
  congr 1
  funext x
  obtain ⟨id, g⟩ := x
  by_cases key : id = Source.dense.id.nextelement
  · subst id
    cases g <;> simp [replaceDef, replaced, transform_program_globdef, ext]
  · by_cases key' : id = Source.dense.id.refine_cells
    · subst id
      cases g <;> simp [replaceDef, replaced, key, transform_program_globdef, ext']
    · by_cases key'' : id = Source.dense.id.refine_trivial
      · subst id
        cases g <;> simp [replaceDef, replaced, key, key', transform_program_globdef, ext'']
      · by_cases key3 : id = Source.dense.id.bestcell_core
        · subst id
          cases g <;> simp [replaceDef, replaced, key, key', key'', transform_program_globdef, ext3]
        · by_cases key4 : id = Source.dense.id.isautom_core
          · subst id
            cases g <;> simp [replaceDef, replaced, key, key', key'', key3, transform_program_globdef, ext4]
          · by_cases key5 : id = Source.dense.id.refine_core
            · subst id
              cases g <;> simp [replaceDef, replaced, key, key', key'', key3, key4, transform_program_globdef, ext5]
            · by_cases key6 : id = Source.dense.id.permset_core
              · subst id
                cases g <;> simp [replaceDef, replaced, key, key', key'', key3, key4, key5, transform_program_globdef, ext6]
              · by_cases key7 : id = Source.dense.id.nv_put_core
                · subst id
                  cases g <;> simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, transform_program_globdef, ext7]
                · by_cases key8 : id = Source.dense.id.cheapautom
                  · subst id
                    cases g <;> simp [replaceDef, replaced, key, key', key'', key3, key4, key5, key6, key7, transform_program_globdef, ext8]
                  · cases g <;> simp [replaceDef, replaced, transform_program_globdef, key, key', key'', key3, key4, key5, key6, key7, key8]

-- The middle-end passes. Constprop, CSE and Deadcode read the program's read-only
-- globals (`romem_for`) and, CSE and Deadcode, its known runtime functions
-- (`is_known_runtime_function`). Neither changes when an internal function is
-- declared external, so the original per-function results carry over.
private def keyed (id : ident) : Bool :=
  id == Source.dense.id.nextelement || id == Source.dense.id.refine_cells ||
    id == Source.dense.id.refine_trivial || id == Source.dense.id.bestcell_core ||
    id == Source.dense.id.isautom_core || id == Source.dense.id.refine_core ||
    id == Source.dense.id.permset_core || id == Source.dense.id.nv_put_core ||
    id == Source.dense.id.cheapautom

private def shapedB (l : List (ident × globdef (fundef RTL.function) Unit)) : Bool :=
  l.all fun g => !keyed g.1 || (match g.2 with | .Gfun (.Internal _) => true | _ => false)

private def Shaped (l : List (ident × globdef (fundef RTL.function) Unit)) : Prop :=
  ∀ g ∈ l, keyed g.1 = true → ∃ f, g.2 = .Gfun (.Internal f)

private theorem shaped_of {l} (h : shapedB l = true) : Shaped l := by
  intro g mem key
  have := List.all_eq_true.mp h g mem
  rw [key] at this
  obtain ⟨id, gd⟩ := g
  rcases gd with (f | ef) | v <;> simp_all <;> exact ⟨_, rfl⟩

private theorem cells_ne' : Source.dense.id.refine_cells ≠ Source.dense.id.nextelement := by decide
private theorem triv_ne' : Source.dense.id.refine_trivial ≠ Source.dense.id.nextelement := by decide
private theorem triv_ne_cells : Source.dense.id.refine_trivial ≠ Source.dense.id.refine_cells := by decide
private theorem bc_ne' : Source.dense.id.bestcell_core ≠ Source.dense.id.nextelement := by decide
private theorem bc_ne_cells : Source.dense.id.bestcell_core ≠ Source.dense.id.refine_cells := by decide
private theorem bc_ne_triv : Source.dense.id.bestcell_core ≠ Source.dense.id.refine_trivial := by decide
private theorem ia_ne' : Source.dense.id.isautom_core ≠ Source.dense.id.nextelement := by decide
private theorem ia_ne_cells : Source.dense.id.isautom_core ≠ Source.dense.id.refine_cells := by decide
private theorem ia_ne_triv : Source.dense.id.isautom_core ≠ Source.dense.id.refine_trivial := by decide
private theorem ia_ne_bc : Source.dense.id.isautom_core ≠ Source.dense.id.bestcell_core := by decide
private theorem rc_ne' : Source.dense.id.refine_core ≠ Source.dense.id.nextelement := by decide
private theorem rc_ne_cells : Source.dense.id.refine_core ≠ Source.dense.id.refine_cells := by decide
private theorem rc_ne_triv : Source.dense.id.refine_core ≠ Source.dense.id.refine_trivial := by decide
private theorem rc_ne_bc : Source.dense.id.refine_core ≠ Source.dense.id.bestcell_core := by decide
private theorem rc_ne_ia : Source.dense.id.refine_core ≠ Source.dense.id.isautom_core := by decide
private theorem ps_ne' : Source.dense.id.permset_core ≠ Source.dense.id.nextelement := by decide
private theorem ps_ne_cells : Source.dense.id.permset_core ≠ Source.dense.id.refine_cells := by decide
private theorem ps_ne_triv : Source.dense.id.permset_core ≠ Source.dense.id.refine_trivial := by decide
private theorem ps_ne_bc : Source.dense.id.permset_core ≠ Source.dense.id.bestcell_core := by decide
private theorem ps_ne_ia : Source.dense.id.permset_core ≠ Source.dense.id.isautom_core := by decide
private theorem ps_ne_rc : Source.dense.id.permset_core ≠ Source.dense.id.refine_core := by decide
private theorem pu_ne' : Source.dense.id.nv_put_core ≠ Source.dense.id.nextelement := by decide
private theorem pu_ne_cells : Source.dense.id.nv_put_core ≠ Source.dense.id.refine_cells := by decide
private theorem pu_ne_triv : Source.dense.id.nv_put_core ≠ Source.dense.id.refine_trivial := by decide
private theorem pu_ne_bc : Source.dense.id.nv_put_core ≠ Source.dense.id.bestcell_core := by decide
private theorem pu_ne_ia : Source.dense.id.nv_put_core ≠ Source.dense.id.isautom_core := by decide
private theorem pu_ne_rc : Source.dense.id.nv_put_core ≠ Source.dense.id.refine_core := by decide
private theorem pu_ne_ps : Source.dense.id.nv_put_core ≠ Source.dense.id.permset_core := by decide
private theorem ca_ne' : Source.dense.id.cheapautom ≠ Source.dense.id.nextelement := by decide
private theorem ca_ne_cells : Source.dense.id.cheapautom ≠ Source.dense.id.refine_cells := by decide
private theorem ca_ne_triv : Source.dense.id.cheapautom ≠ Source.dense.id.refine_trivial := by decide
private theorem ca_ne_bc : Source.dense.id.cheapautom ≠ Source.dense.id.bestcell_core := by decide
private theorem ca_ne_ia : Source.dense.id.cheapautom ≠ Source.dense.id.isautom_core := by decide
private theorem ca_ne_rc : Source.dense.id.cheapautom ≠ Source.dense.id.refine_core := by decide
private theorem ca_ne_ps : Source.dense.id.cheapautom ≠ Source.dense.id.permset_core := by decide
private theorem ca_ne_pu : Source.dense.id.cheapautom ≠ Source.dense.id.nv_put_core := by decide

private theorem keyed_iff {id : ident} :
    keyed id = true ↔ id = Source.dense.id.nextelement ∨ id = Source.dense.id.refine_cells ∨
      id = Source.dense.id.refine_trivial ∨ id = Source.dense.id.bestcell_core ∨
      id = Source.dense.id.isautom_core ∨ id = Source.dense.id.refine_core ∨
      id = Source.dense.id.permset_core ∨ id = Source.dense.id.nv_put_core ∨
      id = Source.dense.id.cheapautom := by
  simp [keyed, or_assoc]

private theorem replaced_keyed {id : ident} {gd : globdef (fundef RTL.function) Unit} (k : keyed id = false) :
    replaced id (.External leafFunction) (.External cellsFunction) (.External trivFunction)
      (.External bcFunction) (.External iaFunction) (.External rcFunction) (.External psFunction)
      (.External puFunction) (.External caFunction) gd = gd := by
  have : ¬ (id = Source.dense.id.nextelement ∨ id = Source.dense.id.refine_cells ∨
      id = Source.dense.id.refine_trivial ∨ id = Source.dense.id.bestcell_core ∨
      id = Source.dense.id.isautom_core ∨ id = Source.dense.id.refine_core ∨
      id = Source.dense.id.permset_core ∨ id = Source.dense.id.nv_put_core ∨
      id = Source.dense.id.cheapautom) :=
    fun h => by rw [← keyed_iff] at h; simp_all
  simp only [not_or] at this
  simp [replaced, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
    this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2]

private theorem alloc_replace {cfg rm} {g : ident × globdef (fundef RTL.function) Unit}
    (h : keyed g.1 = true → ∃ f, g.2 = .Gfun (.Internal f)) :
    ValueAnalysis.alloc_global cfg rm (replaceDef g) = ValueAnalysis.alloc_global cfg rm g := by
  obtain ⟨id, gd⟩ := g
  cases k : keyed id
  · simp only [replaceDef]
    rw [replaced_keyed k]
  · obtain ⟨f, rfl⟩ := h k
    rcases keyed_iff.mp k with e | e | e | e | e | e | e | e | e <;> subst e <;>
      simp [replaceDef, replaced, cells_ne', triv_ne', triv_ne_cells, bc_ne', bc_ne_cells, bc_ne_triv,
        ia_ne', ia_ne_cells, ia_ne_triv, ia_ne_bc, rc_ne', rc_ne_cells, rc_ne_triv, rc_ne_bc, rc_ne_ia,
        ps_ne', ps_ne_cells, ps_ne_triv, ps_ne_bc, ps_ne_ia, ps_ne_rc, pu_ne', pu_ne_cells, pu_ne_triv,
        pu_ne_bc, pu_ne_ia, pu_ne_rc, pu_ne_ps, ca_ne', ca_ne_cells, ca_ne_triv, ca_ne_bc, ca_ne_ia, ca_ne_rc,
        ca_ne_ps, ca_ne_pu, ValueAnalysis.alloc_global] <;> rfl

private theorem foldl_alloc {cfg} : ∀ (l : List (ident × globdef (fundef RTL.function) Unit)) (init), Shaped l →
    (l.map replaceDef).foldl (fun rm g => ValueAnalysis.alloc_global cfg rm g) init =
      l.foldl (fun rm g => ValueAnalysis.alloc_global cfg rm g) init
  | [], _, _ => rfl
  | g :: l, _, sh =>
    (congrArg (fun r => (l.map replaceDef).foldl (fun rm g => ValueAnalysis.alloc_global cfg rm g) r)
      (alloc_replace (sh g (.head _)))).trans (foldl_alloc l _ fun g m => sh g (.tail _ m))

private theorem romem_replace {cfg} {p : RTL.program} (shape : Shaped p.prog_defs) :
    ValueAnalysis.romem_for cfg (replaceLeaf p) = ValueAnalysis.romem_for cfg p :=
  foldl_alloc _ _ shape

private def known (o : Option (globdef (fundef RTL.function) Unit)) : Option Common.Builtins.builtin_function :=
  match o with
  | some (.Gfun (.External (.EF_runtime name sg))) => Common.Builtins.lookup_builtin_function name sg
  | _ => none

private theorem known_fold : ∀ (l : List (ident × globdef (fundef RTL.function) Unit))
    (m m' : Lib.Maps.PTree.t (globdef (fundef RTL.function) Unit)), Shaped l →
    (∀ id, known (Lib.Maps.PTree.get id m') = known (Lib.Maps.PTree.get id m)) →
    ∀ id, known (Lib.Maps.PTree.get id ((l.map replaceDef).foldl (fun m g => Lib.Maps.PTree.set g.1 g.2 m) m')) =
      known (Lib.Maps.PTree.get id (l.foldl (fun m g => Lib.Maps.PTree.set g.1 g.2 m) m))
  | [], _, _, _, hm => hm
  | g :: l, m, m', sh, hm => by
    simp only [List.map_cons, List.foldl_cons]
    apply known_fold l _ _ (fun g mem => sh g (.tail _ mem))
    intro id
    obtain ⟨gi, gd⟩ := g
    simp only [replaceDef]
    by_cases e : id = gi
    · subst e
      rw [Lib.Maps.PTree.gss, Lib.Maps.PTree.gss]
      cases k : keyed id
      · rw [replaced_keyed k]
      · obtain ⟨f, rfl⟩ := sh _ (.head _) k
        rcases keyed_iff.mp k with e | e | e | e | e | e | e | e | e <;> subst e <;>
          simp [replaced, cells_ne', triv_ne', triv_ne_cells, bc_ne', bc_ne_cells, bc_ne_triv, ia_ne',
            ia_ne_cells, ia_ne_triv, ia_ne_bc, rc_ne', rc_ne_cells, rc_ne_triv, rc_ne_bc, rc_ne_ia, ps_ne',
            ps_ne_cells, ps_ne_triv, ps_ne_bc, ps_ne_ia, ps_ne_rc, pu_ne', pu_ne_cells, pu_ne_triv,
            pu_ne_bc, pu_ne_ia, pu_ne_rc, pu_ne_ps, ca_ne', ca_ne_cells, ca_ne_triv, ca_ne_bc, ca_ne_ia,
            ca_ne_rc, ca_ne_ps, ca_ne_pu, known, leafFunction, cellsFunction,
            trivFunction, bcFunction, iaFunction, rcFunction, psFunction, puFunction, caFunction]
    · rw [Lib.Maps.PTree.gso _ _ e, Lib.Maps.PTree.gso _ _ e]
      exact hm id

private theorem known_replace {p : RTL.program} (shape : Shaped p.prog_defs) :
    RTL.is_known_runtime_function (prog_defmap (replaceLeaf p)) =
      RTL.is_known_runtime_function (prog_defmap p) := by
  funext ros
  cases ros with
  | inl r => rfl
  | inr id => exact known_fold p.prog_defs _ _ shape (fun _ => rfl) id

private theorem replace_constprop {p q : RTL.program} (shape : Shaped p.prog_defs)
    (h : Constprop.transf_program Build.config p = q) :
    Constprop.transf_program Build.config (replaceLeaf p) = replaceLeaf q := by
  subst h
  show transform_program (Constprop.transf_fundef Build.config
    (ValueAnalysis.romem_for Build.config (replaceLeaf p))) (replaceLeaf p) = _
  rw [romem_replace shape]
  exact replace_total rfl rfl rfl rfl rfl rfl rfl rfl rfl p

private theorem replace_cse {p q : RTL.program} (shape : Shaped p.prog_defs)
    (h : CSE.transf_program Build.config p = .OK q) :
    CSE.transf_program Build.config (replaceLeaf p) = .OK (replaceLeaf q) := by
  unfold CSE.transf_program at h ⊢
  rw [romem_replace shape, PassCongr.cse_fundef (known_replace shape)]
  exact replace_pass (f := CSE.transf_fundef Build.config (prog_defmap p) (ValueAnalysis.romem_for Build.config p)) rfl rfl rfl rfl rfl rfl rfl rfl rfl h

private theorem replace_deadcode {p q : RTL.program} (shape : Shaped p.prog_defs)
    (h : Deadcode.transf_program Build.config p = .OK q) :
    Deadcode.transf_program Build.config (replaceLeaf p) = .OK (replaceLeaf q) := by
  unfold Deadcode.transf_program at h ⊢
  rw [romem_replace shape, PassCongr.deadcode_fundef (known_replace shape)]
  exact replace_pass (f := Deadcode.transf_fundef Build.config (prog_defmap p) (ValueAnalysis.romem_for Build.config p)) rfl rfl rfl rfl rfl rfl rfl rfl rfl h

set_option maxRecDepth 100000 in
private theorem shaped_renumbered : Shaped Build.denseRTL.renumbered.prog_defs :=
  shaped_of (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem shaped_cpRenumbered : Shaped Build.denseRTL.cpRenumbered.prog_defs :=
  shaped_of (by decide +kernel)
set_option maxRecDepth 100000 in
private theorem shaped_cse : Shaped Build.denseRTL.cse.prog_defs :=
  shaped_of (by decide +kernel)

private theorem constprop_eq :
    Constprop.transf_program Build.config (replaceLeaf Build.denseRTL.renumbered) =
      replaceLeaf Build.denseRTL.propagated :=
  replace_constprop shaped_renumbered Build.denseRTL.propagated.pass_eq

private theorem cpRenumber_eq :
    Renumber.transf_program (replaceLeaf Build.denseRTL.propagated) = replaceLeaf Build.denseRTL.cpRenumbered :=
  (replace_total (f := Renumber.transf_fundef) rfl rfl rfl rfl rfl rfl rfl rfl rfl _).trans (congrArg replaceLeaf Build.denseRTL.cpRenumbered_eq)

private theorem cse_eq :
    CSE.transf_program Build.config (replaceLeaf Build.denseRTL.cpRenumbered) = .OK (replaceLeaf Build.denseRTL.cse) :=
  replace_cse shaped_cpRenumbered Build.denseRTL.cse.pass_eq

private theorem deadcode_eq :
    Deadcode.transf_program Build.config (replaceLeaf Build.denseRTL.cse) = .OK (replaceLeaf Build.denseRTL.deadcode) :=
  replace_deadcode shaped_cse Build.denseRTL.deadcode.pass_eq

set_option maxRecDepth 100000 in
private theorem external_backend : Build.finishBackend (replaceLeaf Build.denseRTL.live) = .OK externalTarget := by
  have alloc := replace_pass (f := Allocation.transf_fundef Build.config (Allocator.regalloc Build.config .empty)) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseLTL.allocation_eq
  have tunnel := replace_total (f := Tunneling.tunnel_fundef) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseLTL.program
  have linear := replace_pass (f := Linearize.transf_fundef Prototype.enumeration) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseLinear.linearized_eq
  have clean := replace_total (f := CleanupLabels.transf_fundef) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseLinear.linearized
  have mach := replace_pass (f := Stacking.transf_fundef Build.config) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseMach.program_eq
  have asm := replace_pass (f := X86.Asmgen.transf_fundef) rfl rfl rfl rfl rfl rfl rfl rfl rfl Build.denseAsm.program_eq
  have allocated : Allocation.transf_program Build.config (Allocator.regalloc Build.config .empty)
      (replaceLeaf Build.denseRTL.live) = .OK (replaceLeaf Build.denseLTL.program) := alloc
  have tunneled : Tunneling.tunnel_program (replaceLeaf Build.denseLTL.program) =
      replaceLeaf Build.denseLTL.tunneled :=
    tunnel.trans (congrArg replaceLeaf Build.denseLTL.tunneled_eq)
  have linearized : Linearize.transf_program Prototype.enumeration (replaceLeaf Build.denseLTL.tunneled) =
      .OK (replaceLeaf Build.denseLinear.linearized) := linear
  have cleaned : CleanupLabels.transf_program (replaceLeaf Build.denseLinear.linearized) =
      replaceLeaf Build.denseLinear.cleaned :=
    clean.trans (congrArg replaceLeaf Build.denseLinear.cleaned_eq)
  have stacked : Stacking.transf_program Build.config (replaceLeaf Build.denseLinear.cleaned) =
      .OK (replaceLeaf Build.denseMach.program) := mach
  have assembled : X86.Asmgen.transf_program (replaceLeaf Build.denseMach.program) =
      .OK externalTarget := asm
  simp only [Build.finishBackend, allocated, apply_total, apply_partial,
    tunneled, linearized, cleaned, stacked, assembled]

-- Certify the switch table used by instruction selection for processnode.
private def cases : List (Z × Nat) :=
  (List.range 5).map fun i => (ZArith.BinInt.Z.of_nat i, i)

private def tree : comptree :=
  let z := ZArith.BinInt.Z.of_nat
  .CTiflt (z 2) (.CTifeq (z 0) 0 (.CTaction 1))
    (.CTifeq (z 2) 2 (.CTifeq (z 3) 3 (.CTifeq (z 4) 4 (.CTaction 5))))

private theorem tree_eq : Prototype.compileSwitch Lib.Integers.Int.modulus 5 cases = tree := by cbv

private def checkedSwitch (m : Z) (d : Nat) (cs : table) : comptree :=
  if m = Lib.Integers.Int.modulus ∧ d = 5 ∧ (show List (Z × Nat) from cs) = cases
  then tree else Prototype.compileSwitch m d cs

private def checkedSelector : Selection.SelectionOracle :=
  { Prototype.selectionFor Build.config with compileSwitch := checkedSwitch }

private theorem checkedSelector_eq : checkedSelector = Prototype.selectionFor Build.config := by
  have h : checkedSwitch = Prototype.compileSwitch := by
    funext m d cs
    unfold checkedSwitch
    split
    · next h => obtain ⟨rfl, rfl, rfl⟩ := h; exact tree_eq.symm
    · rfl
  unfold checkedSelector
  rw [h]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
kernel_rfl cminor_eq : apply_partial _ _ (Cshmgen.transl_program externalSource) Cminorgen.transl_program = .OK (replaceLeaf Build.denseCminor)
private def select := Selection.sel_program Build.config checkedSelector

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_rfl select_checked : select (replaceLeaf Build.denseCminor) = .OK (replaceLeaf Build.denseCminorSel)

private theorem select_eq :
    Selection.sel_program Build.config (Prototype.selectionFor Build.config) (replaceLeaf Build.denseCminor) =
      .OK (replaceLeaf Build.denseCminorSel) := by
  rw [← checkedSelector_eq]
  exact select_checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run rtl_eq : RTLgen.transl_program (replaceLeaf Build.denseCminorSel) = .OK (replaceLeaf Build.denseRTL.generated)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run inline_eq : Build.denseRTL.inline (replaceLeaf Build.denseRTL.generated) = .OK (replaceLeaf Build.denseRTL.inlined)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run renumber_eq : Renumber.transf_program (replaceLeaf Build.denseRTL.inlined) = replaceLeaf Build.denseRTL.renumbered
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
kernel_run unused_eq : Unusedglob.transform_program (replaceLeaf Build.denseRTL.deadcode) = .OK (replaceLeaf Build.denseRTL.live)

set_option maxRecDepth 100000 in
/-- The configured Clight compiler produces exactly the assembly program used
    by the hybrid external calls. -/
theorem compileExternal_eq : compileExternal = .OK externalTarget := by
  unfold compileExternal transf_clight2_program
  rw [cminor_eq]
  exact Build.backend_of_passes select_eq rtl_eq inline_eq renumber_eq constprop_eq cpRenumber_eq cse_eq
    deadcode_eq unused_eq external_backend

end NautyVerified.Hybrid
