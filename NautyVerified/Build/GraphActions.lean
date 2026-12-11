import CompCert4Lean.Allocator.Analyses

namespace NautyVerified.Build.GraphActions

open CompCert4Lean Allocator Common.AST Backend.Locations X86.Machregs

/-- Primitive updates issued by the allocator's instruction analysis. -/
structure Ops (σ : Type) where
  charge : List Nat → Nat → Nat → Bool → Bool → σ → σ
  preference : Nat → Nat → σ → σ
  live : Nat → IndexSet → σ → σ
  pairwise : List Nat → σ → σ
  destroyed : List mreg → IndexSet → σ → σ

def production : Ops Interference :=
  ⟨Allocator.charge, graphPreference, graphLive, graphPairwise, graphDestroyed⟩

def costs {σ : Type} (ops : Ops σ) (function : XFunction) (instruction : XInstruction)
    (graph : σ) : σ :=
  match instruction with
  | .move source destination =>
      if fixedStack function source then ops.charge [destination] 0 0 false true graph
      else if fixedStack function destination then ops.charge [source] 0 0 false true graph
      else ops.charge [source, destination] 1 1 false false graph
  | .reload source destination => ops.charge [destination] 0 1 true false (ops.charge [source] 1 1 false false graph)
  | .spill source destination => ops.charge [source] 0 1 true false (ops.charge [destination] 1 1 false false graph)
  | .parmove sources destinations integerTemp floatTemp =>
      ops.charge [integerTemp, floatTemp] 0 0 true false (ops.charge (sources ++ destinations) 1 1 false false graph)
  | .op _ arguments result | .load _ _ arguments result | .store _ _ arguments result =>
      ops.charge (result :: arguments) 10 1 false false graph
  | .call _ target _ _ | .tailcall _ target _ => ops.charge (targetUses target) 10 1 false false graph
  | .builtin (.EF_annot ..) _ _ | .builtin (.EF_debug ..) _ _ => graph
  | .builtin external arguments result =>
      let args := params_of_builtin_args arguments
      let results := params_of_builtin_res result
      match external with
      | .EF_vstore _ | .EF_memcpy .. => ops.charge results 0 0 true false (ops.charge args 10 1 false false graph)
      | .EF_annot_val .. => ops.charge (args ++ results) 1 1 false false graph
      | _ => ops.charge (args ++ results) 10 1 false false graph
  | .cond _ arguments _ _ => ops.charge arguments 10 1 false false graph
  | .jumptable argument _ => ops.charge [argument] 10 1 false false graph
  | _ => graph

def instruction {σ : Type} (ops : Ops σ) (configuration : Config.CompilerConfig) (function : XFunction)
    (instruction : XInstruction) (live : IndexSet) (graph : σ) : σ := Id.run do
  let mut graph := costs ops function instruction graph
  match instruction with
  | .move source destination | .reload source destination | .spill source destination =>
      graph := ops.live destination (live.erase source) (ops.preference source destination graph)
      if incoming function source then graph := ops.live (machineIndex temp_for_parent_frame) live graph
  | .parmove sources destinations integerTemp floatTemp =>
      for (source, destination) in sources.zip destinations do graph := ops.preference source destination graph
      let across := setRemove destinations live
      for destination in integerTemp :: floatTemp :: destinations do graph := ops.live destination across graph
      graph := ops.pairwise destinations graph
      graph := ops.live integerTemp (setOfList (sources ++ destinations)) graph
      graph := ops.live floatTemp (setOfList (sources ++ destinations)) graph
      if sources.any (incoming function) then
        graph := ops.live (machineIndex temp_for_parent_frame) (addUses destinations across) graph
  | .op operation arguments result =>
      graph := ops.live result live graph
      if twoAddress operation then
        if let source :: rest := arguments then
          graph := ops.preference source result graph
          graph := ops.live result ((addUses rest live).erase source) graph
      graph := ops.destroyed (destroyed_by_op operation) (live.erase result) graph
  | .load chunk address _ result =>
      graph := ops.destroyed (destroyed_by_load chunk address) (live.erase result) (ops.live result live graph)
  | .store chunk address _ _ => graph := ops.destroyed (destroyed_by_store chunk address) live graph
  | .call _ target _ results =>
      graph := ops.destroyed (X86.Conventions1.destroyed_at_call configuration) (setRemove results live) graph
      graph := ops.destroyed [.AX] (setOfList (targetUses target)) graph
  | .tailcall _ target _ =>
      graph := ops.destroyed (.AX :: integerRemaining) (setOfList (targetUses target)) graph
  | .builtin external arguments result =>
      let results := params_of_builtin_res result
      let across := setRemove results live
      for result in results do graph := ops.live result across graph
      graph := ops.pairwise results graph
      graph := ops.destroyed (destroyed_by_builtin external) across graph
      match external, arguments, result with
      | .EF_annot_val .., [.BA source], .BR destination => graph := ops.preference source destination graph
      | .EF_inline_asm _ _ clobbers, _, _ =>
          graph := ops.destroyed (destroyed_by_clobber clobbers)
            (setOfList (params_of_builtin_args arguments ++ results)) graph
      | _, _, _ => pure ()
  | .cond condition _ _ _ => graph := ops.destroyed (destroyed_by_cond condition) live graph
  | .jumptable _ _ => graph := ops.destroyed destroyed_by_jumptable live graph
  | _ => pure ()
  return graph


theorem instruction_eq (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction)
    (l : IndexSet) (g : Interference) :
    instruction production cfg f i l g = instructionInterference cfg f i l g := by
  cases i <;> rfl

structure Hom {σ τ : Type} (a : Ops σ) (b : Ops τ) (map : σ → τ) : Prop where
  charge : ∀ xs n k u s x, map (a.charge xs n k u s x) = b.charge xs n k u s (map x)
  pref : ∀ i j x, map (a.preference i j x) = b.preference i j (map x)
  live : ∀ i l x, map (a.live i l x) = b.live i l (map x)
  pairwise : ∀ xs x, map (a.pairwise xs x) = b.pairwise xs (map x)
  destroyed : ∀ rs l x, map (a.destroyed rs l x) = b.destroyed rs l (map x)

variable {σ τ : Type} {a : Ops σ} {b : Ops τ} {map : σ → τ}

private theorem costs_map (h : Hom a b map) (f : XFunction) (i : XInstruction) (g : σ) :
    map (costs a f i g) = costs b f i (map g) := by
  cases i <;> simp only [costs] <;> repeat' split
  all_goals first | rfl | simp only [h.charge]

theorem fold_map {ι : Type} (xs : List ι) (step : σ → ι → σ) (step' : τ → ι → τ)
    (h : ∀ x i, map (step x i) = step' (map x) i) (g : σ) :
    map (xs.foldl step g) = xs.foldl step' (map g) := by
  induction xs generalizing g with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, ih, h]

private theorem for_map {ι υ : Type} (xs : List ι) (step : ι → υ → υ) (g : υ) :
    forIn (m := Id) xs g (fun i x => ForInStep.yield (step i x)) = xs.foldl (fun x i => step i x) g :=
  List.forIn_pure_yield_eq_foldl (m := Id) step g

private theorem pref_map (h : Hom a b map) (xs : List (Nat × Nat)) (g : σ) :
    map (xs.foldl (fun s i => a.preference i.1 i.2 s) g) =
      xs.foldl (fun s i => b.preference i.1 i.2 s) (map g) :=
  fold_map xs _ _ (fun s i => h.pref i.1 i.2 s) g

private theorem live_map (h : Hom a b map) (l : IndexSet) (xs : List Nat) (g : σ) :
    map (xs.foldl (fun s i => a.live i l s) g) = xs.foldl (fun s i => b.live i l s) (map g) :=
  fold_map xs _ _ (fun s i => h.live i l s) g

theorem instruction_map (h : Hom a b map) (cfg : Config.CompilerConfig) (f : XFunction)
    (i : XInstruction) (l : IndexSet) (g : σ) :
    map (instruction a cfg f i l g) = instruction b cfg f i l (map g) := by
  cases i <;> simp only [instruction, Id.run, bind, pure, for_map]
  all_goals repeat' split
  all_goals simp only [h.pref, h.live, h.destroyed, h.pairwise, costs_map h,
    pref_map h, live_map h]

end NautyVerified.Build.GraphActions
