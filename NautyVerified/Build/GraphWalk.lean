import NautyVerified.Build.GraphStore

namespace NautyVerified.Build.GraphWalk
open CompCert4Lean Allocator X86.Machregs GraphActions GraphStore

def code {σ} (ops : Ops σ) (cfg : Config.CompilerConfig) (f : XFunction)
    (ins : List XInstruction) (l : IndexSet) (s : σ) :=
  ins.foldr (fun i (after, g) => (liveBefore f i after, instruction ops cfg f i after g)) (l, s)

private theorem code_map {σ τ} {a : Ops σ} {b : Ops τ} {map : σ → τ}
    (h : Hom a b map) (cfg : Config.CompilerConfig) (f : XFunction) (xs : List XInstruction)
    (l : IndexSet) (s : σ) :
    Prod.map id map (code a cfg f xs l s) = code b cfg f xs l (map s) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (liveBefore f i (code a cfg f xs l s).1,
      map (instruction a cfg f i (code a cfg f xs l s).1 (code a cfg f xs l s).2)) =
      (liveBefore f i (code b cfg f xs l (map s)).1,
      instruction b cfg f i (code b cfg f xs l (map s)).1 (code b cfg f xs l (map s)).2)
    rw [← ih, instruction_map h]
    rfl

def block {σ} (ops : Ops σ) (cfg : Config.CompilerConfig) (f : XFunction)
    (l : Liveness) (s : σ) (i : Nat) :=
  match f.blocks[i]? with
  | none => s
  | some b => (code ops cfg f b.instructions (l.after[i]?.getD {}) s).2

private theorem block_map (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness) (s : Store) (i : Nat) :
    decode f.variables.size (block operations cfg f l s i) =
      block production cfg f l (decode f.variables.size s) i := by
  unfold block
  split
  · rfl
  · exact congrArg Prod.snd (code_map (hom f.variables.size) _ _ _ _ _)

def finish (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness) (s : Store) :=
  operations.destroyed destroyed_at_function_entry (l.before[f.entry]?.getD {})
    ((List.range' 0 f.blocks.size).foldl (block operations cfg f l) s)

private theorem production_eq (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness) :
    buildInterference cfg f l =
      production.destroyed destroyed_at_function_entry (l.before[f.entry]?.getD {})
        ((List.range' 0 f.blocks.size).foldl (block production cfg f l) (empty f.variables.size)) := by
  unfold buildInterference
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  let body (i : Nat) (g : Interference) : Id (ForInStep Interference) :=
    pure (.yield (block production cfg f l g i))
  change graphDestroyed _ _ (forIn (m := Id) _ _ _) = _
  have hloop : (forIn (m := Id) (List.range' 0 [:f.blocks.size].size) (empty f.variables.size) body) =
      (List.range' 0 f.blocks.size).foldl (block production cfg f l) (empty f.variables.size) := by
    simp only [body, List.forIn_pure_yield_eq_foldl]
    simp [Std.Legacy.Range.size, pure]
  rw [← hloop]
  congr 1
  apply congrArg (forIn (m := Id) (List.range' 0 [:f.blocks.size].size) (empty f.variables.size))
  funext i g
  cases e : f.blocks[i]? <;> simp [e, body, block, code, instruction_eq]

theorem run_eq (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness) :
    buildInterference cfg f l = decode f.variables.size (finish cfg f l {}) := by
  rw [production_eq]
  unfold finish
  rw [(hom _).destroyed, fold_map _ _ _ (block_map cfg f l), empty_eq]

end NautyVerified.Build.GraphWalk
