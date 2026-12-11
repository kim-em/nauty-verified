import NautyVerified.Build.AllocationXTL
namespace NautyVerified.Build.AllocationXTL
open CompCert4Lean Allocator Backend
open Foundation.Numbers.Rocq.Coq

abbrev Ins := Array (RTL.node × RTL.instruction)
abbrev Progress := Array XBlock × BuildState

def emitOne (c : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv) (r : RangeState)
    (ins : Ins) (bs : Array XBlock) (i : Nat) : BuildM (Array XBlock) := do
  let some (node, instr) := ins[i]? | throw "invalid compact RTL index"
  let info := r.entries[i]?.getD {}
  let code ← makeBlock c f.fn_sig env r info instr
  return bs.push { source := node, instructions := code, successors := info.successors, predecessors := info.predecessors }

def entry (c : Config.CompilerConfig) (f : RTL.function) (r : RangeState) (p : IndexMap) (ins : Ins)
    (bs : Array XBlock) : BuildM (Array XBlock) := do
  let entryNode := PArith.BinPos.Pos.of_nat
    (1 + ins.foldl (fun highest pair => max highest (regKey pair.1)) 0)
  let some e := ins.toList.findIdx? (fun pair => regKey pair.1 == regKey f.fn_entrypoint) |
    throw "missing RTL entry point"
  let locs ← fixedPairs (Conventions.loc_parameters c f.fn_sig)
  let dests := f.fn_params.map fun reg => rangeRoot r.parents ((p[regKey reg]?).getD 0)
  let code ← parallel locs dests
  let some first := bs[e]? | throw "missing compact entry block"
  let bs := bs.set! e { first with predecessors := bs.size :: first.predecessors }
  return bs.push { source := entryNode, instructions := code ++ [.branch f.fn_entrypoint], successors := [e] }

def initial (r : RangeState) : Progress := (#[], { variables := r.variables, fixedLocations := some fixedMachineLocations })

def emitStep (c : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv) (r : RangeState)
    (ins : Ins) (s : Progress) (i : Nat) := (emitOne c f env r ins s.1 i).run s.2

def close (c : Config.CompilerConfig) (f : RTL.function) (r : RangeState) (p : IndexMap) (ins : Ins)
    (s : Progress) : Except String XFunction := do
  let (bs, st) ← (entry c f r p ins s.1).run s.2
  return { signature := f.fn_sig, stacksize := f.fn_stacksize, variables := st.variables, blocks := bs, entry := bs.size - 1 }

private def rawStep (c : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv) (r : RangeState)
    (ins : Ins) (i : Nat) (bs : Array XBlock) : BuildM (ForInStep (Array XBlock)) := do
  match ins[i]? with
  | some (n, instr) =>
    let info := r.entries[i]?.getD {}
    let code ← makeBlock c f.fn_sig env r info instr
    return .yield (bs.push { source := n, instructions := code, successors := info.successors, predecessors := info.predecessors })
  | none =>
    throw "invalid compact RTL index"
    return .yield bs

private def yieldStep (g : Array XBlock → Nat → BuildM (Array XBlock)) (i : Nat) (bs : Array XBlock) :
    BuildM (ForInStep (Array XBlock)) := do return .yield (← g bs i)

private theorem raw_eq (c : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv) (r : RangeState)
    (ins : Ins) : rawStep c f env r ins = yieldStep (emitOne c f env r ins) := by
  funext i bs
  cases h : ins[i]? with
  | none => simp only [rawStep, yieldStep, emitOne, h]; rfl
  | some p =>
    rcases p with ⟨n, instr⟩
    simp [rawStep, yieldStep, emitOne, h]

private def assemble (c : Config.CompilerConfig) (f : RTL.function) (r : RangeState) (p : IndexMap) (ins : Ins)
    (each : Nat → Array XBlock → BuildM (ForInStep (Array XBlock))) : Except String XFunction := do
  let action : BuildM (Array XBlock) := do
    let bs ← forIn [:ins.size] (#[] : Array XBlock) each
    entry c f r p ins bs
  let (bs, st) ← action.run (initial r).2
  return { signature := f.fn_sig, stacksize := f.fn_stacksize, variables := st.variables, blocks := bs, entry := bs.size-1 }

private theorem gather (g : Array XBlock → Nat → BuildM (Array XBlock)) (n : Nat) :
    forIn [:n] (#[] : Array XBlock) (yieldStep g) = (List.range n).foldlM g #[] := by
  change forIn [:n] #[] (fun i bs => do return .yield (← g bs i)) = _
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, List.forIn_yield_eq_foldlM]
  simp [Std.Legacy.Range.size, List.range_eq_range']

private theorem collect (g : Array XBlock → Nat → BuildM (Array XBlock)) (xs : List Nat) (s : Progress) :
    (xs.foldlM g s.1).run s.2 = xs.foldlM (fun v i => (g v.1 i).run v.2) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldlM_cons, StateT.run_bind]
    apply congrArg (Bind.bind _)
    funext x
    exact ih x

theorem emit_of_steps (c : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv)
    (r : RangeState) (p : IndexMap) (ins : Ins) (s : Progress) (x : XFunction)
    (hs : (List.range ins.size).foldlM (emitStep c f env r ins) (initial r) = .ok s)
    (he : close c f r p ins s = .ok x) : emitBlocks c f env r p ins = .ok x := by
  have orig : emitBlocks c f env r p ins = assemble c f r p ins (rawStep c f env r ins) := by
    unfold emitBlocks assemble
    apply congrArg (fun v : Except String (Array XBlock × BuildState) => (do
      let (bs, st) ← v
      return ({ signature := f.fn_sig, stacksize := f.fn_stacksize, variables := st.variables, blocks := bs, entry := bs.size-1 } : XFunction) : Except String XFunction))
    apply congrArg (fun m : BuildM (Array XBlock) => m.run (initial r).2)
    apply congrArg (fun m : BuildM (Array XBlock) => m >>= entry c f r p ins)
    congr 1
    funext i bs
    cases hi : ins[i]? with
    | none => simp [rawStep, hi]
    | some p => rcases p with ⟨n, instr⟩; simp [rawStep, hi]
  rw [orig]
  rw [raw_eq]
  unfold assemble
  rw [gather]
  dsimp only
  rw [StateT.run_bind]
  have hc := collect (emitOne c f env r ins) (List.range ins.size) (initial r)
  change ((List.range ins.size).foldlM (emitOne c f env r ins) #[]).run (initial r).2 = _ at hc
  rw [hc.trans hs]
  exact he

end NautyVerified.Build.AllocationXTL
