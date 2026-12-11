import CompCert4Lean.Allocator.XTL

namespace NautyVerified.Build.AllocationXTL
open CompCert4Lean Allocator Backend
open Foundation.Numbers.Rocq.Coq

def emitBlocks (configuration : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (ranges : RangeState) (parameters : IndexMap)
    (instructions : Array (RTL.node × RTL.instruction)) : Except String XFunction := do
  let entryNode := PArith.BinPos.Pos.of_nat
    (1 + instructions.foldl (fun highest pair => max highest (regKey pair.1)) 0)
  let action : BuildM (Array XBlock) := do
    let mut blocks := #[]
    for index in [:instructions.size] do
      let some (node, instruction) := instructions[index]? | throw "invalid compact RTL index"
      let info := ranges.entries[index]?.getD {}
      let code ← makeBlock configuration source.fn_sig types ranges info instruction
      blocks := blocks.push { source := node, instructions := code
                              successors := info.successors, predecessors := info.predecessors }
    let some entry := instructions.toList.findIdx? (fun pair => regKey pair.1 == regKey source.fn_entrypoint) |
      throw "missing RTL entry point"
    let locations ← fixedPairs (Conventions.loc_parameters configuration source.fn_sig)
    let destinations := source.fn_params.map fun register =>
      rangeRoot ranges.parents ((parameters[regKey register]?).getD 0)
    let code ← parallel locations destinations
    let some first := blocks[entry]? | throw "missing compact entry block"
    blocks := blocks.set! entry { first with predecessors := blocks.size :: first.predecessors }
    return blocks.push { source := entryNode
                         instructions := code ++ [.branch source.fn_entrypoint]
                         successors := [entry] }
  let (blocks, state) ← action.run {
    variables := ranges.variables, fixedLocations := some fixedMachineLocations }
  return { signature := source.fn_sig, stacksize := source.fn_stacksize
           variables := state.variables, blocks, entry := blocks.size - 1 }


theorem build_of_ranges (c : Config.CompilerConfig) (f : RTL.function) (e : RTLtyping.regenv)
    (ranges : RangeState) (params : IndexMap) (ins : Array (RTL.node × RTL.instruction)) (x : XFunction)
    (hr : splitLiveRanges f e = .ok (ranges, params, ins))
    (he : emitBlocks c f e ranges params ins = .ok x) : buildXTL c f e = .ok x := by
  unfold buildXTL
  rw [hr]
  exact he

def root (get : Nat → Option Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    let parent := (get i).getD i
    if parent == i then i else root get fuel parent

private theorem search_eq (p : Array Nat) (fuel i : Nat) :
    rangeRoot.search p fuel i = root (fun k => p[k]?) fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => simp [rangeRoot.search, root, ih]

theorem root_eq (p : Array Nat) (get : Nat → Option Nat) (n : Nat)
    (hg : (fun i => p[i]?) = get) (hn : p.size = n) : rangeRoot p = root get n := by
  funext k
  rw [rangeRoot, search_eq, hg, hn]

end NautyVerified.Build.AllocationXTL
