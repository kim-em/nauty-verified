import NautyVerified.Build.KernelArrays
import CompCert4Lean.Allocator.Coloring

namespace NautyVerified.Build.ColorWorkInit

open CompCert4Lean Allocator

def start (f : XFunction) (g : Interference) : ColoringState :=
  let active := g.present.foldl (fun result index =>
    if precolored f index then result else result.insert index) {}
  { graph := g, active, activeCache := IndexSetCache.ofSet active f.variables.size
    parents := (List.range f.variables.size).toArray
    nodeMoves := Array.replicate f.variables.size {} }

def addMoves (ctx : AllocationContext) (f : XFunction) (g : Interference)
    (left : Nat) (s : ColoringState) : ColoringState := Id.run do
  let mut s := s
  for right in (g.preferences[left]?.getD {}).toList do
    if left < right && nodeClass f g left == nodeClass f g right &&
        registerNode f left && registerNode f right && !(precolored f left && precolored f right) then
      let allowed := fun index => match (variableInfo f index).fixed with
        | some (.R register) => (registerPool ctx (machineClass register)).any (regEqual register)
        | _ => true
      if allowed left && allowed right then
        let move := s.moves.size
        let l := (s.nodeMoves[left]?.getD {}).insert move
        let r := (s.nodeMoves[right]?.getD {}).insert move
        let nodeMoves := s.nodeMoves.set! left l
        s := { s with moves := s.moves.push (left,right), workMoves := s.workMoves.insert move
                      nodeMoves := nodeMoves.set! right r }
  return s

def moves (ctx : AllocationContext) (f : XFunction) (g : Interference)
    (s : ColoringState) : ColoringState := Id.run do
  let mut s := s
  for left in g.present.toList do
    s := addMoves ctx f g left s
  return s

def degrees (f : XFunction) (s : ColoringState) : ColoringState :=
  { s with degrees := (List.range f.variables.size).toArray.map (uncachedDegree f s) }

def classifyNodes (ctx : AllocationContext) (f : XFunction) (active : IndexSet)
    (s : ColoringState) : ColoringState := refreshNodes ctx f active s

theorem initial_eq (ctx : AllocationContext) (f : XFunction) (g : Interference) :
    initialColoring ctx f g =
      let s := start f g
      classifyNodes ctx f s.active (degrees f (moves ctx f g s)) := by
  rfl

end NautyVerified.Build.ColorWorkInit
