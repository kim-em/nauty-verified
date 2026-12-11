import NautyVerified.Build.KernelRun
namespace NautyVerified.Build
universe u v w
private def listForIn {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (a : Array α) (b : β) (f : (x : α) → x ∈ a → β → m (ForInStep β)) : m β :=
  List.forIn' a.toList b (fun x h => f x (Array.mem_toList_iff.mp h))
theorem array_for_eq : @Array.forIn'.{u,v,w} = @listForIn := by
  funext α β m inst a b f
  exact (Array.forIn'_toList (f := fun x h => f x (Array.mem_toList_iff.mp h))).symm

private def listSet {α : Type u} (xs : Array α) (i : Nat) (a : α) : Array α :=
  (xs.toList.set i a).toArray

theorem array_set_eq : @Array.set!.{u} = @listSet := by
  funext α xs i a
  apply Array.toList_inj.mp
  simp [listSet]

@[instance_reducible] private def listGet {α : Type u} : GetElem? (Array α) Nat α (fun xs i => i < xs.size) :=
  { Array.instGetElem?NatLtSize with getElem? := fun xs i => xs.toList[i]? }

theorem array_get_eq : @Array.instGetElem?NatLtSize.{u} = @listGet := by
  funext α
  unfold listGet Array.instGetElem?NatLtSize
  congr 1
  funext xs i
  exact Array.getElem?_toList.symm


private def listFold {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : β → α → m β) (b : β) (xs : Array α) (start stop : Nat) : m β :=
  (xs.toList.extract start stop).foldlM f b

theorem array_fold_eq : @Array.foldlM.{u,v,w} = @listFold := by
  funext α β m inst f b xs start stop
  unfold listFold
  rw [Array.foldlM_start_stop, ← Array.foldlM_toList, Array.toList_extract]

end NautyVerified.Build
