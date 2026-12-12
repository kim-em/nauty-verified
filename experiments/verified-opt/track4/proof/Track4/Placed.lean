import Kraken.X64.Syntax

/-!
# Placed code as a Kraken layout

The decoder returns directives paired with their sizes, and the loader places them at an
address. `placedLayout` is the Kraken `Layout` that gives each directive its decoded size, so the
placed code is `Layout.apply` of a program, the form Kraken's lemmas and tactics work with.
-/

namespace Track4

/-- A size is right for its directive: positive for an instruction, 0 for a label, and the data
size for data. -/
def SizeOk : Directive × Nat → Bool
  | (.instr _, n) => 0 < n
  | (.label _, n) => n == 0
  | (.byteArray arr, n) => n == arr.size
  | (.word bytes _, n) => n == bytes

/-- The layout of directives `ds` placed at `start`, with their given sizes. -/
@[instance_reducible]
def placedLayout (start : Int64) (ds : List (Directive × Nat)) : Kraken.Layout (ds.map Prod.fst) where
  start := start
  instrSize i := max 1 ((ds[i]?.map Prod.snd).getD 1)
  instrSize_pos _ := by omega

theorem placedLayout_size (start : Int64) (ds : List (Directive × Nat))
    (h : ds.all SizeOk) (i : Nat) (hi : i < ds.length) :
    (placedLayout start ds).size i = ds[i].2 := by
  have hok := List.all_eq_true.mp h ds[i] (List.getElem_mem hi)
  have hsz : (placedLayout start ds).instrSize i = max 1 ds[i].2 := by
    show max 1 _ = _
    simp [List.getElem?_eq_getElem hi]
  simp only [Kraken.Layout.size, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    hsz]
  generalize ds[i] = d at hok
  obtain ⟨d, n⟩ := d
  cases d <;> simp_all [SizeOk] <;> omega

/-- Placing sized directives is `Layout.apply` of their program under `placedLayout`. -/
theorem placed_eq_apply (start : Int64) (ds : List (Directive × Nat)) (h : ds.all SizeOk) :
    ({ startAddr := start, program := ds.map fun d => ⟨d.1, d.2⟩ } : Executable) =
      (placedLayout start ds).apply (ds.map Prod.fst) := by
  unfold Kraken.Layout.apply
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  simp only [List.length_map] at h1
  simp only [List.getElem_map, List.getElem_mapIdx, placedLayout_size start ds h i h1]

/-- Each string is smaller than the next. A linear check, unlike `Nodup`, so the kernel can
decide it for the thousands of labels of a whole program. -/
def Ascending : List String → Bool
  | a :: b :: l => decide (a < b) && Ascending (b :: l)
  | _ => true

theorem pairwise_of_ascending : ∀ {l : List String}, Ascending l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [Ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_ascending h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact String.lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem nodup_of_ascending {l : List String} (h : Ascending l = true) : l.Nodup :=
  List.nodup_iff_pairwise_ne.mpr ((pairwise_of_ascending h).imp fun h' e => by subst e; exact String.lt_irrefl _ h')

end Track4
