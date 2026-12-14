import NautyVerified.Proofs.Isautom.Scan
import NautyVerified.Proofs.Refine.CellsCall
import NautyVerified.Proofs.IsautomCore.Hex
import NautyVerified.Proofs.IsautomCore.Spec

/-!
# The footprint premises of `isautom_core`

From the graph and `perm` that `isautom` passes, the premises of
`Footprint.Sem IsautomCore.spec`: the regions (`locate_core`), their bytes (`readAll_core`),
the model's run (`run_core`, by `IsautomCore.run_isautom`), and the certificate
(`cert_core`, by `Footprint.sem_of_agrees`). The routine writes nothing, so the exit memory is
the entry memory.
-/

namespace NautyVerified.Proofs.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open NautyVerified.RefineCells (byteNat natByte words intAt wordAt)
open NautyVerified.Proofs.Graph (GraphAt)
open Hex.GraphIso.Nauty (VSet Ctx)

/-- `isautom_core`'s arguments, as `isautom` passes them (`digraph = FALSE`). -/
def coreArgs (bg : block) (gofs : ptrofs) (bpm : block) (pofs : ptrofs) (n M : Nat) : List val :=
  [.Vptr bg gofs, .Vptr bpm pofs, .Vint (ir 0), .Vint (ir M), .Vint (ir n)]

/-- The two regions, as `locate` finds them. -/
def coreLocs (n M : Nat) (bg : block) (gofs : ptrofs) (bpm : block) (pofs : ptrofs) :
    List Hybrid.Footprint.Loc :=
  [⟨bg, gofs, 8 * M * n, false, true⟩, ⟨bpm, pofs, 4 * n, false, false⟩]

theorem locate_core {n M : Nat} {bg : block} {gofs : ptrofs} {bpm : block} {pofs : ptrofs}
    (hM : M < 2147483648) (hn : n < 2147483648) :
    Hybrid.Footprint.locate (coreArgs bg gofs bpm pofs n M ++ [])
      (IsautomCore.spec.regions ((coreArgs bg gofs bpm pofs n M ++ []).map Hybrid.Footprint.view)) =
      some (coreLocs n M bg gofs bpm pofs) := by
  simp only [IsautomCore.spec, IsautomCore.regions, coreArgs, List.cons_append, List.nil_append,
    List.append_nil, List.map_cons, List.map_nil, Hybrid.Footprint.view, RefineCells.len,
    List.getElem?_cons_succ, List.getElem?_cons_zero, signed_ir hM, signed_ir hn, Int.toNat_natCast]
  simp only [Hybrid.Footprint.locate, List.getElem?_cons_succ, List.getElem?_cons_zero, padd0,
    Option.map_some, coreLocs]

/-- The bytes `isautom_core` reads, decoded. -/
def coreIns (n M : Nat) (gw : Nat → Lib.Integers.int64) (perm : Array Nat) : List (List Nat) :=
  [words (fun i => bv64 (gw i)) (M * n), RefineCells.ints (fun i => (bv32 (ir (perm[i]! : Int))).toInt) n]

theorem readAll_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M : Nat} (hn0 : 0 < n) (hM1 : 0 < M)
    (hg : GraphAt m bg gofs gw rows M)
    (hp : ArrayAt m .Mint32 bpm (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n) :
    ∃ ins, Hybrid.Footprint.readAll m (coreLocs n M bg gofs bpm pofs) = some ins ∧
      ins.map (·.map byteNat) = coreIns n M gw perm := by
  obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨bpm, pofs, 4 * n, false, false⟩) (ls := [])
    rfl rfl hp hn0 rfl
  obtain ⟨i0, r0, e0⟩ := readAll_cons64 (l := ⟨bg, gofs, 8 * M * n, false, true⟩) (k := M * n)
    (Nat.mul_assoc _ _ _) rfl hg.arr (Nat.mul_pos hM1 hn0) r1
  exact ⟨_, r0, by simp only [List.map_cons, List.map_nil, e0, e1, coreIns]⟩

/-- The model's inputs. -/
def corePar (n M : Nat) (gw : Nat → Lib.Integers.int64) (perm : Array Nat) : IsautomCore.Par :=
  { n := n, m := M, digraph := 0, g := wordAt (words (fun i => bv64 (gw i)) (M * n)),
    perm := intAt (RefineCells.ints (fun i => (bv32 (ir (perm[i]! : Int))).toInt) n) }

theorem inputs_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {rows : Array (VSet n)} {perm : Array Nat} {M : Nat}
    (hg : GraphAt m bg gofs gw rows M) (hn0 : 0 < n) (hM64 : 64 * M < 2147483648)
    (hnM : n ≤ 64 * M) (hps : ∀ x < n, perm[x]! < n) :
    IsautomCore.Inputs (⟨rows⟩ : Ctx n) perm (corePar n M gw perm) where
  n_eq := rfl
  digraph_eq := rfl
  n_pos := hn0
  n_le := hnM
  m_lt := by show 64 * M < 2 ^ 31; omega
  rows := fun v hv => Graph.setRep_congr (hg.rep v hv) fun k hk => by
    simp only [IsautomCore.row, corePar] at hk ⊢
    have h1 := Nat.mul_le_mul_left M (show v + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    rw [Nat.mul_comm v M, wordAt_words (by omega)]
  permEq := fun i hi => by
    have := hps i hi
    show intAt _ i = _
    rw [intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; omega), toInt_ir ⟨by omega, by omega⟩]
  perm_lt := hps

/-- The computation on the viewed arguments and the bytes: the model's run. -/
theorem run_core {n : Nat} {bg : block} {gofs : ptrofs} {bpm : block} {pofs : ptrofs} {M : Nat}
    {gw : Nat → Lib.Integers.int64} {perm : Array Nat} {ins : List (List byte)}
    (hnlt : n < 2147483648) (hMlt : M < 2147483648)
    (hins : ins.map (·.map byteNat) = coreIns n M gw perm) {r : Int}
    (hrun : IsautomCore.run (corePar n M gw perm) = some r) :
    IsautomCore.spec.run ((coreArgs bg gofs bpm pofs n M ++ []).map Hybrid.Footprint.view) ins =
      some (.Vlong (lr r), (IsautomCore.encode (coreIns n M gw perm)).map (·.map natByte)) := by
  simp only [IsautomCore.spec, IsautomCore.callRun, coreArgs, List.cons_append, List.nil_append,
    List.append_nil, List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  rw [hins, show intOfZ (Lib.Integers.Int.signed (ir 0)) = ((0 : Nat) : Int) from
    signed_ir (show (0 : Nat) < 2147483648 by decide), signed_ir hMlt, signed_ir hnlt]
  simp only [IsautomCore.onBytes, coreIns, IsautomCore.decode]
  rw [if_pos ⟨by omega, by omega⟩]
  change Option.map _ (Option.map (fun r : Int => (r, IsautomCore.encode _))
    (IsautomCore.run (corePar n M gw perm))) = _
  rw [hrun]
  rfl

theorem disjoint_core {n M : Nat} {bg : block} {gofs : ptrofs} {bpm : block} {pofs : ptrofs}
    (hd : bg ≠ bpm) :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs (coreArgs bg gofs bpm pofs n M)
      IsautomCore.spec.fields ++ coreLocs n M bg gofs bpm pofs) := by
  simp only [Hybrid.Footprint.Disjoint, IsautomCore.spec, Hybrid.Footprint.fieldLocs, coreLocs,
    List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true]
  first | exact Or.inl hd | exact ⟨Or.inl hd⟩ | exact ⟨Or.inl hd, trivial⟩ | simp [Hybrid.Footprint.Apart, hd]

/-- The certificate of a call of `isautom_core` from `isautom`: the footprint call returns
HexGraphIso's `isautom` from the entry memory, and leaves its contents. -/
theorem cert_core {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {rows : Array (VSet n)} {bpm : block} {pofs : ptrofs}
    {perm : Array Nat} {M : Nat} {sg : Senv.t}
    (hg : GraphAt m bg gofs gw rows M)
    (hp : ArrayAt m .Mint32 bpm (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n)
    (hps : ∀ x < n, perm[x]! < n) (hn0 : 0 < n) (hM1 : 1 ≤ M) (hM64 : 64 * M < 2147483648)
    (hnM : n ≤ 64 * M) (hd : bg ≠ bpm) :
    IsautomCore.Cert sg (coreArgs bg gofs bpm pofs n M) m
      (.Vlong (lr (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1 else 0))) m := by
  obtain ⟨ins, hread, hins⟩ := readAll_core hn0 hM1 hg hp
  have hrun := IsautomCore.run_isautom (inputs_core hg hn0 hM64 hnM hps)
  refine Hybrid.Footprint.sem_of_agrees (S := IsautomCore.spec) (ptrs := [])
    (fun a ha => by simp only [coreArgs, List.mem_cons, List.not_mem_nil, or_false] at ha
                    rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial)
    rfl (locate_core (by omega) (by omega)) (disjoint_core hd) hread
    (run_core (by omega) (by omega) hins hrun) ?len ?wr (Hybrid.Footprint.Agrees.refl _ _) ?cont
  case len => simp [IsautomCore.encode, coreLocs]
  case wr =>
    intro p hp hwr
    simp only [IsautomCore.encode, coreLocs, List.map, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp at hwr
  case cont =>
    intro p hp hwr
    simp only [IsautomCore.encode, coreLocs, List.map, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp at hwr

end NautyVerified.Proofs.Isautom
