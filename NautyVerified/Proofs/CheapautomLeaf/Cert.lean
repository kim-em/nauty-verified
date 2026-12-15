import NautyVerified.Proofs.Isautom.CoreFoot
import NautyVerified.Proofs.CheapautomLeaf.Spec
import NautyVerified.Proofs.CheapautomLeaf.Hex

/-!
# The footprint certificate of `cheapautom`

From the premises of the C function's specification (`Cheapautom.cheapautomSpec`, the one
`Cheapautom.cheapautom_satisfies` proves and the dispatch uses, dense and sparse; restated here
so that `Cheapautom/Satisfies.lean` can import this module), the
premises of `Footprint.Sem CheapautomLeaf.spec`: the region (none for `n = 0`), its bytes,
the model's run (`result_hex`), and the certificate (`cert_call`, by
`Footprint.sem_of_agrees`). The function writes nothing, so the exit memory is the entry
memory.

`record`: the record obligation of `satisfies_internal` for a `Logic.recordedFunctions`
entry `{ fn := Source.dense.fn.cheapautom, cert := CheapautomLeaf.Cert … }`: the spec's pre
and post give the certificate.
-/

namespace NautyVerified.Proofs.CheapautomLeaf

set_option linter.unusedSimpArgs false

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Proofs.Refine NautyVerified.RefineCells.CB
open NautyVerified.RefineCells (byteNat natByte intAt)
open NautyVerified.CheapautomLeaf

/-- `cheapautom`'s arguments, as the search passes them (`digraph = FALSE`). -/
def callArgs (bp : block) (pofs : ptrofs) (level n : Nat) : List val :=
  [.Vptr bp pofs, .Vint (ir level), .Vint (ir 0), .Vint (ir n)]

/-- The region, as `locate` finds it. -/
def callLocs (n : Nat) (bp : block) (pofs : ptrofs) : List Hybrid.Footprint.Loc :=
  if n = 0 then [] else [⟨bp, pofs, 4 * n, false, false⟩]

theorem locate_call {n level : Nat} {bp : block} {pofs : ptrofs} (hn : n < 2147483648)
    (hl : level < 2147483648) :
    Hybrid.Footprint.locate (callArgs bp pofs level n ++ [])
      (CheapautomLeaf.spec.regions ((callArgs bp pofs level n ++ []).map Hybrid.Footprint.view)) =
      some (callLocs n bp pofs) := by
  simp only [CheapautomLeaf.spec, CheapautomLeaf.regions, callArgs, List.cons_append, List.nil_append,
    List.append_nil, List.map_cons, List.map_nil, Hybrid.Footprint.view, RefineCells.len,
    List.getElem?_cons_succ, List.getElem?_cons_zero, signed_ir hn, Int.toNat_natCast, callLocs]
  split
  · rfl
  · simp only [Hybrid.Footprint.locate, List.getElem?_cons_zero, padd0, Option.map_some]

/-- The bytes `cheapautom` reads, decoded. -/
def callIns (n : Nat) (ptn : Array Nat) : List (List Nat) :=
  if n = 0 then [] else [RefineCells.ints (fun i => (bv32 (ir (ptn[i]! : Int))).toInt) n]

theorem readAll_call {m : mem} {n : Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n) :
    ∃ ins, Hybrid.Footprint.readAll m (callLocs n bp pofs) = some ins ∧
      ins.map (·.map byteNat) = callIns n ptn := by
  by_cases hn : n = 0
  · subst hn; exact ⟨[], by simp [callLocs, Hybrid.Footprint.readAll], by simp [callIns]⟩
  · obtain ⟨i1, r1, e1⟩ := readAll_cons32 (l := ⟨bp, pofs, 4 * n, false, false⟩) (ls := [])
      rfl rfl hp (by omega) rfl
    exact ⟨[i1], by simp only [callLocs, if_neg hn]; exact r1,
      by simp only [List.map_cons, List.map_nil, e1, callIns, if_neg hn]⟩

theorem run_call {n level : Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {ins : List (List byte)} (hn : n < 2147483648) (hl : level < 2147483648)
    (hsm : ∀ x < n, ptn[x]! < 2147483648) (hs : ptn.size = n) (hlast : ptn[n - 1]! ≤ level)
    (hins : ins.map (·.map byteNat) = callIns n ptn) :
    CheapautomLeaf.spec.run ((callArgs bp pofs level n ++ []).map Hybrid.Footprint.view) ins =
      some (.Vint (ir (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1 else 0)),
        (callIns n ptn).map (·.map natByte)) := by
  simp only [CheapautomLeaf.spec, CheapautomLeaf.callRun, callArgs, List.cons_append, List.nil_append,
    List.append_nil, List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ,
    List.getElem?_cons_zero]
  rw [hins, show intOfZ (Lib.Integers.Int.signed (ir 0)) = ((0 : Nat) : Int) from
    signed_ir (show (0 : Nat) < 2147483648 by decide), signed_ir hl, signed_ir hn]
  have hdom := dom_ofArray ptn level n hsm hlast hn hl
  have hres := result_hex ptn level n hs hlast
  -- the decoded inputs agree with the array below `n`, which is all the model reads
  obtain ⟨P, hP, hPn, hPl, hPd, hPp⟩ : ∃ P, CheapautomLeaf.decode (level : Int) ((0 : Nat) : Int) (n : Int)
      (callIns n ptn) = some P ∧ P.n = n ∧ P.level = level ∧ P.digraph = 0 ∧
      ∀ i < P.n, P.ptn i = (ofArray ptn level n).ptn i := by
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨_, by simp only [callIns, ↓reduceIte, CheapautomLeaf.decode]; rw [if_pos (by decide)],
        rfl, rfl, rfl, fun i hi => absurd hi (by simp)⟩
    · refine ⟨_, by simp only [callIns, if_neg hn0, CheapautomLeaf.decode]; rw [if_pos (by omega)],
        by simp, rfl, rfl, fun i hi => ?_⟩
      simp only [Int.toNat_natCast] at hi
      have := hsm i hi
      show intAt _ i = ((ptn[i]! : Nat) : Int)
      rw [intAt_ints hi (by rw [toInt_ir ⟨by omega, by omega⟩]; constructor <;> omega),
        toInt_ir ⟨by omega, by omega⟩]
  have hD := dom_congr (Q := ofArray ptn level n) hPn hPl hPd hPp
  have hR := result_congr (Q := ofArray ptn level n) hPn hPl hPd hPp
  simp only [CheapautomLeaf.onBytes, hP, CheapautomLeaf.run, if_pos (hD.2 hdom), Option.map_some, hR, hres]

theorem disjoint_call {n level : Nat} {bp : block} {pofs : ptrofs} :
    Hybrid.Footprint.Disjoint (Hybrid.Footprint.fieldLocs (callArgs bp pofs level n)
      CheapautomLeaf.spec.fields ++ callLocs n bp pofs) := by
  simp only [Hybrid.Footprint.Disjoint, CheapautomLeaf.spec, Hybrid.Footprint.fieldLocs, callLocs,
    List.nil_append]
  split <;> simp

/-- The certificate of a call of `cheapautom` from the search: the footprint call returns
HexGraphIso's `cheapautom` from the entry memory, and leaves its contents. -/
theorem cert_call {m : mem} {n level : Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat}
    {sg : Senv.t}
    (hp : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n) (hs : ptn.size = n)
    (hsm : ∀ x < n, ptn[x]! < 2147483648) (hlast : ptn[n - 1]! ≤ level)
    (hn : n < 1073741824) (hl : level < 2147483648) :
    CheapautomLeaf.Cert sg (callArgs bp pofs level n) m
      (.Vint (ir (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1 else 0))) m := by
  obtain ⟨ins, hread, hins⟩ := readAll_call (bp := bp) (pofs := pofs) hp
  refine Hybrid.Footprint.sem_of_agrees (S := CheapautomLeaf.spec) (ptrs := [])
    (fun a ha => by simp only [callArgs, List.mem_cons, List.not_mem_nil, or_false] at ha
                    rcases ha with rfl | rfl | rfl | rfl <;> trivial)
    rfl (locate_call (by omega) hl) disjoint_call hread
    (run_call (by omega) hl hsm hs hlast hins) ?len ?wr (Hybrid.Footprint.Agrees.refl _ _) ?cont
  case len => by_cases h : n = 0 <;> simp [callIns, callLocs, h]
  case wr =>
    intro p hp hwr
    by_cases h : n = 0
    · simp [callIns, callLocs, h] at hp
    · simp only [callIns, callLocs, h, ↓reduceIte, List.map, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; simp at hwr
  case cont =>
    intro p hp hwr
    by_cases h : n = 0
    · simp [callIns, callLocs, h] at hp
    · simp only [callIns, callLocs, h, ↓reduceIte, List.map, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; simp at hwr

variable {ge : CompCert4Lean.Cfrontend.Clight.genv}

/-- **The record obligation** of `Cheapautom.cheapautom_satisfies` for a recorded
`cheapautom` with certificate `CheapautomLeaf.Cert`: its specification's pre and post (here
unfolded: `Cheapautom.cheapautomSpec`'s `pre` is `hpre`, its `post` is `hpost`) give the
certificate. -/
theorem record (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level n : Nat)
    {args : List val} {m : mem} {t : trace} {v : val} {m' : mem}
    (hpre : args = [.Vptr bp pofs, .Vint (ir level), .Vint (ir 0), .Vint (ir n)] ∧
      ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n ∧
      ptn.size = n ∧ (∀ x < n, ptn[x]! < 2147483648) ∧ ptn[n - 1]! ≤ level ∧
      n < 1073741824 ∧ level < 2147483648)
    (hpost : t = E0 ∧ m' = m ∧
      v = .Vint (ir (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1 else 0))) :
    t = E0 ∧ CheapautomLeaf.Cert (Genv.to_senv ge.genv_genv) args m v m' := by
  obtain ⟨rfl, harr, hsz, hsm, hlast, hn, hlev⟩ := hpre
  obtain ⟨rfl, rfl, rfl⟩ := hpost
  exact ⟨rfl, cert_call harr hsz hsm hlast hn hlev⟩

end NautyVerified.Proofs.CheapautomLeaf
