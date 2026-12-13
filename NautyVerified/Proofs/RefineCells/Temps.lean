import NautyVerified.Proofs.RefineCells.Mem
import NautyVerified.Proofs.RefineCells.Count
import NautyVerified.Proofs.RefineCells.Pop

/-!
# `refine_cells`'s temporaries and invariants

`Fix C le`: the temporaries the prologue sets and the body never changes (the
struct pointer, the nine array pointers, the `int` fields and `posp`). `StT le s`: `hint`,
`maxpos` and `longcode` hold the model's. `Frame xs le le'`: `le'` is `le` except
at `xs`. `Inv P s`: the model facts the C comparisons and indexing need, kept by
every cell.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.RefineCells (Par St)

/-- The temporaries fixed by the prologue. -/
structure Fix (C : Ctx) (le : temp_env) : Prop where
  a : PTree.get dense.id.«a» le = some (.Vptr C.bs Ptrofs.zero)
  g : PTree.get dense.id.«g» le = some (.Vptr C.bg C.og)
  lab : PTree.get dense.id.«lab» le = some (.Vptr C.blab C.olab)
  ptn : PTree.get dense.id.«ptn» le = some (.Vptr C.bptn C.optn)
  nc : PTree.get dense.id.«numcells» le = some (.Vptr C.bnc C.onc)
  count : PTree.get dense.id.«count» le = some (.Vptr C.bcnt C.ocnt)
  act : PTree.get dense.id.«active» le = some (.Vptr C.bact C.oact)
  ws : PTree.get dense.id.«workset__1» le = some (.Vptr C.bws C.ows)
  bucket : PTree.get dense.id.«bucket__1» le = some (.Vptr C.bbk C.obk)
  wp : PTree.get dense.id.«workperm__1» le = some (.Vptr C.bwp C.owp)
  level : PTree.get dense.id.«level» le = some (.Vint (ir C.P.level))
  m : PTree.get dense.id.«m» le = some (.Vint (ir C.P.m))
  n : PTree.get dense.id.«n» le = some (.Vint (ir C.P.n))
  wlo : PTree.get dense.id.«wlo» le = some (.Vint (ir C.P.wlo))
  wn : PTree.get dense.id.«wn» le = some (.Vint (ir C.P.wn))
  posp : PTree.get dense.id.«posp» le = some (.Vptr C.bbk C.opp)

/-- The temporaries `Fix` reads. -/
abbrev fixIds : List ident :=
  [dense.id.«a», dense.id.«g», dense.id.«lab», dense.id.«ptn», dense.id.«numcells»,
   dense.id.«count», dense.id.«active», dense.id.«workset__1», dense.id.«bucket__1»,
   dense.id.«workperm__1», dense.id.«level», dense.id.«m», dense.id.«n», dense.id.«wlo»,
   dense.id.«wn», dense.id.«posp»]

/-- `le'` is `le` except at `xs`. -/
def Frame (xs : List ident) (le le' : temp_env) : Prop :=
  ∀ z, z ∉ xs → PTree.get z le' = PTree.get z le

theorem Frame.refl (xs : List ident) (le : temp_env) : Frame xs le le := fun _ _ => rfl

theorem Frame.trans {xs : List ident} {le₁ le₂ le₃ : temp_env} (h₁ : Frame xs le₁ le₂)
    (h₂ : Frame xs le₂ le₃) : Frame xs le₁ le₃ := fun z hz => (h₂ z hz).trans (h₁ z hz)

theorem Frame.mono {xs ys : List ident} {le le' : temp_env} (h : Frame xs le le')
    (hxy : ∀ z ∈ xs, z ∈ ys) : Frame ys le le' := fun z hz => h z fun hx => hz (hxy z hx)

theorem Frame.set' {xs : List ident} {le le' : temp_env} (h : Frame xs le le') {x : ident}
    (hx : x ∈ xs) (v : val) : Frame xs le (PTree.set x v le') := fun z hz => by
  rw [PTree.gso v le' (fun e => hz (by subst e; exact hx))]
  exact h z hz

theorem Frame.get {xs : List ident} {le le' : temp_env} (h : Frame xs le le') {z : ident}
    (hz : z ∉ xs) : PTree.get z le' = PTree.get z le := h z hz

/-- A frame that misses the fixed temporaries keeps `Fix`. -/
theorem Fix.frame {C : Ctx} {le le' : temp_env} (h : Fix C le) {xs : List ident}
    (hf : Frame xs le le') (hxs : ∀ z ∈ fixIds, z ∉ xs := by decide) : Fix C le' := by
  have g := fun z (hz : z ∈ fixIds) => hf z (hxs z hz)
  exact ⟨(g _ (by simp)).trans h.a, (g _ (by simp)).trans h.g, (g _ (by simp)).trans h.lab,
    (g _ (by simp)).trans h.ptn, (g _ (by simp)).trans h.nc, (g _ (by simp)).trans h.count,
    (g _ (by simp)).trans h.act, (g _ (by simp)).trans h.ws, (g _ (by simp)).trans h.bucket,
    (g _ (by simp)).trans h.wp, (g _ (by simp)).trans h.level, (g _ (by simp)).trans h.m,
    (g _ (by simp)).trans h.n, (g _ (by simp)).trans h.wlo, (g _ (by simp)).trans h.wn,
    (g _ (by simp)).trans h.posp⟩

/-- `hint`, `maxpos` and `longcode` hold the model's. -/
structure StT (le : temp_env) (s : St) : Prop where
  hint : PTree.get dense.id.«hint» le = some (.Vint (ir s.hint))
  maxpos : PTree.get dense.id.«maxpos» le = some (.Vint (ir s.maxpos))
  longcode : PTree.get dense.id.«longcode» le = some (.Vlong (lr s.longcode))

/-- The sizes `Dom` fixes. -/
structure Dims (P : Par) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  wn_pos : 0 < P.wn
  window : P.wlo + P.wn ≤ P.m

/-- What every cell keeps: `ptn` holds `int`s and ends at most `level`, `lab` holds
vertices, `longcode` is a `MASH` value, and `count` holds `int`s (it carries the cell list's
links, which the walk follows). -/
structure Inv (P : Par) (s : St) : Prop where
  ptn : ∀ j, InInt (s.ptn j)
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  code : s.longcode < 32768
  count : ∀ j, InInt (s.count j)

end NautyVerified.Proofs.RefineCells
