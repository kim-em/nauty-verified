import NautyVerified.Proofs.Sparse.RefineSg.C.Mem
import NautyVerified.Proofs.RefineCells.Temps

/-!
# `refine_sg_pure`'s temporaries and invariants

`Fix C le`: the temporaries the prologue sets and the body never changes (the struct
pointer, the twelve array pointers, `stk`, `vm1sz`, `vm2sz`, `level`, `n`). `StT le s`:
`nactive`, `numcells`, `mv1`, `mv2` and `longcode` hold the model's. `Dims P`: the sizes
and the graph's shape, from `Dom`. `Inv P s`: the model facts the C comparisons, the
indexing and the stores need, kept by every splitter (`inv_step`, in `C/Step.lean`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (Frame fofs)

/-- The temporaries fixed by the prologue. -/
structure Fix (C : Ctx) (le : temp_env) : Prop where
  a : PTree.get sparse.id.«a» le = some (.Vptr C.bs Ptrofs.zero)
  lab : PTree.get sparse.id.«lab» le = some (.Vptr C.blab C.olab)
  ptn : PTree.get sparse.id.«ptn» le = some (.Vptr C.bptn C.optn)
  as : PTree.get sparse.id.«active» le = some (.Vptr C.bas C.oas)
  v : PTree.get sparse.id.«v» le = some (.Vptr C.bv C.ov)
  d : PTree.get sparse.id.«d» le = some (.Vptr C.bd C.od)
  e : PTree.get sparse.id.«e» le = some (.Vptr C.be C.oe)
  cst : PTree.get sparse.id.«cst» le = some (.Vptr C.bcst C.ocst)
  aq : PTree.get sparse.id.«act» le = some (.Vptr C.bact C.oact)
  hits : PTree.get sparse.id.«hits» le = some (.Vptr C.bhits C.ohits)
  hcl : PTree.get sparse.id.«hcl» le = some (.Vptr C.bhcl C.ohcl)
  stk : PTree.get sparse.id.«stk» le = some (.Vptr C.bs (fofs 160))
  vm1 : PTree.get sparse.id.«vm1» le = some (.Vptr C.bvm1 C.ovm1)
  vm2 : PTree.get sparse.id.«vm2» le = some (.Vptr C.bvm2 C.ovm2)
  vm1sz : PTree.get sparse.id.«vm1sz» le = some (.Vlong (lr C.P.vm1sz))
  vm2sz : PTree.get sparse.id.«vm2sz» le = some (.Vlong (lr C.P.vm2sz))
  level : PTree.get sparse.id.«level» le = some (.Vint (ir C.P.level))
  n : PTree.get sparse.id.«n» le = some (.Vint (ir C.P.n))

/-- The temporaries `Fix` reads. -/
abbrev fixIds : List ident :=
  [sparse.id.«a», sparse.id.«lab», sparse.id.«ptn», sparse.id.«active», sparse.id.«v»,
   sparse.id.«d», sparse.id.«e», sparse.id.«cst», sparse.id.«act», sparse.id.«hits»,
   sparse.id.«hcl», sparse.id.«stk», sparse.id.«vm1», sparse.id.«vm2», sparse.id.«vm1sz»,
   sparse.id.«vm2sz», sparse.id.«level», sparse.id.«n»]

/-- A frame that misses the fixed temporaries keeps `Fix`. -/
theorem Fix.frame {C : Ctx} {le le' : temp_env} (h : Fix C le) {xs : List ident}
    (hf : Frame xs le le') (hxs : ∀ z ∈ fixIds, z ∉ xs := by decide) : Fix C le' := by
  have g := fun z (hz : z ∈ fixIds) => hf z (hxs z hz)
  exact ⟨(g _ (by simp)).trans h.a, (g _ (by simp)).trans h.lab, (g _ (by simp)).trans h.ptn,
    (g _ (by simp)).trans h.as, (g _ (by simp)).trans h.v, (g _ (by simp)).trans h.d,
    (g _ (by simp)).trans h.e, (g _ (by simp)).trans h.cst, (g _ (by simp)).trans h.aq,
    (g _ (by simp)).trans h.hits, (g _ (by simp)).trans h.hcl, (g _ (by simp)).trans h.stk,
    (g _ (by simp)).trans h.vm1, (g _ (by simp)).trans h.vm2, (g _ (by simp)).trans h.vm1sz,
    (g _ (by simp)).trans h.vm2sz, (g _ (by simp)).trans h.level, (g _ (by simp)).trans h.n⟩

/-- The model's scalars the C carries in temporaries. -/
structure StT (le : temp_env) (s : St) : Prop where
  nactive : PTree.get sparse.id.«nactive» le = some (.Vint (ir s.nactive))
  numcells : PTree.get sparse.id.«numcells» le = some (.Vint (ir s.numcells))
  mv1 : PTree.get sparse.id.«mv1» le = some (.Vint (ir s.mv1))
  mv2 : PTree.get sparse.id.«mv2» le = some (.Vint (ir s.mv2))
  longcode : PTree.get sparse.id.«longcode» le = some (.Vlong (lr s.longcode))

/-- The temporaries `StT` reads. -/
abbrev stIds : List ident :=
  [sparse.id.«nactive», sparse.id.«numcells», sparse.id.«mv1», sparse.id.«mv2», sparse.id.«longcode»]

theorem StT.frame {le le' : temp_env} {s : St} (h : StT le s) {xs : List ident}
    (hf : Frame xs le le') (hxs : ∀ z ∈ stIds, z ∉ xs := by decide) : StT le' s := by
  have g := fun z (hz : z ∈ stIds) => hf z (hxs z hz)
  exact ⟨(g _ (by simp)).trans h.nactive, (g _ (by simp)).trans h.numcells, (g _ (by simp)).trans h.mv1,
    (g _ (by simp)).trans h.mv2, (g _ (by simp)).trans h.longcode⟩

/-- The sizes and the graph's shape (`Dom`'s, with the regions' fits). -/
structure Dims (P : Par) : Prop where
  n_pos : 0 < P.n
  n_le : P.n ≤ 64 * P.m
  m_lt : 64 * P.m < 2 ^ 31
  vm1 : P.n ≤ P.vm1sz
  vm2 : P.n ≤ P.vm2sz
  vm1_lt : P.vm1sz < 2 ^ 62
  vm2_lt : P.vm2sz < 2 ^ 62
  elen_lt : P.elen < 2 ^ 62
  lev : InInt P.level
  rows : ∀ x < P.n, 0 ≤ P.d x ∧ P.v x + (P.d x).toNat ≤ P.elen ∧
    ∀ p < (P.d x).toNat, 0 ≤ P.e (P.v x + p) ∧ P.e (P.v x + p) < P.n
  d : ∀ x, InInt (P.d x)
  e : ∀ p, InInt (P.e p)
  v : ∀ x, P.v x < 2 ^ 64

/-- What every splitter keeps (draft: the fields the C proof needs; `inv_step` is its
preservation, which needs `Dom` strengthened, see the report in `C/Step.lean`). -/
structure Inv (P : Par) (s : St) : Prop where
  ptn : ∀ j, InInt (s.ptn j)
  last : s.ptn (P.n - 1) ≤ P.level
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  labI : ∀ i, InInt (s.lab i)
  cst : ∀ i < P.n, 0 ≤ s.cst i ∧ s.cst i ≤ P.n
  cstI : ∀ i, InInt (s.cst i)
  hits : ∀ i, InInt (s.hits i)
  hcl : ∀ i, InInt (s.hcl i)
  act : ∀ i < s.nactive, 0 ≤ s.act i ∧ s.act i < P.n
  actI : ∀ i, InInt (s.act i)
  nact : s.nactive ≤ P.n
  nc : 0 ≤ s.numcells ∧ s.numcells ≤ P.n
  mv1 : 1 ≤ s.mv1 ∧ s.mv1 ≤ 32000
  mv2 : 1 ≤ s.mv2 ∧ s.mv2 ≤ 32000
  vm1 : ∀ i, -32768 ≤ s.vm1 i ∧ s.vm1 i ≤ 32767
  vm2 : ∀ i, -32768 ≤ s.vm2 i ∧ s.vm2 i ≤ 32767
  stk : ∀ i, InInt (s.stk i)
  code : s.longcode < 2 ^ 63

end NautyVerified.Proofs.RefineSg
