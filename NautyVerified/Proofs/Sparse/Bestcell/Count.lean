import NautyVerified.Proofs.Sparse.Bestcell.Joins
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `bestcell_sg_count`, the outlined hit count

`bestcell_sg` calls the static `bestcell_sg_count(e, vi, di, n, NNTCELL, HITS,
stack, SIZE)` for the nontrivial cells that could beat the best so far
(`c_source.sparse_bc_out_source`, `c_source.sparse_bestcell_prune_source`). The
callee reads the arrays through its parameters (`CF`), walks the row with `ep`
(`epOf eo i` is the address of `e[i]`) and counts `di` down.

`wp_hits`: the first pass over the row, as `hitL` folds over it (the hits, and
the cells hit listed in `stack`); `HITS` gets a run of hits on one cell at once,
when the run ends, so it lags by the last run (`RunAt`), which `wp_flush` adds. `wp_list`: the second pass over the listed
cells, as `listStep` folds over them, counting in `cnt`. `count_satisfies`: the
callee meets `countSpec`. `wp_countCall`: the call, its result in `k`.
`wp_prune`: the loop over the cells ends with `j` the first cell of greatest
`countAt` (`bestAt`; `list_joins`: the two passes end where `joins` does, and
the hits are all zero between cells, `joins_zero`, so a skipped call changes
nothing the next one reads). A cell is skipped when its first vertex's degree
is at most `maxcnt`, and the loop stops once `maxcnt >= nnt`: a count is at
most both (`countAt_le`).
-/

namespace NautyVerified.Proofs.Sparse.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse NautyVerified.Program
open NautyVerified.Proofs.Sparse.Isautom (sk tv tl iat lat cast_l_i)
open NautyVerified.Proofs.Alloc (DynAt Keep)
open Hex.GraphIso.Nauty.Sparse (Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls}

abbrev FC := sparse.fn.«nausparse:bestcell_sg_count»

namespace Block
def count : Common.Values.block := PArith.BinPos.Pos.of_nat 57
end Block

kernel_rfl find_count :
  Genv.find_symbol sge.genv_genv sparse.id.«nausparse:bestcell_sg_count» = some Block.count
kernel_rfl funct_count : Genv.find_funct_ptr sge.genv_genv Block.count = some (.Internal FC)

/-! ## The row pointer -/

/-- The address of `e[i]`. -/
def epOf (eo : ptrofs) (i : Nat) : ptrofs := Ptrofs.add eo (Ptrofs.repr (zOfInt (4 * i)))

theorem ep_unsigned (eo : ptrofs) {i : Nat} (h : intOfZ (Ptrofs.unsigned eo) + 4 * i < 2 ^ 64) :
    Ptrofs.unsigned (epOf eo i) = elemOfs .Mint32 (intOfZ (Ptrofs.unsigned eo)) i := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, elemOfs, intOfZ_zOfInt]
  simp only [epOf, bvp_add, bvp_repr, intOfZ_zOfInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hb : ((bvp eo).toNat : Int) = intOfZ (Ptrofs.unsigned eo) := by
    rw [intOfZ_Ptrofs_unsigned]
  have h4 : ((4 * (i : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = 4 * i := by omega
  rw [h4]
  have hlt : (bvp eo).toNat + 4 * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  push_cast
  have hc4 : csize .Mint32 = 4 := by decide
  rw [hc4]
  omega

/-- `int *` temporary `p`. -/
theorem eval_ptmp {le : temp_env} {m : mem} {p : ident} {ty : Cfrontend.Ctypes.type} {w : val}
    (h : PTree.get p le = some w) :
    Exec.evalExpr sge empty_env le m (.Etempvar p ty) = some w := h

/-! ## The callee's temporaries -/

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {be : block} {eo : ptrofs}
  {w : Fin 4 → block} {o1b : ptrofs}

/-- What `bestcell_sg_count` reads: its pointer and size parameters, and the row array. -/
structure CF {n : Nat} (m : mem) (le : temp_env) (G : Hex.SparseGraph n) (be : block) (eo : ptrofs)
    (w : Fin 4 → block) (o1b : ptrofs) : Prop where
  he : PTree.get id.e le = some (.Vptr be eo)
  hn : PTree.get id.n le = some (.Vint (ir n))
  hnn : PTree.get id.nn le = some (.Vptr (w 1) Ptrofs.zero)
  hhts : PTree.get id.hts le = some (.Vptr (w 2) Ptrofs.zero)
  hst : PTree.get id.stack le = some (.Vptr (w 2) o1b)
  hsz : PTree.get id.sz le = some (.Vptr (w 0) o1b)
  o1b : intOfZ (Ptrofs.unsigned o1b) = 0 + csize .Mint32 * ((n / 2 : Nat) : Int)
  earr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size
  wdist : ∀ k k', k ≠ k' → w k ≠ w k'
  we : ∀ k, w k ≠ be
  n0 : 0 < n
  nlt : n < 1073741824

/-- The callee's temporaries that its loops only read. -/
def CArgs (x : ident) : Prop :=
  x = id.e ∨ x = id.n ∨ x = id.nn ∨ x = id.hts ∨ x = id.stack ∨ x = id.sz ∨ x = id.vi

instance (x : ident) : Decidable (CArgs x) := by unfold CArgs; infer_instance

/-- The callee's temporaries that its loops set. -/
def CLocal (x : ident) : Prop :=
  x = id.k ∨ x = id.ch ∨ x = id.hitcells ∨ x = id.ep ∨ x = id.di ∨ x = id.h ∨ x = id.cnt ∨
    x = id.td ∨ x = id.th

instance (x : ident) : Decidable (CLocal x) := by unfold CLocal; infer_instance

theorem cargs_not_local : ∀ x, CArgs x → ¬ CLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

theorem CF.temps (h : CF m le G be eo w o1b) {le' : temp_env}
    (hle : ∀ x, CArgs x → PTree.get x le' = PTree.get x le) : CF m le' G be eo w o1b :=
  { h with
    he := by rw [hle _ (by decide)]; exact h.he
    hn := by rw [hle _ (by decide)]; exact h.hn
    hnn := by rw [hle _ (by decide)]; exact h.hnn
    hhts := by rw [hle _ (by decide)]; exact h.hhts
    hst := by rw [hle _ (by decide)]; exact h.hst
    hsz := by rw [hle _ (by decide)]; exact h.hsz }

theorem CF.unch (h : CF m le G be eo w o1b) {m' : mem} (hu : Unch m m' (· = w 2)) :
    CF m' le G be eo w o1b :=
  { h with earr := h.earr.unch hu (fun e => h.we 2 e.symm) }

/-- `*ep` at the address of `e[i]`. -/
theorem eval_ep (h : CF m le G be eo w o1b) {i : Nat}
    (hp : PTree.get id.ep le = some (.Vptr be (epOf eo i))) (hi : i < G.neighbors.size) :
    Exec.evalExpr sge empty_env le m (.Ederef (pi id.ep) tint) =
      some (.Vint (ir ((Graph.ofGraph G).neighbor i))) := by
  have harr := h.earr
  simp only [Exec.evalExpr, hp, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  rw [load_array harr hi (ep_unsigned eo (by
    have hf := harr.fits
    have : (4 : Int) * i ≤ 4 * G.neighbors.size := by omega
    have hc4 : csize .Mint32 = 4 := by decide
    rw [hc4] at hf
    omega))]
  rfl

/-- `ep = e + vi`. -/
theorem eval_setEp (he : PTree.get id.e le = some (.Vptr be eo)) {VI : Nat}
    (hv : PTree.get id.vi le = some (.Vlong (lr VI))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (pi id.e) (tl id.vi) (tptr tint)) =
      some (.Vptr be (epOf eo VI)) := by
  rw [Exec.evalExpr, eval_ptmp he, eval_ptmp hv]
  simp only [typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, hs]
  rw [BitVec.ofInt_mul]

/-- `ep + 1`. -/
theorem eval_epInc {i : Nat} (hp : PTree.get id.ep le = some (.Vptr be (epOf eo i))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (pi id.ep) (ci 1 tint) (tptr tint)) =
      some (.Vptr be (epOf eo (i + 1))) := by
  rw [Exec.evalExpr, eval_ptmp hp]
  simp only [Exec.evalExpr, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_ints, intOfZ_zOfInt, hs,
    toInt_ir (a := 1) ⟨by decide, by decide⟩]
  rw [show (4 * ((i + 1 : Nat) : Int)) = 4 * (i : Int) + 4 * 1 by push_cast; omega,
    BitVec.ofInt_add, BitVec.ofInt_mul 4 1, BitVec.add_assoc]

/-! ## The first pass -/

/-- The first pass's state in `HITS`: `cnt` is `n` and `h = 0` (no run yet), or `cnt` is the
cell of the current run and `h > 0` its length, hits that `HITS[cnt]` does not count yet; `H`
is the hit counts so far. -/
def RunAt (H : Array Nat) (cv hv K n : Nat) (W : Nat → val) : Prop :=
  ((cv = n ∧ hv = 0) ∨ (cv < K ∧ 1 ≤ hv ∧ hv ≤ H[cv]!)) ∧
  ∀ k < K, W k = .Vint (ir ((H[k]! - (if k = cv then hv else 0) : Nat) : Int))

/-- `if (cnt != n) hts[cnt] += h;`: afterwards `HITS` holds the counts `H`, and is unchanged
from entry `K` on. -/
theorem wp_flush {Q : Logic.Post} {W3 : Nat → val} {H : Array Nat} {cv hv K : Nat}
    (h : CF m le G be eo w o1b) (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hKn : 2 * K ≤ n)
    (hcnt : PTree.get id.cnt le = some (.Vint (ir (cv : Int))))
    (hh : PTree.get id.h le = some (.Vint (ir (hv : Int))))
    (hr : RunAt H cv hv K n W3) (hb : ∀ k < K, H[k]! < 2147483648)
    (hQ : ∀ m' W3', ArrayAt m' .Mint32 (w 2) 0 W3' n →
      (∀ k < K, W3' k = .Vint (ir (H[k]! : Int))) → (∀ t, K ≤ t → W3' t = W3 t) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) → Q.normal E0 empty_env le m') :
    Wp xi sge FC flush Q empty_env le m := by
  have hnlt := h.nlt
  have hn0 := h.n0
  obtain ⟨hc, hW⟩ := hr
  have hcn : cv ≤ n := by rcases hc with ⟨rfl, -⟩ | ⟨h1, -⟩ <;> omega
  wp_step; wp_step
  apply wp_if_eval
  simp only [Exec.evalExpr, hcnt, h.hn, typeof, cop]
  rw [ir_eq (a := (cv : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  by_cases hcv : cv = n
  · rw [ite_eq_right (by simp [hcv])]
    apply wp_skip
    refine hQ m W3 hw3 (fun k hk => ?_) (fun _ _ => rfl) (Kept.refl _ _) (Unch.refl _ _)
      (Outside.refl _ _ _ _) (Keep.refl _ _) fun _ h => h
    rw [hW k hk, ite_eq_right (by omega), Nat.sub_zero]
  · rw [ite_eq_left (by simp; omega)]
    obtain ⟨hcK, h1, h2⟩ := hc.resolve_left (fun e => hcv e.1)
    have hbc := hb cv hcK
    have hev := eval_idx (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
      (le := le) hw3 (by omega) (eval_ptmp h.hhts) rfl rfl rfl (tv id.cnt) cv (by omega) hcnt rfl
    rw [hW cv hcK, ite_eq_left rfl] at hev
    wp_step; wp_step
    refine wp_idx_store_at (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) hw3 (by omega)
      (eval_ptmp h.hhts) rfl rfl rfl (tv id.cnt) cv (by omega)
      (zero_lo cv) (zero_hi (show cv < n by omega)) hcnt rfl _ tint rfl
      (.Vint (ir (H[cv]! : Int))) (.Vint (ir (H[cv]! : Int)))
      (by
        rw [Exec.evalExpr, hev]
        simp only [Exec.evalExpr, hh, typeof, cop, ir_add]
        rw [show ((H[cv]! - hv : Nat) : Int) + (hv : Int) = (H[cv]! : Int) by omega])
      rfl rfl ?_
    intro m' hw3' hout hu hk hg
    refine hQ m' _ hw3' (fun k hk' => ?_) (fun t ht => upd_ne _ _ (by omega))
      ((Kept.refl _ _).upd cv _ hbc) hu hout hk hg
    by_cases hkc : k = cv
    · subst hkc; exact upd_same _ _ _
    · rw [upd_ne _ _ hkc, hW k hk', ite_eq_right hkc, Nat.sub_zero]

/-- The first pass over a row from all-zero hits, `cnt = n` and `h = 0`:
`if (di > 0) do { k = nn[*ep]; ++ep; if (k != n) { if (k == cnt) ++h; else { flush;
if (hts[k] == 0) stack[hitcells++] = k; cnt = k; h = 1; } } } while (--di > 0);`, as `hitL`
folds over it, but for the last run (`RunAt`, which `wp_flush` adds). -/
theorem wp_hits {Q : Logic.Post} {c : Cells} {lab : Array Nat} {W2 W3 : Nat → val} {H : Array Nat}
    {VI D : Nat}
    (h : CF m le G be eo w o1b) (hgood : Good n lab c)
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hep : PTree.get id.ep le = some (.Vptr be (epOf eo VI)))
    (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hVD : VI + D ≤ G.neighbors.size) (hDn : D ≤ n)
    (hH : H.size = c.starts.size) (hHz : ∀ k : Nat, H[k]! = 0)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir 0)))
    (hcnt : PTree.get id.cnt le = some (.Vint (ir n)))
    (hh : PTree.get id.h le = some (.Vint (ir 0)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
    (hQ : ∀ le' m' W3' cv hv, ArrayAt m' .Mint32 (w 2) 0 W3' n →
      RunAt ((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).1 cv hv
        c.starts.size n W3' →
      (∀ t < ((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length,
        W3' (n / 2 + t) = .Vint (ir
          (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2[t]! : Int))) →
      PTree.get id.hitcells le' = some (.Vint (ir
        (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length : Int))) →
      PTree.get id.cnt le' = some (.Vint (ir (cv : Int))) →
      PTree.get id.h le' = some (.Vint (ir (hv : Int))) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ CLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge FC (downLoop hitBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hn0 := h.n0
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let S := fun p => (List.range' VI p).foldl (hitL g c.nntcell) (H, [])
  have hSs : ∀ p, S (p + 1) = hitL g c.nntcell (S p) (VI + p) := fun p => by
    simp only [S, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hS1 : ∀ p, (S p).1 = (List.range' VI p).foldl (hitStep g c.nntcell) H := fun p =>
    hitL_fst g c.nntcell _ (H, [])
  have hSb : ∀ p, ∀ k : Nat, (S p).1[k]! ≤ p := fun p k => by
    have h1 := (hit_fold g c.nntcell (List.range' VI p) H).2.1 k
    have h2 := hHz k
    rw [List.length_range'] at h1
    rw [hS1]; omega
  have hSz : ∀ p, (S p).1.size = K := fun p => by
    show _ = c.starts.size
    rw [hS1, ← hH]; exact (hit_fold g c.nntcell (List.range' VI p) H).1
  have hSL : ∀ p, VI + p ≤ G.neighbors.size → (∀ x ∈ (S p).2, x < K) ∧ (S p).2.length ≤ K :=
    fun p hp => by
      obtain ⟨a, -, b⟩ := list_bound g c.nntcell hHz (List.range' VI p)
        (fun k hk => by rw [hH]; exact rowCells_lt hgood hp k hk)
      rw [hH] at a b
      exact ⟨a, b⟩
  let A := fun (p : Nat) (le' : temp_env) (m' : mem) => ∃ W3' cv hv,
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ RunAt (S p).1 cv hv K n W3' ∧
    (∀ t < (S p).2.length, W3' (n / 2 + t) = .Vint (ir ((S p).2[t]! : Int))) ∧
    PTree.get id.hitcells le' = some (.Vint (ir ((S p).2.length : Int))) ∧
    PTree.get id.cnt le' = some (.Vint (ir (cv : Int))) ∧
    PTree.get id.h le' = some (.Vint (ir (hv : Int))) ∧
    Kept W3 W3' n ∧ Unch m m' (· = w 2) ∧ HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ CLocal x → PTree.get x le' = PTree.get x le
  -- one step of the row, from `ep` at `VI + p`
  have hstep : ∀ p le' m' (Q' : Logic.Post), p < D → A p le' m' →
      PTree.get id.ep le' = some (.Vptr be (epOf eo (VI + p))) →
      PTree.get id.di le' = some (.Vint (ir ((D - p : Nat) : Int))) →
      (∀ le'' m'', A (p + 1) le'' m'' →
        PTree.get id.ep le'' = some (.Vptr be (epOf eo (VI + p + 1))) →
        PTree.get id.di le'' = some (.Vint (ir ((D - p : Nat) : Int))) → Q'.normal E0 empty_env le'' m'') →
      Wp xi sge FC hitBody Q' empty_env le' m' := by
    rintro p le' m' Q' hp ⟨W3', cv, hv, hw3', ⟨hc, hW⟩, hSt', hhc', hcnt', hh', hkp, hu, hout, hk, hg, ho⟩
      hep' hdi' hQ'
    have hf := (h.unch hu).temps (le' := le') fun x hx => ho x (cargs_not_local x hx)
    have hw2' := hw2.unch hu (hf.wdist 1 2 (by decide))
    have hpn : VI + p < G.neighbors.size := by omega
    have hnb := neighbor_lt G hpn
    have hcn : cv ≤ n := by rcases hc with ⟨rfl, -⟩ | ⟨h1, -⟩ <;> omega
    obtain ⟨x, hx⟩ : ∃ x, x = c.nntcell[g.neighbor (VI + p)]! := ⟨_, rfl⟩
    have hxi := hgood.idx _ hnb
    rw [← hx] at hxi
    obtain ⟨-, hL2⟩ := hSL (p + 1) (by omega)
    -- `k = nn[*ep];`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_idx (pe := .Etempvar id.nn (tptr tint)) (ofs := Ptrofs.zero) hw2' (by omega)
      (eval_ptmp hf.hnn) rfl rfl rfl _ _ hnb (eval_ep hf hep' hpn) rfl, hW2 _ hnb, ← hx]
    -- `++ep;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_epInc (by rw [temps_gso _ _ (by decide)]; exact hep')]
    let le1 := PTree.set id.ep (.Vptr be (epOf eo (VI + p + 1))) (PTree.set id.k (.Vint (ir (x : Int))) le')
    have hk1 : PTree.get id.k le1 = some (.Vint (ir (x : Int))) := by
      simp only [le1]; rw [temps_gso _ _ (by decide), temps_gss]
    have hf1 := hf.temps (le' := le1) fun z hz => by
      simp only [le1]
      rw [temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hhc1 : PTree.get id.hitcells le1 = some (.Vint (ir ((S p).2.length : Int))) := by
      simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hhc'
    have hcnt1 : PTree.get id.cnt le1 = some (.Vint (ir (cv : Int))) := by
      simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hcnt'
    have hh1 : PTree.get id.h le1 = some (.Vint (ir (hv : Int))) := by
      simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hh'
    have hep1 : PTree.get id.ep le1 = some (.Vptr be (epOf eo (VI + p + 1))) := temps_gss _ _ _
    have hdi1 : PTree.get id.di le1 = some (.Vint (ir ((D - p : Nat) : Int))) := by
      simp only [le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi'
    have ho1 : ∀ z, ¬ CLocal z → PTree.get z le1 = PTree.get z le := fun z hz => by
      simp only [le1]
      rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
        ho z hz]
    show Wp xi sge FC _ _ empty_env le1 m'
    wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hk1, hf1.hn, typeof, cop]
    rw [ir_eq (a := (x : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    have hS1' := hSs p
    by_cases hxn : x = n
    · rw [ite_eq_right (by simp [hxn])]
      apply wp_skip
      have : S (p + 1) = S p := by
        rw [hS1']; unfold hitL; rw [← hx, ite_eq_right (by simp [hxn])]
      exact hQ' le1 m' ⟨W3', cv, hv, hw3', by rw [this]; exact ⟨hc, hW⟩, by rw [this]; exact hSt',
        by rw [this]; exact hhc1, hcnt1, hh1, hkp, hu, hout, hk, hg, ho1⟩ hep1 hdi1
    · rw [ite_eq_left (by simp; omega)]
      have hxK : x < K := by omega
      have hb := hSb p x
      have hS' : S (p + 1) = ((S p).1.set! x ((S p).1[x]! + 1),
          if (S p).1[x]! = 0 then (S p).2 ++ [x] else (S p).2) := by
        rw [hS1']; unfold hitL; rw [← hx, ite_eq_left (by simp [hxn])]
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hk1, hcnt1, typeof, cop]
      rw [ir_eq (a := (x : Int)) (b := (cv : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hxc : x = cv
      · -- `++h;`: the run goes on
        subst hxc
        rw [ite_eq_left (by simp)]
        obtain ⟨-, h1, h2⟩ := hc.resolve_left (fun e => hxn e.1)
        have hS2 : S (p + 1) = ((S p).1.set! x ((S p).1[x]! + 1), (S p).2) := by
          rw [hS', ite_eq_right (by omega)]
        wp_step; wp_step
        apply wp_set_eval
        simp only [Exec.evalExpr, hh1, typeof, cop, ir_add]
        refine hQ' _ m' ⟨W3', x, hv + 1, hw3', ⟨.inr ⟨hxK, by omega, ?_⟩, fun k hk' => ?_⟩,
          by rw [hS2]; exact hSt', by rw [temps_gso _ _ (by decide), hS2]; exact hhc1,
          by rw [temps_gso _ _ (by decide)]; exact hcnt1, by rw [temps_gss]; rfl,
          hkp, hu, hout, hk, hg, fun z hz => by rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)), ho1 z hz]⟩
          (by rw [temps_gso _ _ (by decide)]; exact hep1) (by rw [temps_gso _ _ (by decide)]; exact hdi1)
        · rw [hS2, get_set, ite_eq_left ⟨rfl, by rw [hSz]; exact hxK⟩]; omega
        · rw [hS2, get_set, hW k hk']
          have hxs : x < (S p).1.size := by rw [hSz]; exact hxK
          by_cases hkx : k = x
          · subst hkx
            simp only [true_and, hxs, ↓reduceIte, Nat.add_sub_add_right]
          · have hxk : ¬ x = k := fun e => hkx e.symm
            simp only [hkx, hxk, false_and, ↓reduceIte]
      · -- a new run: `flush; if (hts[k] == 0) stack[hitcells++] = k; cnt = k; h = 1;`
        rw [ite_eq_right (by simp; omega)]
        apply wp_seq
        refine wp_flush hf1 hw3' hKn hcnt1 hh1 ⟨hc, hW⟩ (fun k _ => by have := hSb p k; omega) ?_
        intro m2 W3f hw3f hWf hWt hkpf huf houtf hkf hgf
        show Wp xi sge FC _ _ empty_env le1 m2
        -- `cnt = k; h = 1;`, from any stack
        have tail : ∀ le2 m3 W3'', ArrayAt m3 .Mint32 (w 2) 0 W3'' n →
            (∀ k < K, W3'' k = .Vint (ir ((S p).1[k]! : Int))) →
            (∀ t < (S (p + 1)).2.length, W3'' (n / 2 + t) = .Vint (ir ((S (p + 1)).2[t]! : Int))) →
            PTree.get id.hitcells le2 = some (.Vint (ir ((S (p + 1)).2.length : Int))) →
            Kept W3 W3'' n → Unch m m3 (· = w 2) → HOut m m3 (w 2) n → Keep m m3 (w 2) →
            (∀ z, Mem.valid_block m z → Mem.valid_block m3 z) →
            (∀ z, ¬ CLocal z → PTree.get z le2 = PTree.get z le) →
            PTree.get id.k le2 = some (.Vint (ir (x : Int))) →
            PTree.get id.ep le2 = some (.Vptr be (epOf eo (VI + p + 1))) →
            PTree.get id.di le2 = some (.Vint (ir ((D - p : Nat) : Int))) →
            Wp xi sge FC (.Ssequence (sk (.Sset id.cnt (tv id.k))) (sk (.Sset id.h (ci 1 tint))))
              Q' empty_env le2 m3 := by
          intro le2 m3 W3'' hw3a hW3a hSta hhc2 hkp2 hu2 hout2 hk2 hg2 ho2 hk2' hep2 hdi2
          wp_step; wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hk2']
          wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr]
          refine hQ' _ m3 ⟨W3'', x, 1, hw3a, ⟨.inr ⟨hxK, Nat.le_refl _, ?_⟩, fun k hk' => ?_⟩,
            fun t ht => hSta t ht, by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hhc2,
            by rw [temps_gso _ _ (by decide), temps_gss], by rw [temps_gss]; rfl,
            hkp2, hu2, hout2, hk2, hg2, fun z hz => by
              rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)),
                temps_gso _ _ (fun e => hz (by rw [e]; decide)), ho2 z hz]⟩
            (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hep2)
            (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi2)
          · rw [hS', get_set, ite_eq_left ⟨rfl, by rw [hSz]; exact hxK⟩]; omega
          · rw [hS', get_set, hW3a k hk']
            have hxs : x < (S p).1.size := by rw [hSz]; exact hxK
            by_cases hkx : k = x
            · subst hkx
              simp only [true_and, hxs, ↓reduceIte, Nat.add_sub_cancel]
            · have hxk : ¬ x = k := fun e => hkx e.symm
              simp only [hkx, hxk, false_and, ↓reduceIte, Nat.sub_zero]
        have hev := eval_idx (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
          (le := le1) hw3f (by omega) (eval_ptmp hf1.hhts) rfl rfl rfl (tv id.k) x
          (by omega) hk1 rfl
        rw [hWf x hxK] at hev
        wp_step; wp_step; wp_step
        apply wp_if_eval
        rw [Exec.evalExpr, hev]
        simp only [Exec.evalExpr, typeof, cop]
        rw [ir_eq (a := ((S p).1[x]! : Int)) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
        by_cases h0 : (S p).1[x]! = 0
        · rw [ite_eq_left (by simp [h0])]
          have hS2 : (S (p + 1)).2 = (S p).2 ++ [x] := by rw [hS', ite_eq_left h0]
          have hlen : (S p).2.length < K := by
            have := hL2; rw [hS2, List.length_append] at this; simp at this; omega
          -- `ch = hitcells; hitcells = ch + 1;`
          wp_step; wp_step; wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hhc1]
          apply wp_set_eval
          simp only [Exec.evalExpr, temps_gss, typeof, cop, ir_add]
          let le3 := PTree.set id.hitcells (.Vint (ir (((S p).2.length + 1 : Nat) : Int)))
            (PTree.set id.ch (.Vint (ir ((S p).2.length : Int))) le1)
          show Wp xi sge FC _ _ empty_env le3 m2
          have ho3 : ∀ z, ¬ CLocal z → PTree.get z le3 = PTree.get z le := fun z hz => by
            simp only [le3]
            rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
              ho1 z hz]
          have hf3 := hf.temps (le' := le3) fun z hz => by
            rw [ho3 z (cargs_not_local z hz), ho z (cargs_not_local z hz)]
          -- `stack[ch] = k;`
          refine wp_store_off_at (pe := .Etempvar id.stack (tptr tint)) (off := n / 2) hw3f (by omega)
            (eval_ptmp hf3.hst) rfl hf3.o1b (tv id.ch) (S p).2.length (by omega)
            (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gss]) rfl (tv id.k) tint rfl
            (.Vint (ir (x : Int))) (.Vint (ir (x : Int)))
            (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
            rfl rfl ?_
          intro m3 hw3a hout1 hu1 hk1' hg1
          refine tail le3 m3 _ hw3a (fun k hk' => by rw [upd_ne _ _ (by omega)]; exact hWf k hk')
            (fun t ht => ?_)
            (by rw [hS2, List.length_append]; simp only [le3, List.length_singleton]; rw [temps_gss])
            ((hkp.trans hkpf).upd _ x (by omega)) ((hu.trans huf).trans hu1)
            ((hout.trans houtf).trans hout1) ((hk.trans hkf).trans hk1')
            (fun z hz => hg1 _ (hgf _ (hg _ hz))) ho3
            (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
            (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hep1)
            (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi1)
          rw [hS2, get_concat]
          rw [hS2, List.length_append, List.length_singleton] at ht
          by_cases htl : t < (S p).2.length
          · rw [ite_eq_left htl, upd_ne _ _ (by omega), hWt _ (by omega)]; exact hSt' t htl
          · rw [ite_eq_right htl, ite_eq_left (by omega), show t = (S p).2.length by omega, upd_same]
        · rw [ite_eq_right (by simpa using h0)]
          apply wp_skip
          have hS2 : (S (p + 1)).2 = (S p).2 := by rw [hS', ite_eq_right h0]
          exact tail le1 m2 W3f hw3f hWf
            (fun t ht => by rw [hWt _ (by omega)]; rw [hS2] at ht ⊢; exact hSt' t ht)
            (by rw [hS2]; exact hhc1) (hkp.trans hkpf) (hu.trans huf) (hout.trans houtf) (hk.trans hkf)
            (fun z hz => hgf _ (hg _ hz)) ho1 hk1 hep1 hdi1
  -- the loop
  refine DoWhile.wp_doDown (fun q le' m' => A q le' m' ∧
      PTree.get id.ep le' = some (.Vptr be (epOf eo (VI + q)))) (by omega) (by decide) ?_ ?_ ?_
    ⟨⟨W3, n, 0, hw3, ⟨.inl ⟨rfl, rfl⟩, fun k hk => by rw [ite_self, Nat.sub_zero]; exact hW3 k hk⟩,
      fun t ht => absurd ht (by simp [S]), hhc, hcnt, hh, Kept.refl _ _, Unch.refl _ _,
      Outside.refl _ _ _ _, Keep.refl _ _, fun _ h => h, fun _ _ => rfl⟩, by simpa using hep⟩ hdi
  · rintro q le' m' hq ⟨hA, hep'⟩ hdi'
    exact hstep q le' m' _ hq hA hep' hdi' fun le'' m'' hA' hep'' hdi'' =>
      ⟨rfl, rfl, ⟨hA', by rw [← Nat.add_assoc]; exact hep''⟩, hdi''⟩
  · rintro q le' m' v1 v2 ⟨⟨W3', cv, hv, hw3', hr, hSt', hhc', hcnt', hh', hkp, hu, hout, hk, hg, ho⟩, hep'⟩
    exact ⟨⟨W3', cv, hv, hw3', hr, hSt',
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hhc',
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hcnt',
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hh', hkp, hu, hout, hk, hg,
      fun x hx => by
        rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)),
          temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]⟩,
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hep'⟩
  · rintro le' m' ⟨⟨W3', cv, hv, hw3', hr, hSt', hhc', hcnt', hh', hkp, hu, hout, hk, hg, ho⟩, -⟩
    exact hQ le' m' W3' cv hv hw3' hr hSt' hhc' hcnt' hh' hkp hu hout hk hg ho

/-! ## The second pass -/

/-- The second pass, over the listed cells from `h = 0`:
`if (hitcells > 0) do { k = stack[h]; if (hts[k] < sz[k]) ++cnt; hts[k] = 0; } while (++h < hitcells);`,
as `listStep` folds over the list. -/
theorem wp_list {Q : Logic.Post} {c : Cells} {lab : Array Nat} {W1 W3 : Nat → val} {A : Array Nat}
    {Ls : List Nat}
    (h : CF m le G be eo w o1b) (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hLs : ∀ x ∈ Ls, x < c.starts.size) (hLn : Ls.length ≤ c.starts.size)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir (Ls.length : Int))))
    (hcnt : PTree.get id.cnt le = some (.Vint (ir 0)))
    (hh0 : PTree.get id.h le = some (.Vint (ir 0)))
    (hA : A.size = c.starts.size) (hAb : ∀ k : Nat, A[k]! ≤ n)
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (A[k]! : Int)))
    (hSt : ∀ t < Ls.length, W3 (n / 2 + t) = .Vint (ir (Ls[t]! : Int)))
    (hQ : ∀ le' m' W3', ArrayAt m' .Mint32 (w 2) 0 W3' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir ((Ls.foldl (listStep c.sizes) (A, 0)).1[k]! : Int))) →
      PTree.get id.cnt le' = some (.Vint (ir ((Ls.foldl (listStep c.sizes) (A, 0)).2 : Int))) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ CLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge FC (hloop listBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let K := c.starts.size
  let N := Ls.length
  let T := fun q => (Ls.take q).foldl (listStep c.sizes) (A, 0)
  have hTs : ∀ q, q < N → T (q + 1) = listStep c.sizes (T q) Ls[q]! := fun q hq => by
    simp only [T]
    rw [List.take_succ_eq_append_getElem hq, List.foldl_append, List.foldl_cons, List.foldl_nil,
      getElem!_pos Ls q hq]
  have hTb : ∀ q, (T q).1.size = K ∧ (∀ k : Nat, (T q).1[k]! ≤ n) ∧ (T q).2 ≤ q := fun q => by
    obtain ⟨a, b, d⟩ := list_fold c.sizes (Ls.take q) A 0
    have := List.length_take_le q Ls
    exact ⟨by simp only [T]; rw [a, hA], fun k => by have := b k; have := hAb k; simp only [T]; omega,
      by simp only [T]; omega⟩
  have hTN : T N = Ls.foldl (listStep c.sizes) (A, 0) := by simp only [T, N, List.take_length]
  let B := fun (q : Nat) (le' : temp_env) (m' : mem) => ∃ W3',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
    (∀ k < K, W3' k = .Vint (ir ((T q).1[k]! : Int))) ∧
    (∀ t < N, W3' (n / 2 + t) = .Vint (ir (Ls[t]! : Int))) ∧
    PTree.get id.cnt le' = some (.Vint (ir ((T q).2 : Int))) ∧ Kept W3 W3' n ∧
    Unch m m' (· = w 2) ∧ HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ CLocal x → PTree.get x le' = PTree.get x le
  refine DoWhile.wp_doUp B (by omega) (by decide) (by decide) (by decide) ?_ ?_ ?_
    ⟨W3, hw3, hW3, hSt, hcnt, Kept.refl _ _, Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _,
      fun _ h => h, fun _ _ => rfl⟩ hh0 hhc
  · rintro q le' m' hq ⟨W3', hw3', hW3', hSt', hcnt', hkp, hu, hout, hk3, hg, ho⟩ hh hn'
    have hf := (h.unch hu).temps (le' := le') fun x hx => ho x (cargs_not_local x hx)
    have hw1' := hw1.unch hu (h.wdist 0 2 (by decide))
    obtain ⟨hTz, hTbd, hTc⟩ := hTb q
    have hxL : Ls[q]! ∈ Ls := by rw [getElem!_pos Ls q hq]; exact List.getElem_mem hq
    obtain ⟨x, hx⟩ : ∃ x, x = Ls[q]! := ⟨_, rfl⟩
    have hxK : x < K := by rw [hx]; exact hLs _ hxL
    have hsz := hgood.sizeLe x hxK
    -- `k = stack[h];`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_off (pe := .Etempvar id.stack (tptr tint)) (e := empty_env) (le := le') (off := n / 2)
      hw3' (by omega) (eval_ptmp hf.hst) rfl hf.o1b (tv id.h) q (by omega) hh rfl,
      hSt' q hq, ← hx]
    let le1 := PTree.set id.k (.Vint (ir (x : Int))) le'
    have hk1 : PTree.get id.k le1 = some (.Vint (ir (x : Int))) := temps_gss _ _ _
    have hf1 := hf.temps (le' := le1) fun z hz => temps_gso _ _ (by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hcnt1 : PTree.get id.cnt le1 = some (.Vint (ir ((T q).2 : Int))) := by
      rw [temps_gso _ _ (by decide)]; exact hcnt'
    show Wp xi sge FC _ _ empty_env le1 m'
    have hT' := hTs q hq
    rw [← hx] at hT'
    -- the tail `hts[k] = 0;`, from any count
    have tail : ∀ le2, PTree.get id.k le2 = some (.Vint (ir (x : Int))) →
        PTree.get id.cnt le2 = some (.Vint (ir ((T (q + 1)).2 : Int))) →
        (∀ z, z ≠ id.cnt → PTree.get z le2 = PTree.get z le1) →
        Wp xi sge FC (sk (.Sassign (iat id.hts (tv id.k)) (ci 0 tint)))
          (DoWhile.bodyPost empty_env Q fun le' m' => B (q + 1) le' m' ∧
            PTree.get id.h le' = some (.Vint (ir q)) ∧
            PTree.get id.hitcells le' = some (.Vint (ir N))) empty_env le2 m' := by
      intro le2 hk2 hc2 ho2
      have hf2 := hf1.temps (le' := le2) fun z hz => ho2 z (by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      wp_step; wp_step
      refine wp_idx_store_at (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero)
        hw3' (by omega) (eval_ptmp hf2.hhts) rfl rfl rfl (tv id.k) x (by omega)
        (zero_lo x) (zero_hi (show x < n by omega)) hk2 rfl
        (ci 0 tint) tint rfl (.Vint (ir 0)) (.Vint (ir 0)) rfl rfl rfl ?_
      intro m3 hw3a hout3 hu3 hk3' hg3
      refine ⟨by simp, rfl, ⟨_, hw3a,
        fun k hk' => ?_, fun t ht => ?_, hc2, hkp.upd x 0 (by omega), hu.trans hu3,
        hout.trans hout3, hk3.trans hk3', fun z hz => hg3 _ (hg _ hz), fun z hz => by
          rw [ho2 z (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
            ho z hz]⟩, by rw [ho2 _ (by decide), temps_gso _ _ (by decide)]; exact hh,
        by rw [ho2 _ (by decide), temps_gso _ _ (by decide)]; exact hn'⟩
      · rw [hT']
        simp only [listStep]
        rw [get_set]
        by_cases hkx : k = x
        · subst hkx; rw [upd_same, ite_eq_left ⟨rfl, by rw [hTz]; exact hxK⟩]; rfl
        · rw [upd_ne _ _ hkx, ite_eq_right (fun e => hkx e.1.symm)]; exact hW3' k hk'
      · rw [upd_ne _ _ (by omega)]; exact hSt' t ht
    -- `if (hts[k] < sz[k]) ++cnt;`
    have hv := eval_idx (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
      (le := le1) hw3' (by omega) (eval_ptmp hf1.hhts) rfl rfl rfl (tv id.k) x
      (by omega) hk1 rfl
    rw [hW3' x hxK] at hv
    have hs := eval_off (pe := .Etempvar id.sz (tptr tint)) (e := empty_env) (le := le1) (off := n / 2)
      hw1' (by omega) (eval_ptmp hf1.hsz) rfl h.o1b (tv id.k) x (by omega) hk1 rfl
    rw [hW1 x hxK] at hs
    have hb := hTbd x
    wp_step; wp_step; wp_step
    apply wp_if_eval
    rw [Exec.evalExpr, hv, hs]
    simp only [typeof, cop]
    rw [ir_lt (a := ((T q).1[x]! : Int)) (b := (c.sizes[x]! : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hlt : (T q).1[x]! < c.sizes[x]!
    · rw [ite_eq_left (by simpa using hlt)]
      have hc : (T (q + 1)).2 = (T q).2 + 1 := by rw [hT']; simp only [listStep, ite_eq_left hlt]
      wp_step; wp_step
      apply wp_set_eval
      simp only [Exec.evalExpr, hcnt1, typeof, cop, ir_add]
      exact tail _ (by rw [temps_gso _ _ (by decide)]; exact hk1)
        (by rw [temps_gss, hc]; push_cast; rfl) fun z hz => temps_gso _ _ hz
    · rw [ite_eq_right (by simpa using hlt)]
      apply wp_skip
      have hc : (T (q + 1)).2 = (T q).2 := by rw [hT']; simp only [listStep, ite_eq_right hlt]
      exact tail le1 hk1 (by rw [hc]; exact hcnt1) fun _ _ => rfl
  · rintro q le' m' v1 v2 ⟨W3', hw3', hW3', hSt', hcnt', hkp, hu, hout, hk3, hg, ho⟩
    exact ⟨W3', hw3', hW3', hSt',
      by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hcnt', hkp, hu, hout, hk3, hg,
      fun x hx => by
        rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)),
          temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]⟩
  · rintro le' m' ⟨W3', hw3', hW3', -, hcnt', hkp, hu, hout, hk3, hg, ho⟩
    rw [hTN] at hW3' hcnt'
    exact hQ le' m' W3' hw3' hW3' hcnt' hkp hu hout hk3 hg ho

end

/-! ## The callee -/

/-- The arguments of `bestcell_sg_count`. -/
def countArgs (be : block) (eo : ptrofs) (VI D n : Nat) (w : Fin 4 → block) (o1b : ptrofs) : List val :=
  [.Vptr be eo, .Vlong (lr VI), .Vint (ir D), .Vint (ir n), .Vptr (w 1) Ptrofs.zero,
   .Vptr (w 2) Ptrofs.zero, .Vptr (w 2) o1b, .Vptr (w 0) o1b]

/-- The hits and the listed cells of the row `[VI, VI + D)`. -/
abbrev rowHits {n : Nat} (G : Hex.SparseGraph n) (c : Cells) (H : Array Nat) (VI D : Nat) :
    Array Nat × List Nat :=
  (List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])

/-- `bestcell_sg_count`'s specification: both passes over the row from all-zero
hits, returning the count; `HITS` changes only in its first `n` entries. -/
def countSpec {n : Nat} (G : Hex.SparseGraph n) (c : Cells) (lab : Array Nat) (be : block)
    (eo : ptrofs) (w : Fin 4 → block) (o1b : ptrofs) (VI D : Nat) (H : Array Nat)
    (W1 W2 W3 : Nat → val) : FunSpec where
  pre args m := args = countArgs be eo VI D n w o1b ∧ Good n lab c ∧
    intOfZ (Ptrofs.unsigned o1b) = 0 + csize .Mint32 * ((n / 2 : Nat) : Int) ∧
    ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size ∧
    (∀ k k', k ≠ k' → w k ≠ w k') ∧ (∀ k, w k ≠ be) ∧ 0 < n ∧ n < 1073741824 ∧
    ArrayAt m .Mint32 (w 0) 0 W1 n ∧ (∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int))) ∧
    ArrayAt m .Mint32 (w 1) 0 W2 n ∧ (∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int))) ∧
    VI + D ≤ G.neighbors.size ∧ D ≤ n ∧ H.size = c.starts.size ∧ (∀ k : Nat, H[k]! = 0) ∧
    ArrayAt m .Mint32 (w 2) 0 W3 n ∧ (∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
  post _ m t v m' := t = E0 ∧
    v = .Vint (ir (((rowHits G c H VI D).2.foldl (listStep c.sizes) ((rowHits G c H VI D).1, 0)).2 : Int)) ∧
    ∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
      (∀ k < c.starts.size, W3' k = .Vint (ir
        (((rowHits G c H VI D).2.foldl (listStep c.sizes) ((rowHits G c H VI D).1, 0)).1[k]! : Int))) ∧
      Kept W3 W3' n ∧ Unch m m' (· = w 2) ∧ HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z)

/-- `bestcell_sg_count`'s temporaries on entry. -/
def countEntry (be : block) (eo : ptrofs) (VI D n : Nat) (w : Fin 4 → block) (o1b : ptrofs) :
    temp_env :=
  PTree.set id.sz (.Vptr (w 0) o1b) (PTree.set id.stack (.Vptr (w 2) o1b)
    (PTree.set id.hts (.Vptr (w 2) Ptrofs.zero) (PTree.set id.nn (.Vptr (w 1) Ptrofs.zero)
      (PTree.set id.n (.Vint (ir n)) (PTree.set id.di (.Vint (ir D))
        (PTree.set id.vi (.Vlong (lr VI)) (PTree.set id.e (.Vptr be eo)
          (create_undef_temps FC.fn_temps))))))))

theorem count_satisfies {n : Nat} (G : Hex.SparseGraph n) (c : Cells) (lab : Array Nat) (be : block)
    (eo : ptrofs) (w : Fin 4 → block) (o1b : ptrofs) (VI D : Nat) (H : Array Nat)
    (W1 W2 W3 : Nat → val) :
    Satisfies xi sge (.Internal FC) (countSpec G c lab be eo w o1b VI D H W1 W2 W3) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = countEntry be eo VI D n w o1b ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, countEntry be eo VI D n w o1b, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hgood, ho1b, hearr, hwd, hwe, hn0, hnlt, hw1, hW1, hw2, hW2, hVD, hDn, hH, hHz,
      hw3, hW3⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.«nausparse:bestcell_sg_count».fn_body_eq, count_body_eq]
    have hf : CF m (countEntry be eo VI D n w o1b) G be eo w o1b :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, ho1b, hearr, hwd, hwe, hn0, hnlt⟩
    have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
    -- `hitcells = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    -- `ep = e + vi;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_setEp (by rw [temps_gso _ _ (by decide)]; exact hf.he)
      (by rw [temps_gso _ _ (by decide)]; rfl)]
    let le1 := PTree.set id.ep (.Vptr be (epOf eo VI))
      (PTree.set id.hitcells (.Vint (ir 0)) (countEntry be eo VI D n w o1b))
    have hf1 := hf.temps (le' := le1) fun z hz => by
      simp only [le1]
      rw [temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- `cnt = n; h = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    let le1' := PTree.set id.h (.Vint (ir 0)) (PTree.set id.cnt (.Vint (ir n)) le1)
    show Wp xi sge FC _ _ empty_env le1' m
    have hf1' := hf1.temps (le' := le1') fun z hz => by
      simp only [le1']
      rw [temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    apply wp_seq; simp only [seqPost, Post.after]
    let g := Graph.ofGraph G
    let R := List.range' VI D
    have hRb : ∀ k ∈ rowCells g c.nntcell R, k < H.size := fun k hk => by
      rw [hH]; exact rowCells_lt hgood hVD k hk
    obtain ⟨hLm, -, hLn⟩ := list_bound g c.nntcell hHz R hRb
    obtain ⟨hHs, hHb, -⟩ := hit_fold g c.nntcell R H
    rw [hH] at hLm hLn
    refine wp_hits (lab := lab) hf1' hgood hw2 hW2
      (by simp only [le1']; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact temps_gss _ _ _)
      rfl hVD hDn hH hHz
      (by simp only [le1']; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
        temps_gss])
      (by simp only [le1']; rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _) hw3 hW3 ?_
    intro le2 m2 W3a cv hv hw3a hrun hSta hhc2 hcnt2 hh2 hkp2 hu2 hout2 hk2 hg2 ho2
    have hf2 := (hf1.unch hu2).temps (le' := le2) fun x hx => by
      rw [ho2 x (cargs_not_local x hx)]; simp only [le1']
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- `if (cnt != n) hts[cnt] += h;`
    apply wp_seq
    refine wp_flush hf2 hw3a hKn hcnt2 hh2 hrun (fun k _ => by
      have h1 := hHb k; rw [hHz k, List.length_range'] at h1
      rw [hitL_fst]; exact Nat.lt_of_le_of_lt h1 (by omega)) ?_
    intro m2' W3f hw3f hWf hWt hkpf huf houtf hkf hgf
    simp only [seqPost, Post.after]
    have hf2' := hf2.unch huf
    -- `cnt = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    have hL1 := hitL_fst g c.nntcell R (H, [])
    -- `h = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_list (lab := lab) (hf2'.temps fun z hz => by
        rw [temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          temps_gso _ _ (by rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]) hgood
      (hw1.unch (hu2.trans huf) (hwd 0 2 (by decide))) hW1 hLm hLn
      (by rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hhc2)
      (by rw [temps_gso _ _ (by decide)]; exact temps_gss _ _ _) (temps_gss _ _ _)
      (by rw [hL1, hHs, hH])
      (fun k => by
        rw [hL1]; have h1 := hHb k; rw [hHz k, List.length_range'] at h1
        exact Nat.le_trans h1 (by omega))
      hw3f hWf (fun t ht => by rw [hWt _ (by omega)]; exact hSta t ht) ?_
    intro le3 m3 W3b hw3b hW3b hcnt3 hkp3 hu3 hout3 hk3 hg3 _
    wp_step; wp_step
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hcnt3, typeof, cop, sparse.fn.«nausparse:bestcell_sg_count».fn_return_eq, Isautom.free_empty]
    exact ⟨by simp, rfl, W3b, hw3b, hW3b, (hkp2.trans hkpf).trans hkp3, (hu2.trans huf).trans hu3,
      (hout2.trans houtf).trans hout3, (hk2.trans hkf).trans hk3, fun z hz => hg3 _ (hgf _ (hg2 _ hz))⟩

/-! ## The call in `bestcell_sg` -/

theorem type_count : type_of_fundef (.Internal FC) = countTy := rfl

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
  {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
  {w : Fin 4 → block} {o1b : ptrofs}

/-- `k = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);` -/
theorem wp_countCall {Q : Logic.Post} {c : Cells} {W1 W2 W3 : Nat → val} {H : Array Nat}
    {VI D : Nat}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hvi : PTree.get id.vi le = some (.Vlong (lr VI))) (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hVD : VI + D ≤ G.neighbors.size) (hDn : D ≤ n)
    (hH : H.size = c.starts.size) (hHz : ∀ k : Nat, H[k]! = 0)
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
    (hQ : ∀ le' m' W3', ArrayAt m' .Mint32 (w 2) 0 W3' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir
        (((rowHits G c H VI D).2.foldl (listStep c.sizes) ((rowHits G c H VI D).1, 0)).1[k]! : Int))) →
      PTree.get id.k le' = some (.Vint (ir (((rowHits G c H VI D).2.foldl (listStep c.sizes)
        ((rowHits G c H VI D).1, 0)).2 : Int))) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, x ≠ id.tc → x ≠ id.k → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F countCall Q empty_env le m := by
  have hwe : ∀ k, w k ≠ be := fun k => h.wapart k be (by simp)
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.count Ptrofs.zero)
    (targs := [tptr tint, tulong, tint, tint, tptr tint, tptr tint, tptr tint, tptr tint])
    (tres := tint) (cc := Common.AST.cc_default) _
    (countSpec G c lab be eo w o1b VI D H W1 W2 W3) (count_satisfies G c lab be eo w o1b VI D H W1 W2 W3)
    rfl ?_ ?_ ?_ type_count
    ⟨rfl, hgood, h.o1b, h.earr, h.wdist, hwe, h.n0, h.nlt, hw1, hW1, hw2, hW2, hVD, hDn, hH, hHz, hw3,
      hW3⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get sparse.id.«nausparse:bestcell_sg_count» (empty_env : env) = none from rfl,
      find_count, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, eval_ptmp h.he, eval_ptmp hvi, eval_ptmp hdi, eval_ptmp h.hn,
      eval_gvar (k := 1) find_work2 (h.wptr 1), eval_gvar (k := 2) find_work3 (h.wptr 2),
      eval_ptmp h.hst, eval_ptmp h.h1b, typeof, cop, countArgs]
  · simp [Genv.find_funct, funct_count]
  rintro t v m' ⟨rfl, rfl, W3', hw3', hW3', hkp, hu, hout, hk, hg⟩
  simp only [set_opttemp, E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr, temps_gss]
  exact hQ _ m' W3' hw3' hW3' (temps_gss _ _ _) hkp hu hout hk hg
    fun x h1 h2 => by rw [temps_gso _ _ h2, temps_gso _ _ h1]

/-! ## The pruned loop over the cells -/

/-- A cell's count is at most its first vertex's degree and at most the number of cells. -/
theorem countAt_le {c : Cells} (hgood : Good n lab c) (hls : ∀ j < n, lab[j]! < n) {q : Nat}
    (hq : q < c.starts.size) :
    countAt (Graph.ofGraph G) lab c q ≤ (Graph.ofGraph G).degree lab[c.starts[q]!]! ∧
      countAt (Graph.ofGraph G) lab c q ≤ c.starts.size := by
  let g := Graph.ofGraph G
  let P := ((List.range q).foldl (pick g lab c) (Array.replicate c.starts.size 0, 0, 0)).1
  obtain ⟨hPs, hPz⟩ : Zero c.starts.size P := zero_pick g lab c _ _ (zero_init _)
  have hu := hls _ (hgood.startLt q hq)
  obtain ⟨u, hu''⟩ : ∃ u, u = lab[c.starts[q]!]! := ⟨_, rfl⟩
  rw [← hu''] at hu ⊢
  have hlast := offsets_last G (show u + 1 ≤ n by omega)
  have hmono := offsets_le G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
  have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
    show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
      (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
    omega
  let R := List.range' g.offsets[u]! (g.degree u)
  have hRb : ∀ k ∈ rowCells g c.nntcell R, k < P.size := fun k hk => by
    rw [hPs]; exact rowCells_lt hgood hVD k hk
  obtain ⟨-, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
  obtain ⟨-, -, hLn⟩ := list_bound g c.nntcell hPz R hRb
  have hJ := (joins_zero g c.nntcell c.sizes (h := P) hPz u).2.2
  have eC : countAt g lab c q = (joins g c.nntcell c.sizes P u).2 := by rw [hu'']; rfl
  have eJ : joins g c.nntcell c.sizes P u = R.foldl (countStep g c.nntcell c.sizes)
      (R.foldl (hitStep g c.nntcell) P, 0) := rfl
  rw [eJ] at hJ eC
  refine ⟨?_, ?_⟩
  · rw [eC]; simp only [row, List.length_range'] at hJ; exact hJ
  · rw [eC, ← hL3]
    have := (list_fold c.sizes (R.foldl (hitL g c.nntcell) (P, [])).2
      (R.foldl (hitL g c.nntcell) (P, [])).1 0).2.2
    rw [hPs] at hLn
    omega

/-- The temporaries the pruned loop sets. -/
def PLocal (x : ident) : Prop :=
  x = id.i ∨ x = id.k ∨ x = id.vi ∨ x = id.di ∨ x = id.tc ∨ x = id.j ∨ x = id.maxcnt

instance (x : ident) : Decidable (PLocal x) := by unfold PLocal; infer_instance

theorem args_not_p : ∀ x, Args x → ¬ PLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

theorem plocal_set {le le' : temp_env} (ho : ∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le)
    {y : ident} (hy : PLocal y) (v : val) :
    ∀ x, ¬ PLocal x → PTree.get x (PTree.set y v le') = PTree.get x le := fun x hx => by
  rw [temps_gso _ _ (fun e => hx (by rw [e]; exact hy)), ho x hx]

/-- `j = 0; maxcnt = -1;` then `for (i = 0; i < nnt; ++i) { if (maxcnt >= nnt) break;
k = lab[START[i]]; di = d[k]; if (di > maxcnt) { vi = v[k]; k = bestcell_sg_count(...);
if (k > maxcnt) { j = i; maxcnt = k; } } }`: `j` ends as the full loop's `bestAt`. A count is at
most `d[k]` and at most `nnt` (`countAt_le`), so the cells skipped could not have replaced
the best so far (`bestAt_skip`). -/
theorem wp_prune {Q : Logic.Post} {c : Cells} {W1 W2 W3 : Nat → val}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 k = .Vint (ir (c.starts[k]! : Int)) ∧
      W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n)
    (hz : ∀ k < c.starts.size, W3 k = .Vint (ir 0))
    (hK : PTree.get id.nnt le = some (.Vint (ir (c.starts.size : Int))))
    (hj : PTree.get id.j le = some (.Vlong (lr 0)))
    (hmx : PTree.get id.maxcnt le = some (.Vint (ir (-1))))
    (hQ : ∀ le' m', PTree.get id.j le' =
        some (.Vlong (lr ((bestAt (countAt (Graph.ofGraph G) lab c) c.starts.size).1 : Int))) →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) →
      (∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ (∀ k < c.starts.size, W3' k = .Vint (ir 0)) ∧
        Kept W3 W3' n) →
      HOut m m' (w 2) n → Keep m m' (w 2) → Keep m m' (w 3) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop pruneBody) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let cnt := countAt g lab c
  let P := fun q => ((List.range q).foldl (pick g lab c) (Array.replicate K 0, 0, 0)).1
  have hP : ∀ q, Zero K (P q) := fun q => zero_pick g lab c _ _ (zero_init K)
  have hcb : ∀ q < K, cnt q ≤ g.degree lab[c.starts[q]!]! ∧ cnt q ≤ K := fun q hq =>
    countAt_le hgood h.lsmall hq
  have hn23 : ∀ z, z = w 0 ∨ z = w 1 → ¬ (z = w 2 ∨ z = w 3) := by
    rintro z (rfl | rfl) (e | e)
    · exact h.wdist 0 2 (by decide) e
    · exact h.wdist 0 3 (by decide) e
    · exact h.wdist 1 2 (by decide) e
    · exact h.wdist 1 3 (by decide) e
  -- `maxcnt` lies in `[-1, K]`
  have hmb : ∀ q, q ≤ K → -1 ≤ (bestAt cnt q).2 ∧ (bestAt cnt q).2 ≤ K := fun q hq => by
    rcases bestAt_bound cnt q with ⟨-, e⟩ | ⟨-, h1, h2⟩
    · rw [e]; exact ⟨Int.le_refl _, show (-1 : Int) ≤ K by omega⟩
    · rw [h2]; have := (hcb (bestAt cnt q).1 (by omega)).2; omega
  let A := fun (le' : temp_env) (m' : mem) => ∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
    (∀ k < K, W3' k = .Vint (ir 0)) ∧ Kept W3 W3' n ∧ Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧
    HOut m m' (w 2) n ∧ Keep m m' (w 2) ∧ Keep m m' (w 3) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ PLocal x → PTree.get x le' = PTree.get x le
  let St := fun (q r : Nat) (le' : temp_env) => PTree.get id.i le' = some (.Vint (ir q)) ∧
    PTree.get id.j le' = some (.Vlong (lr ((bestAt cnt r).1 : Int))) ∧
    PTree.get id.maxcnt le' = some (.Vint (ir (bestAt cnt r).2))
  have hexit : ∀ le' m', A le' m' → PTree.get id.j le' = some (.Vlong (lr ((bestAt cnt K).1 : Int))) →
      Q.normal E0 empty_env le' m' := by
    rintro le' m' ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho⟩ hj'
    exact hQ le' m' hj' hu ⟨W3', hw3', hz3, hkp⟩ hout hk2 hk3 hg ho
  wp_step; wp_step; wp_step
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  refine wp_loop (I := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ q, q ≤ K ∧ v = K - q ∧
      St q q le' ∧ A le' m')
    (J := fun v t e' le' m' => t = E0 ∧ e' = empty_env ∧ ∃ q, q < K ∧ v = K - q ∧
      St q (q + 1) le' ∧ A le' m') ?_ ?_ (n := K)
    ⟨rfl, rfl, 0, Nat.zero_le _, rfl, ⟨temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hj,
      by rw [temps_gso _ _ (by decide)]; exact hmx⟩,
      W3, hw3, hz, Kept.refl _ _, Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, Keep.refl _ _,
      fun _ h => h, fun x hx => temps_gso _ _ fun e => hx (.inl e)⟩
  · rintro v t e' le' m' ⟨rfl, rfl, q, hqK, rfl, ⟨hi, hjq, hmq⟩, hA⟩
    obtain ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho⟩ := hA
    have hnnt' : PTree.get id.nnt le' = some (.Vint (ir K)) := by
      rw [ho _ (by decide)]; exact hK
    obtain ⟨hm1, hm2⟩ := hmb q hqK
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hi, hnnt', typeof, cop]
    rw [ir_lt (a := (q : Int)) (b := (K : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hqk : q < K
    · rw [ite_eq_left (by simpa using hqk)]
      apply wp_skip
      -- `if (maxcnt >= nnt) break;`
      wp_step; wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hmq, hnnt', typeof, cop]
      rw [ir_lt (a := (bestAt cnt q).2) (b := (K : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases hge : (K : Int) ≤ (bestAt cnt q).2
      · rw [ite_eq_left (by simpa using hge)]
        apply wp_break
        simp only [E0_append]
        refine hexit le' m' ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho⟩ ?_
        rw [bestAt_skip cnt q K (by omega) fun i h1 h2 => by have := (hcb i h2).2; omega]
        exact hjq
      rw [ite_eq_right (by simpa using hge)]
      apply wp_skip
      have hf := (h.unch (hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps
        (le' := le') fun x hx => ho x (args_not_p x hx)
      have hw1' := hw1.unch hu (hn23 _ (.inl rfl))
      have hw2' := hw2.unch hu (hn23 _ (.inr rfl))
      have hst := hgood.startLt q hqk
      obtain ⟨st, hst'⟩ : ∃ st, st = c.starts[q]! := ⟨_, rfl⟩
      rw [← hst'] at hst
      have hu' := h.lsmall st hst
      obtain ⟨u, hu''⟩ : ∃ u, u = lab[st]! := ⟨_, rfl⟩
      rw [← hu''] at hu'
      have hcq : cnt q ≤ g.degree u ∧ cnt q ≤ K := by
        have := hcb q hqk; rw [← hst', ← hu''] at this; exact this
      -- `k = lab[START[i]];`
      wp_step; wp_step; wp_step
      apply wp_set_eval
      have e1 := eval_idx (pe := .Evar id.work1 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le') hw1' (by omega) (eval_gvar (k := 0) find_work1 (hf.wptr 0)) rfl rfl rfl (tv id.i) q
        (by omega) hi rfl
      rw [(hW1 q hqk).1, ← hst'] at e1
      have e2 := eval_tidx (e := empty_env) (ty := tint) hf.larr (by omega) hf.hlab rfl rfl _ st hst e1 rfl
      rw [e2]
      have hku : ints lab st = .Vint (ir (u : Int)) := by
        rw [hu'']; rfl
      rw [hku]
      let le1 := PTree.set id.k (.Vint (ir (u : Int))) le'
      have hk1 : PTree.get id.k le1 = some (.Vint (ir (u : Int))) := temps_gss _ _ _
      have hf1 := hf.temps (le' := le1) fun x hx => temps_gso _ _ (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      -- `di = d[k];`
      wp_step; wp_step; wp_step
      apply wp_set_eval
      rw [eval_tidx (e := empty_env) (ty := tint) hf1.darr (by omega) hf1.hd rfl rfl _ u hu'
        (by simp only [Exec.evalExpr]; exact hk1) rfl]
      let le2 := PTree.set id.di (dVals G u) le1
      show Wp xi sge F _ _ empty_env le2 m'
      have hf2 := hf1.temps (le' := le2) fun x hx => temps_gso _ _ (by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have ho2 : ∀ x, ¬ PLocal x → PTree.get x le2 = PTree.get x le :=
        plocal_set (plocal_set ho (.inr (.inl rfl)) _) (.inr (.inr (.inr (.inl rfl)))) _
      have hDn : g.degree u ≤ n := degree_lt G hu'
      have hdi2 : PTree.get id.di le2 = some (.Vint (ir ((g.degree u : Nat) : Int))) := temps_gss _ _ _
      have hmq2 : PTree.get id.maxcnt le2 = some (.Vint (ir (bestAt cnt q).2)) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hmq
      have hi2 : PTree.get id.i le2 = some (.Vint (ir q)) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi
      have hj2 : PTree.get id.j le2 = some (.Vlong (lr ((bestAt cnt q).1 : Int))) := by
        simp only [le2, le1]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hjq
      have hA2 : A le2 m' := ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho2⟩
      -- `if (di > maxcnt)`
      wp_step; wp_step
      apply wp_if_eval
      simp only [Exec.evalExpr, hdi2, hmq2, typeof, cop]
      rw [ir_lt (a := (bestAt cnt q).2) (b := ((g.degree u : Nat) : Int)) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩]
      by_cases hgt : (bestAt cnt q).2 < ((g.degree u : Nat) : Int)
      · rw [ite_eq_left (by simpa using hgt)]
        -- `vi = v[k];`
        wp_step; wp_step; wp_step
        apply wp_set_eval
        rw [eval_tidx (e := empty_env) (ty := tulong) hf2.varr (by omega) hf2.hv rfl rfl _ u hu'
          (by simp only [Exec.evalExpr, le2]; rw [temps_gso _ _ (by decide)]; exact hk1) rfl]
        let le3 := PTree.set id.vi (vVals G u) le2
        show Wp xi sge F _ _ empty_env le3 m'
        have hf3 := hf2.temps (le' := le3) fun x hx => temps_gso _ _ (by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        have hvi3 : PTree.get id.vi le3 = some (.Vlong (lr ((g.offsets[u]! : Nat) : Int))) :=
          temps_gss _ _ _
        have hdi3 : PTree.get id.di le3 = some (.Vint (ir ((g.degree u : Nat) : Int))) := by
          simp only [le3]; rw [temps_gso _ _ (by decide)]; exact hdi2
        have hlast := offsets_last G (show u + 1 ≤ n by omega)
        have hmono := offsets_le G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
        have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
          show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
            (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
          omega
        obtain ⟨hPs, hPz⟩ := hP q
        let R := List.range' g.offsets[u]! (g.degree u)
        have hRb : ∀ k ∈ rowCells g c.nntcell R, k < (P q).size := fun k hk => by
          rw [hPs]; exact rowCells_lt hgood hVD k hk
        obtain ⟨hL1, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
        apply wp_seq; simp only [seqPost, Post.after]
        refine wp_countCall (H := P q) hf3 hgood hw1' (fun k hk => (hW1 k hk).2) hw2' hW2 hvi3 hdi3
          hVD hDn hPs hPz hw3' (fun k hk => by rw [hz3 k hk, hPz k]; rfl) ?_
        intro le4 m4 W3b hw3b hW3b hk4 hkp4 hu4 hout4 hk42 hg4 ho4
        rw [hL3] at hW3b hk4
        have hJ := joins_zero g c.nntcell c.sizes (h := P q) hPz u
        have eJ : joins g c.nntcell c.sizes (P q) u = R.foldl (countStep g c.nntcell c.sizes)
            (R.foldl (hitStep g c.nntcell) (P q), 0) := rfl
        have eC : cnt q = (joins g c.nntcell c.sizes (P q) u).2 := by
          rw [hu'', hst']; rfl
        rw [eJ] at hJ eC
        rw [← eC] at hk4
        have ho3 : ∀ x, ¬ PLocal x → PTree.get x le3 = PTree.get x le :=
          plocal_set ho2 (.inr (.inr (.inl rfl))) _
        have ho4' : ∀ x, ¬ PLocal x → PTree.get x le4 = PTree.get x le := fun x hx => by
          rw [ho4 x (fun e => hx (.inr (.inr (.inr (.inr (.inl e))))))
            (fun e => hx (.inr (.inl e))), ho3 x hx]
        have hA4 : A le4 m4 := ⟨W3b, hw3b, fun k hk => by rw [hW3b k hk, hJ.2.1 k]; rfl,
          hkp.trans hkp4, hu.trans (hu4.mono fun _ hz => .inl hz), hout.trans hout4,
          hk2.trans hk42, hk3.trans (Keep.unch hu4 (hf.wdist 3 2 (by decide))),
          fun z hz => hg4 _ (hg _ hz), ho4'⟩
        have hi4 : PTree.get id.i le4 = some (.Vint (ir q)) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hi2
        have hj4 : PTree.get id.j le4 = some (.Vlong (lr ((bestAt cnt q).1 : Int))) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hj2
        have hmq4 : PTree.get id.maxcnt le4 = some (.Vint (ir (bestAt cnt q).2)) := by
          rw [ho4 _ (by decide) (by decide), temps_gso _ _ (by decide)]; exact hmq2
        have hS := bestAt_succ cnt q
        -- `if (k > maxcnt) { j = i; maxcnt = k; }`
        wp_step; wp_step
        apply wp_if_eval
        simp only [Exec.evalExpr, hk4, hmq4, typeof, cop]
        rw [ir_lt (a := (bestAt cnt q).2) (b := ((cnt q : Nat) : Int)) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩]
        by_cases hlt : (bestAt cnt q).2 < ((cnt q : Nat) : Int)
        · rw [ite_eq_left (by simpa using hlt)]
          rw [ite_eq_left hlt] at hS
          wp_step; wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr, hi4, typeof, cop]
          rw [cast_int_long_ir (a := (q : Int)) ⟨by omega, by omega⟩]
          wp_step; wp_step
          apply wp_set_eval
          simp only [Exec.evalExpr]
          rw [temps_gso _ _ (by decide), hk4]
          refine ⟨by simp, by simp, q, hqk, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
          · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hi4
          · rw [temps_gso _ _ (by decide), temps_gss, hS]
          · rw [temps_gss, hS]
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hA4
            have pj : PLocal id.j := by decide
            have pm : PLocal id.maxcnt := by decide
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, plocal_set (plocal_set a10 pj _) pm _⟩
        · rw [ite_eq_right (by simpa using hlt)]
          rw [ite_eq_right hlt] at hS
          apply wp_skip
          exact ⟨by simp, rfl, q, hqk, rfl, ⟨hi4, by rw [hS]; exact hj4, by rw [hS]; exact hmq4⟩, hA4⟩
      · rw [ite_eq_right (by simpa using hgt)]
        apply wp_skip
        have hS : bestAt cnt (q + 1) = bestAt cnt q := by
          rw [bestAt_succ, ite_eq_right_iff.2 fun h' => absurd h' (by have := hcq.1; omega)]
        exact ⟨by simp, rfl, q, hqk, rfl, ⟨hi2, by rw [hS]; exact hj2, by rw [hS]; exact hmq2⟩, hA2⟩
    · rw [ite_eq_right (by simpa using hqk)]
      apply wp_break
      have : q = K := by omega
      subst this
      exact hexit le' m' ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho⟩ hjq
  · rintro v t e' le' m' ⟨rfl, rfl, q, hqK, rfl, ⟨hi, hjq, hmq⟩, hA⟩
    obtain ⟨W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, ho⟩ := hA
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hi, typeof, cop, ir_add]
    refine ⟨K - (q + 1), by omega, by simp, by simp, q + 1, by omega, rfl, ⟨?_,
      by rw [temps_gso _ _ (by decide)]; exact hjq, by rw [temps_gso _ _ (by decide)]; exact hmq⟩,
      W3', hw3', hz3, hkp, hu, hout, hk2, hk3, hg, plocal_set ho (.inl rfl) _⟩
    rw [temps_gss]; push_cast; rfl

end

end NautyVerified.Proofs.Sparse.Bestcell
