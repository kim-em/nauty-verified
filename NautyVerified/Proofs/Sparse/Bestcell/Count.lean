import NautyVerified.Proofs.Sparse.Bestcell.Joins
import NautyVerified.Proofs.Nextelement.Satisfies

/-!
# `bestcell_sg_count`, the outlined hit count

`bestcell_sg` calls the static `bestcell_sg_count(e, vi, di, n, NNTCELL, HITS,
stack, SIZE)` for each nontrivial cell (`c_source.sparse_bc_out_source`). The
callee reads the arrays through its parameters (`CF`), walks the row with `ep`
(`epOf eo i` is the address of `e[i]`) and counts `di` down.

`wp_hits`: the first pass over the row, as `hitL` folds over it (the hits, and
the cells hit listed in `stack`). `wp_list`: the second pass over the listed
cells, as `listStep` folds over them, counting in `cnt`. `count_satisfies`: the
callee meets `countSpec`. `wp_countCall`: the call and the store of its result
in `COUNT[i]`. `wp_joins`: the loop over the cells leaves `COUNT[i]` holding
`countAt i` (`list_joins`: the two passes end where `joins` does, and the hits
are all zero between cells, `joins_zero`).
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
def count : Common.Values.block := PArith.BinPos.Pos.of_nat 310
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
  x = id.k ∨ x = id.ch ∨ x = id.hitcells ∨ x = id.ep ∨ x = id.di ∨ x = id.h ∨ x = id.cnt

instance (x : ident) : Decidable (CLocal x) := by unfold CLocal; infer_instance

theorem cargs_not_local : ∀ x, CArgs x → ¬ CLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hx <;> decide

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

/-- The first pass over a row from all-zero hits:
`for (; di > 0; --di) { k = nn[*ep]; ++ep; if (k != n) { if (hts[k] == 0) stack[hitcells++] = k;
++hts[k]; } }`, as `hitL` folds over it. -/
theorem wp_hits {Q : Logic.Post} {c : Cells} {lab : Array Nat} {W2 W3 : Nat → val} {H : Array Nat}
    {VI D : Nat}
    (h : CF m le G be eo w o1b) (hgood : Good n lab c)
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hep : PTree.get id.ep le = some (.Vptr be (epOf eo VI)))
    (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hVD : VI + D ≤ G.neighbors.size) (hDn : D ≤ n)
    (hH : H.size = c.starts.size) (hHz : ∀ k : Nat, H[k]! = 0)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir 0)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
    (hQ : ∀ le' m' W3', ArrayAt m' .Mint32 (w 2) 0 W3' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir
        (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).1[k]! : Int))) →
      (∀ t < ((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length,
        W3' (n / 2 + t) = .Vint (ir
          (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2[t]! : Int))) →
      PTree.get id.hitcells le' = some (.Vint (ir
        (((List.range' VI D).foldl (hitL (Graph.ofGraph G) c.nntcell) (H, [])).2.length : Int))) →
      Kept W3 W3' n → Unch m m' (· = w 2) → HOut m m' (w 2) n → Keep m m' (w 2) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ CLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge FC (downLoop hitBody) Q empty_env le m := by
  have hnlt := h.nlt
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
  let A := fun (p : Nat) (le' : temp_env) (m' : mem) => ∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧
    (∀ k < K, W3' k = .Vint (ir ((S p).1[k]! : Int))) ∧
    (∀ t < (S p).2.length, W3' (n / 2 + t) = .Vint (ir ((S p).2[t]! : Int))) ∧
    PTree.get id.hitcells le' = some (.Vint (ir ((S p).2.length : Int))) ∧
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
    rintro p le' m' Q' hp ⟨W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩ hep' hdi' hQ'
    have hf := (h.unch hu).temps (le' := le') fun x hx => ho x (cargs_not_local x hx)
    have hw2' := hw2.unch hu (hf.wdist 1 2 (by decide))
    have hpn : VI + p < G.neighbors.size := by omega
    have hnb := neighbor_lt G hpn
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
      exact hQ' le1 m' ⟨W3', hw3', by rw [this]; exact hW3', by rw [this]; exact hSt',
        by rw [this]; exact hhc1, hkp, hu, hout, hk, hg, ho1⟩ hep1 hdi1
    · rw [ite_eq_left (by simp; omega)]
      have hxK : x < K := by omega
      have hb := hSb p x
      have hS' : S (p + 1) = ((S p).1.set! x ((S p).1[x]! + 1),
          if (S p).1[x]! = 0 then (S p).2 ++ [x] else (S p).2) := by
        rw [hS1']; unfold hitL; rw [← hx, ite_eq_left (by simp [hxn])]
      -- the tail `++hts[k];`, from any stack
      have tail : ∀ le2 m2 W3'', ArrayAt m2 .Mint32 (w 2) 0 W3'' n → (∀ k < K, W3'' k = W3' k) →
          (∀ t < (S (p + 1)).2.length, W3'' (n / 2 + t) = .Vint (ir ((S (p + 1)).2[t]! : Int))) →
          PTree.get id.hitcells le2 = some (.Vint (ir ((S (p + 1)).2.length : Int))) →
          Kept W3 W3'' n → Unch m m2 (· = w 2) → HOut m m2 (w 2) n → Keep m m2 (w 2) →
          (∀ z, Mem.valid_block m z → Mem.valid_block m2 z) →
          (∀ z, ¬ CLocal z → PTree.get z le2 = PTree.get z le) →
          PTree.get id.k le2 = some (.Vint (ir (x : Int))) →
          PTree.get id.ep le2 = some (.Vptr be (epOf eo (VI + p + 1))) →
          PTree.get id.di le2 = some (.Vint (ir ((D - p : Nat) : Int))) →
          Wp xi sge FC (sk (.Sassign (iat id.hts (tv id.k))
            (.Ebinop .Oadd (iat id.hts (tv id.k)) (ci 1 tint) tint))) Q' empty_env le2 m2 := by
        intro le2 m2 W3'' hw3a hW3a hSta hhc2 hkp2 hu2 hout2 hk2 hg2 ho2 hk2' hep2 hdi2
        have hf2 := (h.unch hu2).temps (le' := le2) fun x hx => ho2 x (cargs_not_local x hx)
        have hv := eval_idx (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
          (le := le2) hw3a (by omega) (eval_ptmp hf2.hhts) rfl rfl rfl (tv id.k) x
          (by omega) hk2' rfl
        rw [hW3a x hxK, hW3' x hxK] at hv
        wp_step; wp_step
        refine wp_idx_store_at (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) hw3a (by omega)
          (eval_ptmp hf2.hhts) rfl rfl rfl (tv id.k) x (by omega)
          (zero_lo x) (zero_hi (show x < n by omega)) hk2' rfl _ tint rfl
          (.Vint (ir (((S p).1[x]! + 1 : Nat) : Int))) (.Vint (ir (((S p).1[x]! + 1 : Nat) : Int)))
          (by rw [Exec.evalExpr, hv]; simp only [Exec.evalExpr, typeof, cop, ir_add]; push_cast; rfl)
          rfl rfl ?_
        intro m3 hw3b hout3 hu3 hk3 hg3
        refine hQ' le2 m3 ⟨_, hw3b, fun k hk' => ?_, fun t ht => ?_, hhc2,
          hkp2.upd x _ (by omega), hu2.trans hu3, hout2.trans hout3, hk2.trans hk3,
          fun z hz => hg3 _ (hg2 _ hz), ho2⟩ hep2 hdi2
        · rw [hS', get_set]
          by_cases hkx : k = x
          · subst hkx; rw [upd_same, ite_eq_left ⟨rfl, by rw [hSz]; exact hxK⟩]
          · rw [upd_ne _ _ hkx, ite_eq_right (fun e => hkx e.1.symm), hW3a k hk']; exact hW3' k hk'
        · have : t < K := by omega
          rw [upd_ne _ _ (by omega)]; exact hSta t ht
      have hv := eval_idx (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le1) hw3' (by omega) (eval_ptmp hf1.hhts) rfl rfl rfl (tv id.k) x
        (by omega) hk1 rfl
      rw [hW3' x hxK] at hv
      wp_step; wp_step; wp_step
      apply wp_if_eval
      rw [Exec.evalExpr, hv]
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
        show Wp xi sge FC _ _ empty_env le3 m'
        have ho3 : ∀ z, ¬ CLocal z → PTree.get z le3 = PTree.get z le := fun z hz => by
          simp only [le3]
          rw [temps_gso _ _ (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
            ho1 z hz]
        have hf3 := hf.temps (le' := le3) fun z hz => by
          rw [ho3 z (cargs_not_local z hz), ho z (cargs_not_local z hz)]
        -- `stack[ch] = k;`
        refine wp_store_off_at (pe := .Etempvar id.stack (tptr tint)) (off := n / 2) hw3' (by omega)
          (eval_ptmp hf3.hst) rfl hf3.o1b (tv id.ch) (S p).2.length (by omega)
          (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gss]) rfl (tv id.k) tint rfl
          (.Vint (ir (x : Int))) (.Vint (ir (x : Int)))
          (by simp only [Exec.evalExpr, le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
          rfl rfl ?_
        intro m1 hw3a hout1 hu1 hk1' hg1
        refine tail le3 m1 _ hw3a (fun k hk' => upd_ne _ _ (by omega)) (fun t ht => ?_)
          (by rw [hS2, List.length_append]; simp only [le3, List.length_singleton]; rw [temps_gss])
          (hkp.upd _ x (by omega)) (hu.trans hu1) (hout.trans hout1) (hk.trans hk1')
          (fun z hz => hg1 _ (hg _ hz)) ho3
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hk1)
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hep1)
          (by simp only [le3]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hdi1)
        rw [hS2, get_concat]
        rw [hS2, List.length_append, List.length_singleton] at ht
        by_cases htl : t < (S p).2.length
        · rw [ite_eq_left htl, upd_ne _ _ (by omega)]; exact hSt' t htl
        · rw [ite_eq_right htl, ite_eq_left (by omega), show t = (S p).2.length by omega, upd_same]
      · rw [ite_eq_right (by simpa using h0)]
        apply wp_skip
        have hS2 : (S (p + 1)).2 = (S p).2 := by rw [hS', ite_eq_right h0]
        exact tail le1 m' W3' hw3' (fun _ _ => rfl) (by rw [hS2]; exact hSt') (by rw [hS2]; exact hhc1)
          hkp hu hout hk hg ho1 hk1 hep1 hdi1
  -- the loop
  let I := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ q, v = D - q ∧ q ≤ D ∧ A q le' m' ∧
      PTree.get id.ep le' = some (.Vptr be (epOf eo (VI + q))) ∧
      PTree.get id.di le' = some (.Vint (ir ((D - q : Nat) : Int)))
  let J := fun (v : Nat) (tr : trace) (e' : env) (le' : temp_env) (m' : mem) => tr = E0 ∧
    e' = empty_env ∧ ∃ q, v = D - q ∧ q < D ∧ A (q + 1) le' m' ∧
      PTree.get id.ep le' = some (.Vptr be (epOf eo (VI + q + 1))) ∧
      PTree.get id.di le' = some (.Vint (ir ((D - q : Nat) : Int)))
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := D - 0)
    ⟨rfl, rfl, 0, rfl, Nat.zero_le _, ⟨W3, hw3, hW3, fun t ht => absurd ht (by simp [S]),
      hhc, Kept.refl _ _, Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, fun _ h => h,
      fun _ _ => rfl⟩, by simpa using hep, by simpa using hdi⟩
  · rintro v tr e' le' m' ⟨rfl, rfl, q, rfl, hqD, hA, hep', hdi'⟩
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hdi', typeof, cop]
    rw [ir_lt (a := (0 : Int)) (b := ((D - q : Nat) : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hq : q < D
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int)) = true from decide_eq_true (by omega)]
      simp (config := {decide := true}) only [cop, ite_true]
      apply wp_skip
      simp only [seqPost, Post.after, E0_append]
      exact hstep q le' m' _ hq hA hep' hdi' fun le'' m'' hA' hep'' hdi'' =>
        ⟨rfl, rfl, q, rfl, hq, hA', hep'', hdi''⟩
    · rw [show decide ((0 : Int) < ((D - q : Nat) : Int)) = false from decide_eq_false (by omega)]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_break
      simp only [E0_append]
      obtain ⟨W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩ := hA
      rw [show q = D by omega] at hW3' hSt' hhc'
      exact hQ le' m' W3' hw3' hW3' hSt' hhc' hkp hu hout hk hg ho
  · rintro v tr e' le' m' ⟨rfl, rfl, q, rfl, hq, hA, hep', hdi'⟩
    wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hdi', typeof, cop, ir_sub]
    obtain ⟨W3', hw3', hW3', hSt', hhc', hkp, hu, hout, hk, hg, ho⟩ := hA
    refine ⟨D - (q + 1), by omega, by simp, rfl, q + 1, rfl, by omega,
      ⟨W3', hw3', hW3', hSt', by rw [temps_gso _ _ (by decide)]; exact hhc', hkp, hu, hout, hk, hg,
        fun x hx => by rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]⟩,
      by rw [temps_gso _ _ (by decide)]; exact hep', ?_⟩
    rw [temps_gss, show ((D - q : Nat) : Int) - 1 = ((D - (q + 1) : Nat) : Int) by omega]

/-! ## The second pass -/

/-- The second pass, over the listed cells: `k = stack[h]; if (hts[k] < sz[k]) ++cnt;
hts[k] = 0;`, as `listStep` folds over the list. -/
theorem wp_list {Q : Logic.Post} {c : Cells} {lab : Array Nat} {W1 W3 : Nat → val} {A : Array Nat}
    {Ls : List Nat}
    (h : CF m le G be eo w o1b) (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hLs : ∀ x ∈ Ls, x < c.starts.size) (hLn : Ls.length ≤ c.starts.size)
    (hhc : PTree.get id.hitcells le = some (.Vint (ir (Ls.length : Int))))
    (hcnt : PTree.get id.cnt le = some (.Vint (ir 0)))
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
  refine wp_forLoop id.h id.hitcells _ N (by omega)
    (fun q le' m' => q ≤ N ∧ PTree.get id.h le' = some (.Vint (ir q)) ∧
      PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B q le' m')
    (fun q le' m' => PTree.get id.h le' = some (.Vint (ir q)) ∧ q < N ∧
      PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B (q + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro q le' m' ⟨hq, hh, hn', -⟩
    exact ⟨hq, hh, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hhc, W3, hw3,
      hW3, hSt, by rw [temps_gso _ _ (by decide)]; exact hcnt, Kept.refl _ _, Unch.refl _ _,
      Outside.refl _ _ _ _, Keep.refl _ _, fun _ h => h,
      fun x hx => temps_gso _ _ fun e => hx (by rw [e]; decide)⟩
  · rintro q le' m' hq ⟨-, hh, hn', W3', hw3', hW3', hSt', hcnt', hkp, hu, hout, hk3, hg, ho⟩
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
          { normal := fun t _ le' m' => t = E0 ∧ PTree.get id.h le' = some (.Vint (ir q)) ∧ q < N ∧
              PTree.get id.hitcells le' = some (.Vint (ir N)) ∧ B (q + 1) le' m' } empty_env le2 m' := by
      intro le2 hk2 hc2 ho2
      have hf2 := hf1.temps (le' := le2) fun z hz => ho2 z (by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      wp_step; wp_step
      refine wp_idx_store_at (pe := .Etempvar id.hts (tptr tint)) (ofs := Ptrofs.zero)
        hw3' (by omega) (eval_ptmp hf2.hhts) rfl rfl rfl (tv id.k) x (by omega)
        (zero_lo x) (zero_hi (show x < n by omega)) hk2 rfl
        (ci 0 tint) tint rfl (.Vint (ir 0)) (.Vint (ir 0)) rfl rfl rfl ?_
      intro m3 hw3a hout3 hu3 hk3' hg3
      refine ⟨by simp, by rw [ho2 _ (by decide), temps_gso _ _ (by decide)]; exact hh, hq,
        by rw [ho2 _ (by decide), temps_gso _ _ (by decide)]; exact hn', _, hw3a,
        fun k hk' => ?_, fun t ht => ?_, hc2, hkp.upd x 0 (by omega), hu.trans hu3,
        hout.trans hout3, hk3.trans hk3', fun z hz => hg3 _ (hg _ hz), fun z hz => by
          rw [ho2 z (fun e => hz (by rw [e]; decide)), temps_gso _ _ (fun e => hz (by rw [e]; decide)),
            ho z hz]⟩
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
  · rintro q le' m' ⟨hh, hq, hn', W3', hw3', hW3', hSt', hcnt', hkp, hu, hout, hk3, hg, ho⟩
    exact ⟨hh, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', hw3',
      hW3', hSt', by rw [temps_gso _ _ (by decide)]; exact hcnt', hkp, hu, hout, hk3, hg, fun x hx => by
        rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)), ho x hx]⟩
  · rintro le' m' ⟨-, -, -, W3', hw3', hW3', -, hcnt', hkp, hu, hout, hk3, hg, ho⟩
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
    apply wp_seq; simp only [seqPost, Post.after]
    let g := Graph.ofGraph G
    let R := List.range' VI D
    have hRb : ∀ k ∈ rowCells g c.nntcell R, k < H.size := fun k hk => by
      rw [hH]; exact rowCells_lt hgood hVD k hk
    obtain ⟨hLm, -, hLn⟩ := list_bound g c.nntcell hHz R hRb
    obtain ⟨hHs, hHb, -⟩ := hit_fold g c.nntcell R H
    rw [hH] at hLm hLn
    refine wp_hits (lab := lab) hf1 hgood hw2 hW2 (temps_gss _ _ _) rfl hVD hDn hH hHz
      (by rw [temps_gso _ _ (by decide), temps_gss]) hw3 hW3 ?_
    intro le2 m2 W3a hw3a hW3a hSta hhc2 hkp2 hu2 hout2 hk2 hg2 ho2
    have hf2 := (hf1.unch hu2).temps (le' := le2) fun x hx => ho2 x (cargs_not_local x hx)
    -- `cnt = 0;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    have hL1 := hitL_fst g c.nntcell R (H, [])
    apply wp_seq; simp only [seqPost, Post.after]
    refine wp_list (lab := lab) (hf2.temps fun z hz => temps_gso _ _ (by
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hgood
      (hw1.unch hu2 (hwd 0 2 (by decide))) hW1 hLm hLn
      (by rw [temps_gso _ _ (by decide)]; exact hhc2) (temps_gss _ _ _)
      (by rw [hL1, hHs, hH])
      (fun k => by
        rw [hL1]; have h1 := hHb k; rw [hHz k, List.length_range'] at h1
        exact Nat.le_trans h1 (by omega))
      hw3a hW3a hSta ?_
    intro le3 m3 W3b hw3b hW3b hcnt3 hkp3 hu3 hout3 hk3 hg3 _
    wp_step; wp_step
    apply wp_return_some_eval
    simp only [Exec.evalExpr, hcnt3, typeof, cop, sparse.fn.«nausparse:bestcell_sg_count».fn_return_eq, Isautom.free_empty]
    exact ⟨by simp, rfl, W3b, hw3b, hW3b, hkp2.trans hkp3, hu2.trans hu3, hout2.trans hout3,
      hk2.trans hk3, fun z hz => hg3 _ (hg2 _ hz)⟩

/-! ## The call in `bestcell_sg` -/

theorem type_count : type_of_fundef (.Internal FC) = countTy := rfl

section
variable {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {bv : block} {vo : ptrofs}
  {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {bl : block} {lofs : ptrofs}
  {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level : Nat}
  {w : Fin 4 → block} {o1b : ptrofs}

/-- `COUNT[i] = bestcell_sg_count(e,vi,di,n,NNTCELL,HITS,stack,SIZE);` -/
theorem wp_countCall {Q : Logic.Post} {c : Cells} {W1 W2 W3 W4 : Nat → val} {H : Array Nat}
    {VI D I : Nat}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hvi : PTree.get id.vi le = some (.Vlong (lr VI))) (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hVD : VI + D ≤ G.neighbors.size) (hDn : D ≤ n)
    (hH : H.size = c.starts.size) (hHz : ∀ k : Nat, H[k]! = 0)
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hW3 : ∀ k < c.starts.size, W3 k = .Vint (ir (H[k]! : Int)))
    (hw4 : ArrayAt m .Mint32 (w 3) 0 W4 n)
    (hi : PTree.get id.i le = some (.Vint (ir (I : Int)))) (hI : I < c.starts.size)
    (hQ : ∀ le' m' W3' W4', ArrayAt m' .Mint32 (w 2) 0 W3' n → ArrayAt m' .Mint32 (w 3) 0 W4' n →
      (∀ k < c.starts.size, W3' k = .Vint (ir
        (((rowHits G c H VI D).2.foldl (listStep c.sizes) ((rowHits G c H VI D).1, 0)).1[k]! : Int))) →
      W4' I = .Vint (ir (((rowHits G c H VI D).2.foldl (listStep c.sizes)
        ((rowHits G c H VI D).1, 0)).2 : Int)) →
      (∀ k, k ≠ I → W4' k = W4 k) → Kept W3 W3' n →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) → HOut m m' (w 2) n → Keep m m' (w 2) →
      Keep m m' (w 3) → IKeeps m m' w → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, x ≠ id.tc → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F countCall Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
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
  have hf := (h.unch (m' := m') (hu.mono fun _ hz => ⟨2, hz⟩)).temps (le' := PTree.set id.tc
    (.Vint (ir (((rowHits G c H VI D).2.foldl (listStep c.sizes) ((rowHits G c H VI D).1, 0)).2 : Int)))
    le) fun x hx => temps_gso _ _ (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hw4' := hw4.unch hu (h.wdist 3 2 (by decide))
  refine wp_idx_store_at (pe := .Evar id.work4 (tptr tint)) (ofs := Ptrofs.zero) hw4' (by omega)
    (eval_gvar (k := 3) find_work4 (hf.wptr 3)) rfl rfl rfl (tv id.i) I (by omega)
    (Int.le_refl _) (Int.le_refl _)
    (by simp only [Exec.evalExpr]; rw [temps_gso _ _ (by decide)]; exact hi) rfl (tv id.tc) tint rfl
    _ _ (by simp only [Exec.evalExpr]; rw [temps_gss]) rfl rfl ?_
  intro m2 hw4a hout2 hu2 hk2 hg2
  refine hQ _ m2 W3' _ (hw3'.unch hu2 (h.wdist 2 3 (by decide))) hw4a hW3' (upd_same _ _ _)
    (fun k hk' => upd_ne _ _ hk') hkp ((hu.mono fun _ hz => .inl hz).trans (hu2.mono fun _ hz => .inr hz))
    (hout.trans (Outside.of_unch hu2 (h.wdist 2 3 (by decide)) _ _))
    (hk.trans (Keep.unch hu2 (h.wdist 2 3 (by decide))))
    ((Keep.unch hu (h.wdist 3 2 (by decide))).trans hk2)
    ((h.ikeeps2 hu).trans (hf.ikeeps 3 hu2 (IKeep.store rfl hw4a (by omega) hout2)))
    (fun z hz => hg2 _ (hg _ hz))
    fun x hx => temps_gso _ _ hx

/-! ## The loop over the cells -/

/-- The temporaries the loop over the cells sets. -/
def JLocal (x : ident) : Prop := x = id.i ∨ x = id.vi ∨ x = id.di ∨ x = id.tc

instance (x : ident) : Decidable (JLocal x) := by unfold JLocal; infer_instance

theorem args_not_j : ∀ x, Args x → ¬ JLocal x := by
  intro x hx hs
  rcases hs with rfl | rfl | rfl | rfl <;> revert hx <;> decide

/-- `for (i = 0; i < nnt; ++i) { vi = v[lab[START[i]]]; di = d[lab[START[i]]]; COUNT[i] = … }` -/
theorem wp_joins {Q : Logic.Post} {c : Cells} {W1 W2 W3 W4 : Nat → val}
    (h : Frame m le G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b)
    (hgood : Good n lab c)
    (hw1 : ArrayAt m .Mint32 (w 0) 0 W1 n)
    (hW1 : ∀ k < c.starts.size, W1 k = .Vint (ir (c.starts[k]! : Int)) ∧
      W1 (n / 2 + k) = .Vint (ir (c.sizes[k]! : Int)))
    (hw2 : ArrayAt m .Mint32 (w 1) 0 W2 n) (hW2 : ∀ v < n, W2 v = .Vint (ir (c.nntcell[v]! : Int)))
    (hw3 : ArrayAt m .Mint32 (w 2) 0 W3 n) (hw4 : ArrayAt m .Mint32 (w 3) 0 W4 n)
    (hz : ∀ k < c.starts.size, W3 k = .Vint (ir 0) ∧ W4 k = .Vint (ir 0))
    (hK : PTree.get id.nnt le = some (.Vint (ir (c.starts.size : Int))))
    (hQ : ∀ le' m' W4', ArrayAt m' .Mint32 (w 3) 0 W4' n →
      (∀ k < c.starts.size, W4' k = .Vint (ir (countAt (Graph.ofGraph G) lab c k : Int))) →
      Unch m m' (fun z => z = w 2 ∨ z = w 3) →
      (∃ W3', ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ (∀ k < c.starts.size, W3' k = .Vint (ir 0)) ∧
        Kept W3 W3' n) →
      HOut m m' (w 2) n → Keep m m' (w 2) → Keep m m' (w 3) → IKeeps m m' w →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ JLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F (cloop cellJoins) Q empty_env le m := by
  have hnlt := h.nlt
  have hKn : 2 * c.starts.size ≤ n := by have := hgood.half; have := hgood.fle; omega
  let g := Graph.ofGraph G
  let K := c.starts.size
  let P := fun q => ((List.range q).foldl (pick g lab c) (Array.replicate K 0, 0, 0)).1
  have hP : ∀ q, Zero K (P q) := fun q => zero_pick g lab c _ _ (zero_init K)
  have hn23 : ∀ z, z = w 0 ∨ z = w 1 → ¬ (z = w 2 ∨ z = w 3) := by
    rintro z (rfl | rfl) (e | e)
    · exact h.wdist 0 2 (by decide) e
    · exact h.wdist 0 3 (by decide) e
    · exact h.wdist 1 2 (by decide) e
    · exact h.wdist 1 3 (by decide) e
  have hm23 : ∀ {m' : mem}, Unch m m' (fun z => z = w 2 ∨ z = w 3) → Keep m m' (w 2) →
      Keep m m' (w 3) → Mod m m' w := fun hu hk2 hk3 =>
    ⟨hu.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩), fun k => by
      match k with
      | 0 => exact Keep.unch hu (hn23 _ (.inl rfl))
      | 1 => exact Keep.unch hu (hn23 _ (.inr rfl))
      | 2 => exact hk2
      | 3 => exact hk3⟩
  let A := fun (q : Nat) (le' : temp_env) (m' : mem) => ∃ W3' W4',
    ArrayAt m' .Mint32 (w 2) 0 W3' n ∧ ArrayAt m' .Mint32 (w 3) 0 W4' n ∧
    (∀ k < K, W3' k = .Vint (ir 0)) ∧ Kept W3 W3' n ∧
    (∀ k < q, W4' k = .Vint (ir (countAt g lab c k : Int))) ∧
    (∀ k, q ≤ k → k < K → W4' k = .Vint (ir 0)) ∧ Unch m m' (fun z => z = w 2 ∨ z = w 3) ∧
    HOut m m' (w 2) n ∧
    Keep m m' (w 2) ∧ Keep m m' (w 3) ∧ IKeeps m m' w ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
    ∀ x, ¬ JLocal x → PTree.get x le' = PTree.get x le
  refine wp_forLoop id.i id.nnt _ K (by omega)
    (fun q le' m' => q ≤ K ∧ PTree.get id.i le' = some (.Vint (ir q)) ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A q le' m')
    (fun q le' m' => PTree.get id.i le' = some (.Vint (ir q)) ∧ q < K ∧
      PTree.get id.nnt le' = some (.Vint (ir K)) ∧ A (q + 1) le' m') ?_ ?_ ?_ ?_ ?_
  · rintro q le' m' ⟨hq, hi, hn', -⟩
    exact ⟨hq, hi, hn'⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hK, W3, W4, hw3, hw4,
      fun k hk => (hz k hk).1, Kept.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _),
      fun k _ hk => (hz k hk).2,
      Unch.refl _ _, Outside.refl _ _ _ _, Keep.refl _ _, Keep.refl _ _, IKeeps.refl _ _, fun _ h => h,
      fun x hx => temps_gso _ _ fun e => hx (.inl e)⟩
  · rintro q le' m' hq ⟨-, hi, hn', W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hik, hg, ho⟩
    have hf := (h.unch (hm23 hu hk2 hk3).1).temps (le' := le') fun x hx => ho x (args_not_j x hx)
    have hw1' := hw1.unch hu (hn23 _ (.inl rfl))
    have hw2' := hw2.unch hu (hn23 _ (.inr rfl))
    have hst := hgood.startLt q hq
    obtain ⟨st, hst'⟩ : ∃ st, st = c.starts[q]! := ⟨_, rfl⟩
    rw [← hst'] at hst
    have hu' := h.lsmall st hst
    obtain ⟨u, hu''⟩ : ∃ u, u = lab[st]! := ⟨_, rfl⟩
    rw [← hu''] at hu'
    have eF : ∀ le'', PTree.get id.i le'' = some (.Vint (ir q)) →
        PTree.get id.lab le'' = some (.Vptr bl lofs) →
        Exec.evalExpr sge empty_env le'' m' firstV = some (.Vint (ir (u : Int))) := fun le'' h1 h2 => by
      have e1 := eval_idx (pe := .Evar id.work1 (tptr tint)) (ofs := Ptrofs.zero) (e := empty_env)
        (le := le'') hw1' (by omega) (eval_gvar (k := 0) find_work1 (hf.wptr 0)) rfl rfl rfl (tv id.i) q
        (by omega) h1 rfl
      rw [(hW1 q hq).1, ← hst'] at e1
      have e2 := eval_tidx (e := empty_env) (ty := tint) hf.larr (by omega) h2 rfl rfl _ st hst e1 rfl
      rw [hu''] ; exact e2
    have hlast := offsets_last G (show u + 1 ≤ n by omega)
    have hmono := offsets_le G (show u ≤ u + 1 by omega) (show u + 1 ≤ n by omega)
    have hDn := degree_lt G hu'
    -- `vi = v[lab[START[i]]]; di = d[lab[START[i]]];`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_tidx (e := empty_env) (ty := tulong) hf.varr (by omega) hf.hv rfl rfl _ u hu' (eF le' hi hf.hlab) rfl]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_tidx (e := empty_env) (ty := tint) hf.darr (by omega)
      (by rw [temps_gso _ _ (by decide)]; exact hf.hd) rfl rfl _ u hu'
      (eF _ (by rw [temps_gso _ _ (by decide)]; exact hi) (by rw [temps_gso _ _ (by decide)]; exact hf.hlab))
      rfl]
    let le2 := PTree.set id.di (dVals G u) (PTree.set id.vi (vVals G u) le')
    show Wp xi sge F _ _ empty_env le2 m'
    have ho2 : ∀ x, ¬ JLocal x → PTree.get x le2 = PTree.get x le := fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (fun e => hx (by rw [e]; decide)), temps_gso _ _ (fun e => hx (by rw [e]; decide)),
        ho x hx]
    have hf2 := hf.temps (le' := le2) fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hvi2 : PTree.get id.vi le2 = some (.Vlong (lr ((g.offsets[u]! : Nat) : Int))) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gss]; rfl
    have hdi2 : PTree.get id.di le2 = some (.Vint (ir ((g.degree u : Nat) : Int))) := by
      simp only [le2]; rw [temps_gss]; rfl
    have hi2 : PTree.get id.i le2 = some (.Vint (ir q)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
      exact hi
    have hn2 : PTree.get id.nnt le2 = some (.Vint (ir K)) := by
      simp only [le2]; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]
      exact hn'
    have hVD : g.offsets[u]! + g.degree u ≤ G.neighbors.size := by
      show (Graph.ofGraph G).offsets[u]! + ((Graph.ofGraph G).offsets[u + 1]! -
        (Graph.ofGraph G).offsets[u]!) ≤ G.neighbors.size
      omega
    have hDn' : g.degree u ≤ n := hDn
    obtain ⟨hPs, hPz⟩ := hP q
    let R := List.range' g.offsets[u]! (g.degree u)
    have hRb : ∀ k ∈ rowCells g c.nntcell R, k < (P q).size := fun k hk => by
      rw [hPs]; exact rowCells_lt hgood hVD k hk
    obtain ⟨hL1, -, hL3⟩ := list_joins g c.nntcell c.sizes hPz R hRb
    refine wp_countCall (H := P q) (I := q) hf2 hgood hw1' (fun k hk => (hW1 k hk).2) hw2' hW2 hvi2 hdi2
      hVD hDn hPs hPz hw3' (fun k hk => by rw [hz3 k hk, hPz k]; rfl) hw4' hi2 hq ?_
    intro le4 m4 W3b W4b hw3b hw4b hW3b hW4b hW4o hkp4 hu4 hout4 hk43 hk44 hik4 hg4 ho4
    rw [hL3] at hW3b hW4b
    have hJ := joins_zero g c.nntcell c.sizes (h := P q) hPz u
    have eJ : joins g c.nntcell c.sizes (P q) u = R.foldl (countStep g c.nntcell c.sizes)
        (R.foldl (hitStep g c.nntcell) (P q), 0) := rfl
    have eC : countAt g lab c q = (joins g c.nntcell c.sizes (P q) u).2 := by
      rw [hu'', hst']; rfl
    rw [eJ] at hJ
    refine ⟨by simp, by rw [ho4 _ (by decide)]; exact hi2, hq,
      by rw [ho4 _ (by decide)]; exact hn2, W3b, W4b, hw3b, hw4b,
      fun k hk => by rw [hW3b k hk, hJ.2.1 k]; rfl, hkp.trans hkp4, fun k hk => ?_,
      fun k hk1 hk2 => ?_, hu.trans hu4, hout.trans hout4, hk2.trans hk43, hk3.trans hk44,
      hik.trans hik4, fun z hz => hg4 _ (hg _ hz), fun x hx => ?_⟩
    · by_cases hkq : k = q
      · subst hkq; rw [hW4b, eC, eJ]
      · rw [hW4o k hkq]; exact hc4 k (by omega)
    · rw [hW4o k (by omega)]; exact hz4 k (by omega) hk2
    · rw [ho4 x (fun e => hx (.inr (.inr (.inr e)))), ho2 x hx]
  · rintro q le' m' ⟨hi, hq, hn', W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hik, hg, ho⟩
    exact ⟨hi, by omega, temps_gss _ _ _, by rw [temps_gso _ _ (by decide)]; exact hn', W3', W4', hw3',
      hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hik, hg, fun x hx => by
        rw [temps_gso _ _ (fun e => hx (.inl e)), ho x hx]⟩
  · rintro le' m' ⟨-, -, -, W3', W4', hw3', hw4', hz3, hkp, hc4, hz4, hu, hout, hk2, hk3, hik, hg, ho⟩
    exact hQ le' m' W4' hw4' hc4 hu ⟨W3', hw3', hz3, hkp⟩ hout hk2 hk3 hik hg ho

end

end NautyVerified.Proofs.Sparse.Bestcell
