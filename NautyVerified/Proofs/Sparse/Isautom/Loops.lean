import NautyVerified.Proofs.Sparse.Isautom.Syntax
import NautyVerified.Proofs.DoWhile

/-!
# The two neighbour loops of `isautom_sg`

`wp_markLoop`: `do { mark[p[*wp]] = tv; ++wp; } while (--di > 0);`, from
`wp = e + vi`, `di = D > 0`, `mark = vmark1` and `tv = vmark1_val`, marks
exactly the images under `p` of the `D` entries of `e` from `vi`, starting
from marks all below the stamp. `wp_checkLoop`:
`do { if (mark[*wp] != tv) return FALSE; ++wp; } while (--di > 0);`, from
`wp = e + vpi`, returns `FALSE` exactly when one of the `D` entries from
`vpi` is unmarked. `wpOf eo i` is the address of `e[i]`.
-/

namespace NautyVerified.Proofs.Sparse.Isautom

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Proofs NautyVerified.Source
open NautyVerified.Proofs.Sparse

variable {xi : ExternalCalls}

abbrev F := sparse.fn.isautom_sg

theorem cast_l_i (a : Nat) (h : a < 2147483648) :
    Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir a)) = lr a :=
  cast_int_long_ir (a := a) ⟨by omega, by omega⟩

/-- What the neighbour loops read. -/
structure LoopCtx {n : Nat} (m : mem) (le : temp_env) (G : Hex.SparseGraph n) (be : block)
    (eo : ptrofs) (bp : block) (pofs : ptrofs) (perm : Array Nat) (D : Nat) : Prop where
  he : PTree.get id.e le = some (.Vptr be eo)
  hp : PTree.get id.p le = some (.Vptr bp pofs)
  earr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints perm) n
  psmall : ∀ x, x < n → perm[x]! < n
  n31 : n < 2147483648
  D31 : D < 2147483648

/-- The temporaries the neighbour loops change. -/
def LoopLocal (x : ident) : Prop := x = id.wp ∨ x = id.di ∨ x = id.t3 ∨ x = id.t4

instance (x : ident) : Decidable (LoopLocal x) := by unfold LoopLocal; infer_instance

theorem LoopCtx.temps {n : Nat} {m : mem} {le le' : temp_env} {G : Hex.SparseGraph n} {be : block}
    {eo : ptrofs} {bp : block} {pofs : ptrofs} {perm : Array Nat} {D : Nat}
    (h : LoopCtx m le G be eo bp pofs perm D)
    (hle : ∀ x, ¬ LoopLocal x → PTree.get x le' = PTree.get x le) :
    LoopCtx m le' G be eo bp pofs perm D :=
  { h with
    he := by rw [hle _ (by decide)]; exact h.he
    hp := by rw [hle _ (by decide)]; exact h.hp }

theorem LoopCtx.mem {n : Nat} {m m' : mem} {le : temp_env} {G : Hex.SparseGraph n} {be : block}
    {eo : ptrofs} {bp : block} {pofs : ptrofs} {perm : Array Nat} {D : Nat}
    (h : LoopCtx m le G be eo bp pofs perm D) {S : block → Prop} (hu : Unch m m' S)
    (hbe : ¬ S be) (hbp : ¬ S bp) : LoopCtx m' le G be eo bp pofs perm D :=
  { h with earr := h.earr.unch hu hbe, parr := h.parr.unch hu hbp }

theorem nde_lt {n : Nat} {m : mem} {G : Hex.SparseGraph n} {be : block} {eo : ptrofs}
    (h : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size) :
    G.neighbors.size < 2 ^ 62 := by
  have hf : intOfZ (Ptrofs.unsigned eo) + 4 * (G.neighbors.size : Int) < 2 ^ 64 := h.fits
  have := h.base_nonneg
  omega

/-- The address of `e[i]`. -/
def wpOf (eo : ptrofs) (i : Nat) : ptrofs := Ptrofs.add eo (Ptrofs.repr (zOfInt (4 * i)))

theorem wp_unsigned (eo : ptrofs) {i : Nat} (h : intOfZ (Ptrofs.unsigned eo) + 4 * i < 2 ^ 64) :
    Ptrofs.unsigned (wpOf eo i) = elemOfs .Mint32 (intOfZ (Ptrofs.unsigned eo)) i := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, elemOfs, intOfZ_zOfInt]
  simp only [wpOf, bvp_add, bvp_repr, intOfZ_zOfInt, BitVec.toNat_add, BitVec.toNat_ofInt]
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

/-- `*wp`, for `wp` inside the neighbour array. -/
theorem eval_wat {n : Nat} {m : mem} {le : temp_env} {G : Hex.SparseGraph n} {be : block}
    {eo : ptrofs} {i : Nat}
    (harr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size)
    (hp : PTree.get id.wp le = some (.Vptr be (wpOf eo i))) (hi : i < G.neighbors.size) :
    Exec.evalExpr sge empty_env le m wat = some (eVals G i) := by
  simp only [Exec.evalExpr, hp, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  rw [load_array harr hi (wp_unsigned eo (by
    have hf := harr.fits
    have : (4 : Int) * i ≤ 4 * G.neighbors.size := by omega
    have hc4 : csize .Mint32 = 4 := by decide
    rw [hc4] at hf
    omega))]

/-- `wp + 1`. -/
theorem eval_wpInc {m : mem} {le : temp_env} {be : block} {eo : ptrofs} {i : Nat}
    (hp : PTree.get id.wp le = some (.Vptr be (wpOf eo i))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (.Etempvar id.wp (tptr tint)) (ci 1 tint) (tptr tint)) =
      some (.Vptr be (wpOf eo (i + 1))) := by
  simp only [Exec.evalExpr, hp, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [wpOf, bvp_add, bvp_mul, bvp_repr, bvp_of_ints, intOfZ_zOfInt, hs,
    toInt_ir (a := 1) ⟨by decide, by decide⟩]
  rw [show (4 * ((i + 1 : Nat) : Int)) = 4 * (i : Int) + 4 * 1 by push_cast; omega,
    BitVec.ofInt_add, BitVec.ofInt_mul 4 1, BitVec.add_assoc]

/-- `e + x`, for `x` an `unsigned long` temporary holding `X`. -/
theorem eval_wpInit {m : mem} {le : temp_env} {be : block} {eo : ptrofs} {x : ident} {X : Nat}
    (he : PTree.get id.e le = some (.Vptr be eo)) (hx : PTree.get x le = some (.Vlong (lr X))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (.Etempvar id.e (tptr tint)) (tl x) (tptr tint)) =
      some (.Vptr be (wpOf eo X)) := by
  simp only [Exec.evalExpr, he, hx, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [wpOf, bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, hs]
  rw [BitVec.ofInt_mul]

theorem eVals_eq {n : Nat} (G : Hex.SparseGraph n) (j : Nat) :
    eVals G j = .Vint (ir ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor j)) := rfl

/-- The mark loop. -/
theorem wp_markLoop {n : Nat} {Q : Post} {le : temp_env} {m : mem} {G : Hex.SparseGraph n}
    {be : block} {eo : ptrofs} {bp : block} {pofs : ptrofs} {perm : Array Nat} {D VI : Nat}
    {cap : Nat} {b : block} {st : Nat} {marks : Nat → Int}
    (hc : LoopCtx m le G be eo bp pofs perm D) (hD0 : 0 < D)
    (hwp : PTree.get id.wp le = some (.Vptr be (wpOf eo VI)))
    (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hmk : PTree.get id.mark le = some (.Vptr b Ptrofs.zero))
    (htv : PTree.get id.tv le = some (.Vint (ir st)))
    (hVD : VI + D ≤ G.neighbors.size) (hM : MarksAt m cap b st marks) (hnc : n ≤ cap)
    (hbelow : ∀ x < cap, marks x < st) (hsep : 0 < cap → b ≠ be ∧ b ≠ bp)
    (hQ : ∀ le' m' marks', MarksAt m' cap b st marks' →
      (∀ x < cap, marks' x = st ↔
        ∃ j < D, perm[(Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (VI + j)]! = x) →
      Unch m m' (fun z => 0 < cap ∧ z = b) → (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      (∀ x, ¬ LoopLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi sge F markLoop Q empty_env le m := by
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  have hn31 := hc.n31
  have hD31 := hc.D31
  have hcap31 := hM.dyn.capLt
  let Hit := fun (k : Nat) (x : Nat) => ∃ j < k, perm[g.neighbor (VI + j)]! = x
  let P := fun (k : Nat) (le' : temp_env) (m' : mem) => ∃ marks',
      MarksAt m' cap b st marks' ∧ (∀ x < cap, marks' x = st ↔ Hit k x) ∧
      Unch m m' (fun z => 0 < cap ∧ z = b) ∧ (∀ z, Mem.valid_block m z → Mem.valid_block m' z) ∧
      PTree.get id.wp le' = some (.Vptr be (wpOf eo (VI + k))) ∧
      ∀ x, ¬ LoopLocal x → PTree.get x le' = PTree.get x le
  refine DoWhile.wp_downLoop P hD0 hD31 (by decide) ?_ ?_ ?_
    ⟨marks, hM, fun x hx =>
      ⟨fun h => absurd h (by have := hbelow x hx; omega), fun ⟨j, hj, _⟩ => absurd hj (by omega)⟩,
      Unch.refl _ _, fun _ h => h, by simpa using hwp, fun _ _ => rfl⟩ hdi
  · rintro k le' m' hkD ⟨marks', hM', hhit, hu, hg, hwp', ho⟩ hdi'
    have hc' := (hc.temps ho).mem hu (fun ⟨h0, h⟩ => (hsep h0).1 h.symm)
      (fun ⟨h0, h⟩ => (hsep h0).2 h.symm)
    have hmk' : PTree.get id.mark le' = some (.Vptr b Ptrofs.zero) := by
      rw [ho _ (by decide)]; exact hmk
    have htv' : PTree.get id.tv le' = some (.Vint (ir st)) := by rw [ho _ (by decide)]; exact htv
    wp_step; wp_step; wp_step
    have hkn : VI + k < G.neighbors.size := by omega
    have hnb := neighbor_lt G hkn
    have hpx := hc.psmall _ hnb
    have hcap0 : 0 < cap := by omega
    have hse := Search.sign_ext16_ir (a := (st : Int)) (by omega) (by have := hM'.val32; omega)
    refine wp_idx_store (chunk := .Mint16signed) (bo := b) (ofs := Ptrofs.zero) hM'.arr hcap31
      (by simp only [Exec.evalExpr]; exact hmk') rfl rfl rfl (iat id.p wat) _ (by omega)
      (eval_idx hc'.parr hn31 (by simp only [Exec.evalExpr]; exact hc'.hp) rfl rfl rfl _ _ hnb
        (eval_wat hc'.earr hwp' hkn) rfl) rfl _ tshort rfl (.Vint (ir st)) (.Vint (ir st))
      (by simp only [Exec.evalExpr]; exact htv') (by rw [Search.cast_ss, hse])
      (by exact congrArg val.Vint hse) ?_
    intro m'' harr'' hu' hk' hg'
    wp_step; wp_step
    apply wp_set_eval
    rw [eval_wpInc hwp']
    let c := perm[g.neighbor (VI + k)]!
    refine ⟨by simp, rfl, ⟨fun x => if x = c then st else marks' x,
      hM'.update hcap0 hu' hk' (harr''.congr fun i _ => ?_) (fun i hi => ?_), fun x hx => ?_,
      hu.trans (hu'.mono fun z hz => ⟨hcap0, hz⟩), fun z h => hg' _ (hg _ h), ?_, ?_⟩, ?_⟩
    · by_cases hic : i = c
      · rw [hic]; exact (upd_same _ _ _).trans (by simp only [markVals, ite_true])
      · rw [upd_ne _ _ hic]; simp [markVals, hic]
    · by_cases hic : i = c
      · simp only [hic, ite_true]; exact ⟨by omega, Int.le_refl _⟩
      · simp only [hic, ite_false]; exact hM'.bounds i hi
    · by_cases hxc : x = c
      · simp only [hxc, ite_true, true_iff]
        exact ⟨k, by omega, rfl⟩
      · simp only [hxc, ite_false]
        rw [hhit x hx]
        constructor
        · rintro ⟨j, hj, he⟩; exact ⟨j, by omega, he⟩
        · rintro ⟨j, hj, he⟩
          refine ⟨j, ?_, he⟩
          rcases Nat.lt_or_ge j k with h | h
          · exact h
          · exact absurd (show j = k by omega ▸ he).symm hxc
    · rw [temps_gss, Nat.add_assoc]
    · intro x hx
      rw [temps_gso _ _ (fun h => hx (by subst h; decide)), ho x hx]
    · rw [temps_gso _ _ (by decide)]; exact hdi'
  · rintro k le' m' v w ⟨marks', hM', hhit, hu, hg, hwp', ho⟩
    refine ⟨marks', hM', hhit, hu, hg, ?_, fun x hx => ?_⟩
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hwp'
    · rw [temps_gso _ _ (fun h => hx (by subst h; decide)),
        temps_gso _ _ (fun h => hx (by subst h; decide)), ho x hx]
  · rintro le' m' ⟨marks', hM', hhit, hu, hg, -, ho⟩
    exact hQ le' m' marks' hM' hhit hu hg ho

theorem free_empty (m : mem) : Mem.free_list m (blocks_of_env sge empty_env) = some m := rfl

/-- The check loop. -/
theorem wp_checkLoop {n : Nat} {Q : Post} {le : temp_env} {m : mem} {G : Hex.SparseGraph n}
    {be : block} {eo : ptrofs} {bp : block} {pofs : ptrofs} {perm : Array Nat} {D VP : Nat}
    {cap : Nat} {b : block} {st : Nat} {marks : Nat → Int}
    (hc : LoopCtx m le G be eo bp pofs perm D) (hD0 : 0 < D)
    (hwp : PTree.get id.wp le = some (.Vptr be (wpOf eo VP)))
    (hdi : PTree.get id.di le = some (.Vint (ir D)))
    (hmk : PTree.get id.mark le = some (.Vptr b Ptrofs.zero))
    (htv : PTree.get id.tv le = some (.Vint (ir st)))
    (hVD : VP + D ≤ G.neighbors.size) (hM : MarksAt m cap b st marks) (hnc : n ≤ cap)
    (hQn : (∀ j < D, marks ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (VP + j)) = st) →
      ∀ le', (∀ x, ¬ LoopLocal x → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m)
    (hQr : (∃ j < D, marks ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).neighbor (VP + j)) ≠ st) →
      Q.ret E0 (.Vint (ir 0)) m) :
    Wp xi sge F checkLoop Q empty_env le m := by
  let g := Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G
  have hn31 := hc.n31
  have hD31 := hc.D31
  have hcap31 := hM.dyn.capLt
  let P := fun (k : Nat) (le' : temp_env) (m' : mem) => m' = m ∧
      (∀ j < k, marks (g.neighbor (VP + j)) = st) ∧
      PTree.get id.wp le' = some (.Vptr be (wpOf eo (VP + k))) ∧
      ∀ x, ¬ LoopLocal x → PTree.get x le' = PTree.get x le
  refine DoWhile.wp_downLoop P hD0 hD31 (by decide) ?_ ?_ ?_
    ⟨rfl, fun j hj => absurd hj (by omega), by simpa using hwp, fun _ _ => rfl⟩ hdi
  · rintro k le' m' hkD ⟨rfl, hok, hwp', ho⟩ hdi'
    have hc' := hc.temps ho
    have hmk' : PTree.get id.mark le' = some (.Vptr b Ptrofs.zero) := by
      rw [ho _ (by decide)]; exact hmk
    have htv' : PTree.get id.tv le' = some (.Vint (ir st)) := by rw [ho _ (by decide)]; exact htv
    wp_step; wp_step; wp_step
    have hkn : VP + k < G.neighbors.size := by omega
    have hnb : g.neighbor (VP + k) < n := neighbor_lt G hkn
    have hcap0 : 0 < cap := by omega
    have hb := hM.bounds _ (show g.neighbor (VP + k) < cap by omega)
    have hst := hM.val32
    have hel := eval_idx (chunk := .Mint16signed) (bo := b) (ofs := Ptrofs.zero)
      (pe := .Etempvar id.mark (tptr tshort)) hM.arr hcap31 hmk' rfl rfl rfl wat (g.neighbor (VP + k)) (by omega)
      (eval_wat hc'.earr hwp' hkn) rfl
    apply wp_if_eval
    rw [Exec.evalExpr, hel, show Exec.evalExpr sge empty_env le' m' (.Etempvar id.tv tshort) = _ from htv']
    simp only [markVals, typeof, cop]
    rw [ir_eq (a := marks (g.neighbor (VP + k))) (b := (st : Int)) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩]
    by_cases hm : marks (g.neighbor (VP + k)) = st
    · rw [show decide (marks (g.neighbor (VP + k)) = st) = true from decide_eq_true hm]
      simp only [Bool.not_true]
      simp (config := {decide := true}) only [cop, ite_false]
      apply wp_skip
      wp_step; wp_step
      apply wp_set_eval
      rw [eval_wpInc hwp']
      refine ⟨by simp, rfl, ⟨rfl, fun j hj' => ?_, ?_, fun x hx => ?_⟩, ?_⟩
      · rcases Nat.lt_or_ge j k with h | h
        · exact hok j h
        · rw [show j = k by omega]; exact hm
      · rw [temps_gss, Nat.add_assoc]
      · rw [temps_gso _ _ (fun h => hx (by subst h; decide)), ho x hx]
      · rw [temps_gso _ _ (by decide)]; exact hdi'
    · rw [show decide (marks (g.neighbor (VP + k)) = st) = false from decide_eq_false hm]
      simp (config := {decide := true}) only [ite_true, cop]
      wp_step; wp_step
      apply wp_return_some_eval
      simp only [Exec.evalExpr, typeof, cop, sparse.fn.isautom_sg.fn_return_eq, free_empty]
      exact hQr ⟨k, hkD, hm⟩
  · rintro k le' m' v w ⟨hm, hok, hwp', ho⟩
    refine ⟨hm, hok, ?_, fun x hx => ?_⟩
    · rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hwp'
    · rw [temps_gso _ _ (fun h => hx (by subst h; decide)),
        temps_gso _ _ (fun h => hx (by subst h; decide)), ho x hx]
  · rintro le' m' ⟨rfl, hok, -, ho⟩
    exact hQn hok le' ho

end NautyVerified.Proofs.Sparse.Isautom
