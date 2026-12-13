import NautyVerified.Proofs.Sparse.Bestcell.Count
import NautyVerified.Proofs.Sparse.Bestcell.Args
import NautyVerified.Proofs.Sparse.Sort.Pivot
import NautyVerified.Spec.Processnode

/-!
# `bestcell_sg_core` meets its specification

`coreSpec`: called on `&nv_bcsg_arg` with the struct holding `v`, `d`, `e` (with `elen`
entries), `lab`, `ptn`, the arrays `work1` to `work4` (`n` ints each), `level` and `n`
(`bcsgFields`), `bestcell_sg_core` returns HexGraphIso's `Sparse.bestcell (ofGraph G) lab ptn
level` as a `long` and changes only the four arrays (`CorePost`), keeping them `int` and `HITS`
(`work3`) natural below `2^31`. `bestcellSgCore_satisfies` proves it for the C function: its
eleven loads (`wp_coreLoads`) set up `Frame`, then the scan runs as `bestcell_sg`'s body did.

`CorePre` also records what the footprint form of the call will read: every region holds
`int`s (`eint`, `wA`), and `e` has `elen ≥ 1` entries (`nv_sg_e0` for a graph without edges).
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

set_option linter.unusedSimpArgs false

local notation "NB" => Refine.Block.nvBcsgArg

/-- What `bestcell_sg` stores in `nv_bcsg_arg`, the last first (`elen` and `e` after the
`nv_sg_e0` fix). -/
def bcsgFields (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (elen : Nat) (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : List (Nat × memory_chunk × val) :=
  [(72, .Mint64, .Vlong (lr elen)),
   (16, .Mint64, .Vptr be eo),
   (84, .Mint32, .Vint (ir n)),
   (80, .Mint32, .Vint (ir level)),
   (64, .Mint64, .Vptr (w 3) Ptrofs.zero),
   (56, .Mint64, .Vptr (w 2) Ptrofs.zero),
   (48, .Mint64, .Vptr (w 1) Ptrofs.zero),
   (40, .Mint64, .Vptr (w 0) Ptrofs.zero),
   (32, .Mint64, .Vptr bp pofs),
   (24, .Mint64, .Vptr bl lofs),
   (8, .Mint64, .Vptr bd dofs),
   (0, .Mint64, .Vptr bv vo)]

/-- What `bestcell_sg_core` needs of the memory the struct points into. -/
structure CorePre {n : Nat} (m : mem) (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs)
    (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) : Prop where
  varr : ArrayAt m .Mint64 bv (intOfZ (Ptrofs.unsigned vo)) (vVals G) n
  darr : ArrayAt m .Mint32 bd (intOfZ (Ptrofs.unsigned dofs)) (dVals G) n
  earr : ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (eVals G) G.neighbors.size
  eint : ∃ ev : Nat → Lib.Integers.int,
    ArrayAt m .Mint32 be (intOfZ (Ptrofs.unsigned eo)) (fun j => .Vint (ev j)) elen
  elenEq : elen = if G.neighbors.size = 0 then 1 else G.neighbors.size
  larr : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n
  lsmall : ∀ j < n, lab[j]! < n
  lonto : ∀ p < n, ∃ j < n, lab[j]! = p
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  psize : ptn.size = n
  psmall : ∀ x < n, ptn[x]! < 2147483648
  plast : ptn[n - 1]! ≤ level
  levlt : level < 2147483648
  wA : ∀ k, ∃ W : Nat → Lib.Integers.int, ArrayAt m .Mint32 (w k) 0 (fun i => .Vint (W i)) n
  wdist : ∀ k k', k ≠ k' → w k ≠ w k'
  wapart : ∀ k, ∀ z ∈ [bv, bd, be, bl, bp], w k ≠ z
  n0 : 0 < n
  nlt : n < 1073741824

/-- What `bestcell_sg_core` leaves: only the four arrays changed, each keeping its header; those
that held `int`s still do, and `HITS` holding naturals below `2^31` still does. -/
def CorePost (m m' : mem) (w : Fin 4 → block) (n : Nat) : Prop :=
  Mod m m' w ∧ IKeeps m m' w ∧ (∀ c, n ≤ c → HitsOk m c (w 2) → HitsOk m' c (w 2)) ∧
    (∀ z, Mem.valid_block m z → Mem.valid_block m' z)

/-- `bestcell_sg_core`'s specification. -/
def coreSpec {n : Nat} (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs) (bd : block)
    (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block) (lofs : ptrofs)
    (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) : FunSpec where
  pre args m := args = [.Vptr NB Ptrofs.zero] ∧
    BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w) ∧
    CorePre m G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level : Int)) ∧
    Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level ≤ n ∧ CorePost m m' w n

/-! ## The loads -/

variable {xi : ExternalCalls}

/-- `a->f`, for `a` pointing at `nv_bcsg_arg`. -/
theorem eval_afld {le : temp_env} {m : mem} {fld : ident} {t : type} {o : Nat}
    {c : memory_chunk} {v : val}
    (ha : PTree.get id.a le = some (.Vptr NB Ptrofs.zero))
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m NB (zOfInt o) = some v) :
    Exec.evalExpr sge empty_env le m (afld fld t) = some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode bcsgTy = .By_copy from rfl, typeof,
    show Exec.lvalOfField sge bcsgTy fld (.Vptr NB Ptrofs.zero) = _ from hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

/-- One load `x = a->f;`. -/
theorem wp_load1 {Q : Logic.Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {o : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get id.a le = some (.Vptr NB Ptrofs.zero))
    (hl : BFieldOfs fld o) (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m NB (zOfInt o) = some v)
    (hQ : Wp xi sge F rest Q empty_env (PTree.set x v le) m) :
    Wp xi sge F (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afld ha hl ho hmode hv]
  simp only [seqPost, Logic.Post.after, E0_append]
  exact hQ

/-- `bestcell_sg_core`'s temporaries on entry. -/
def coreEntry : temp_env :=
  PTree.set id.a (.Vptr NB Ptrofs.zero) (create_undef_temps F.fn_temps)

/-- `bestcell_sg_core`'s temporaries after the loads. -/
def coreLoaded (bv : block) (vo : ptrofs) (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs)
    (bl : block) (lofs : ptrofs) (bp : block) (pofs : ptrofs) (level n : Nat)
    (w : Fin 4 → block) : temp_env :=
  PTree.set id.n (.Vint (ir n))
  (PTree.set id.level (.Vint (ir level))
  (PTree.set id.work4 (.Vptr (w 3) Ptrofs.zero)
  (PTree.set id.work3 (.Vptr (w 2) Ptrofs.zero)
  (PTree.set id.work2 (.Vptr (w 1) Ptrofs.zero)
  (PTree.set id.work1 (.Vptr (w 0) Ptrofs.zero)
  (PTree.set id.ptn (.Vptr bp pofs)
  (PTree.set id.lab (.Vptr bl lofs)
  (PTree.set id.e (.Vptr be eo)
  (PTree.set id.d (.Vptr bd dofs)
  (PTree.set id.v (.Vptr bv vo) coreEntry))))))))))

/-- The eleven loads: the temporaries then hold the fields `bestcell_sg` stored. -/
theorem wp_coreLoads {Q : Logic.Post} {m : mem} {rest : statement} {bv : block} {vo : ptrofs}
    {bd : block} {dofs : ptrofs} {be : block} {eo : ptrofs} {elen : Nat} {bl : block}
    {lofs : ptrofs} {bp : block} {pofs : ptrofs} {level n : Nat} {w : Fin 4 → block}
    (hf : BFieldsAt m (bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w))
    (hQ : Wp xi sge F rest Q empty_env (coreLoaded bv vo bd dofs be eo bl lofs bp pofs level n w) m) :
    Wp xi sge F (coreLoads rest) Q empty_env coreEntry m := by
  have g : ∀ o c v, (o, c, v) ∈ bcsgFields bv vo bd dofs be eo elen bl lofs bp pofs level n w →
      Mem.load c m NB (zOfInt o) = some v := fun o c v h => hf _ h
  refine wp_load1 rfl field_v (by decide) (by rfl)
    (g 0 .Mint64 (.Vptr bv vo) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_d (by decide) (by rfl)
    (g 8 .Mint64 (.Vptr bd dofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_e (by decide) (by rfl)
    (g 16 .Mint64 (.Vptr be eo) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_lab (by decide) (by rfl)
    (g 24 .Mint64 (.Vptr bl lofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_ptn (by decide) (by rfl)
    (g 32 .Mint64 (.Vptr bp pofs) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w1 (by decide) (by rfl)
    (g 40 .Mint64 (.Vptr (w 0) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w2 (by decide) (by rfl)
    (g 48 .Mint64 (.Vptr (w 1) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w3 (by decide) (by rfl)
    (g 56 .Mint64 (.Vptr (w 2) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_w4 (by decide) (by rfl)
    (g 64 .Mint64 (.Vptr (w 3) Ptrofs.zero) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_level (by decide) (by rfl)
    (g 80 .Mint32 (.Vint (ir level)) (by simp [bcsgFields])) ?_
  refine wp_load1 rfl field_n (by decide) (by rfl)
    (g 84 .Mint32 (.Vint (ir n)) (by simp [bcsgFields])) ?_
  exact hQ

/-! ## The function -/

theorem bestcellSgCore_satisfies {n : Nat} (G : Hex.SparseGraph n) (bv : block) (vo : ptrofs)
    (bd : block) (dofs : ptrofs) (be : block) (eo : ptrofs) (elen : Nat) (bl : block)
    (lofs : ptrofs) (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level : Nat)
    (w : Fin 4 → block) :
    Satisfies xi sge (.Internal F)
      (coreSpec G bv vo bd dofs be eo elen bl lofs lab bp pofs ptn level w) := by
  -- `bestcell_sg_core`'s parameter is named as the recorded functions' are; it is none of them
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = coreEntry ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl <;>
        exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, coreEntry, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [sparse.fn.bestcell_sg_core.fn_body_eq, coreBody_eq]
    simp only [coreBody]
    refine wp_coreLoads hfl ?_
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    let E := coreLoaded bv vo bd dofs be eo bl lofs bp pofs level n w
    have hn0' : PTree.get id.n E = some (.Vint (ir n)) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gss]
    show Wp xi sge F coreScan _ empty_env E m
    simp only [coreScan]
    -- `work1b = work1 + n/2;`
    have ediv : ∀ le', PTree.get id.n le' = some (.Vint (ir n)) →
        Exec.evalExpr sge empty_env le' m (.Ebinop .Odiv (tv id.n) (ci 2 tint) tint) =
        some (.Vint (ir ((n / 2 : Nat) : Int))) := by
      intro le' hn'
      simp only [Exec.evalExpr, hn', typeof, cop]
      have e1 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.zero = false :=
        by decide
      have e2 : Lib.Integers.Int.eq (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int.mone = false :=
        by decide
      rw [e1, e2, Bool.and_false, Bool.or_false]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg (fun z => some (val.Vint z)) (Sort.ir_divs (a := n) (b := 2) (by omega) (by decide)
        (by decide))
    have hE1 : PTree.get id.work1 E = some (.Vptr (w 0) Ptrofs.zero) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
    have hE3 : PTree.get id.work3 E = some (.Vptr (w 2) Ptrofs.zero) := by
      simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, eval_wt hE1, ediv E hn0']
    simp only [typeof, cop]
    obtain ⟨o1b, ho1b⟩ : ∃ o, o = Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr
        (Cfrontend.Ctypes.sizeof sge.genv_cenv tint)) (Ptrofs.of_ints (ir ((n / 2 : Nat) : Int)))) :=
      ⟨_, rfl⟩
    rw [← ho1b]
    have ho1b' : intOfZ (Ptrofs.unsigned o1b) = 0 + csize .Mint32 * ((n / 2 : Nat) : Int) := by
      rw [ho1b, addr_elem Ptrofs.zero (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) .Mint32 rfl
        (base := 0) rfl (i := n / 2) (by omega) (by simp only [show csize .Mint32 = 4 from rfl]; omega), intOfZ_zOfInt]
    -- `stack = work3 + n/2;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, eval_wt (by rw [temps_gso _ _ (by decide)]; exact hE3),
      ediv _ (by rw [temps_gso _ _ (by decide)]; exact hn0')]
    simp only [typeof, cop]
    rw [← ho1b]
    -- `i = nnt = 0;`
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.t0 ≠ id.nnt by decide), temps_gss, E0_append]
    let le5 := PTree.set id.i (.Vint (ir 0)) (PTree.set id.nnt (.Vint (ir 0))
      (PTree.set id.t0 (.Vint (ir 0)) (PTree.set id.stack (.Vptr (w 2) o1b)
        (PTree.set id.work1b (.Vptr (w 0) o1b) E))))
    show Wp xi sge F _ _ empty_env le5 m
    have g5 : ∀ x, Args x → x ≠ id.work1b → x ≠ id.stack → PTree.get x le5 = PTree.get x E := by
      intro x hx hw hs
      have h1 : x ≠ id.i ∧ x ≠ id.nnt ∧ x ≠ id.t0 := by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hw | exact absurd rfl hs | decide
      obtain ⟨a1, a2, a3⟩ := h1
      simp only [le5]
      rw [temps_gso _ _ a1, temps_gso _ _ a2, temps_gso _ _ a3, temps_gso _ _ hs, temps_gso _ _ hw]
    have hF : Frame m le5 G bv vo bd dofs be eo bl lofs lab bp pofs ptn level w o1b :=
      { hlab := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hptn := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hlev := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hn := by rw [g5 _ (by decide) (by decide) (by decide)]; exact hn0'
        hv := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        hd := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        he := by
          rw [g5 _ (by decide) (by decide) (by decide)]
          simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]
        h1b := by
          simp only [le5]
          rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide),
            temps_gso _ _ (by decide), temps_gss]
        o1b := ho1b'
        hst := by
          simp only [le5]
          rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gso _ _ (by decide), temps_gss]
        varr := hpre.varr
        darr := hpre.darr
        earr := hpre.earr
        larr := hpre.larr
        lsmall := hpre.lsmall
        linj := Spec.surj_inj (f := fun j => lab[j]!) hpre.lsmall fun v hv => by
          obtain ⟨j, hj, he⟩ := hpre.lonto v hv
          exact ⟨j, hj, he⟩
        lonto := hpre.lonto
        parr := hpre.parr
        psize := hpre.psize
        psmall := hpre.psmall
        plast := hpre.plast
        levlt := hpre.levlt
        hw := fun k => by
          match k with
          | 0 => rw [g5 _ (by decide) (by decide) (by decide)]; exact hE1
          | 1 => rw [g5 _ (by decide) (by decide) (by decide)]
                 simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]; rfl
          | 2 => rw [g5 _ (by decide) (by decide) (by decide)]; exact hE3
          | 3 => rw [g5 _ (by decide) (by decide) (by decide)]
                 simp (config := {decide := true}) only [E, coreLoaded, temps_gso, temps_gss]; rfl
        wdist := hpre.wdist
        wapart := hpre.wapart
        n0 := hn0
        nlt := hnlt }
    obtain ⟨W1, hw1⟩ := hpre.wA 0
    obtain ⟨W2, hw2⟩ := hpre.wA 1
    -- the cell scan
    wp_step
    refine wp_cellLoop hF hw1 hw2 (temps_gss _ _ _)
      (by simp only [le5]; rw [temps_gso _ _ (by decide), temps_gss]) ?_
    intro le6 m6 W1' W2' hw1' hw2' hS1 hW2' hnnt6 hgood hmod6 h016 hg6 ho6 hik6
    have hH6 : ∀ c, HitsOk m c (w 2) → HitsOk m6 c (w 2) := fun c hH =>
      hH.unch h016 (by rintro (e | e); exact hF.wdist 2 0 (by decide) e; exact hF.wdist 2 1 (by decide) e)
    have hF6 := (hF.unch hmod6.1).temps (le' := le6) fun x hx => ho6 x (args_not_scan x hx)
    have hgK := hgood.half
    have hfK := hgood.fle
    dsimp only
    -- `if (nnt == 0) return n;`
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hnnt6, typeof, cop]
    rw [ir_eq (a := ((cells n lab ptn level).starts.size : Int)) (b := 0)
      ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hK0 : (cells n lab ptn level).starts.size = 0
    · rw [ite_eq_left (by simp [hK0])]
      wp_step; wp_step
      apply wp_return_some_eval
      simp only [Exec.evalExpr, hF6.hn, typeof, cop, sparse.fn.bestcell_sg_core.fn_return_eq,
        Isautom.free_empty]
      have hb : Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level = n := by
        rw [bestcell_eq, ite_eq_left (by simp [Array.isEmpty, hK0])]
      refine ⟨rfl, ?_, Nat.le_of_eq hb, hmod6, hik6, fun c _ hH => hH6 c hH, hg6⟩
      rw [hb, cast_int_long_ir ⟨by omega, by omega⟩]
    rw [ite_eq_right (by simpa using hK0)]
    apply wp_skip
    -- `HITS[i] = COUNT[i] = 0;`
    obtain ⟨W3a, hw3a⟩ := hpre.wA 2
    obtain ⟨W4a, hw4a⟩ := hpre.wA 3
    replace hw3a := hw3a.unch h016
      (by rintro (e | e); exact hF.wdist 2 0 (by decide) e; exact hF.wdist 2 1 (by decide) e)
    replace hw4a := hw4a.unch h016
      (by rintro (e | e); exact hF.wdist 3 0 (by decide) e; exact hF.wdist 3 1 (by decide) e)
    wp_step
    refine wp_zero hF6 hw3a hw4a hnnt6 (by omega) ?_
    intro le7 m7 W3z W4z hw3z hw4z hz hu7 hout7 hk72 hk73 hik7 hg7 ho7
    have hF7 := (hF6.unch (hu7.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps
      (le' := le7) fun x hx => ho7 x
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hmod7 := hF6.mod23 hu7 hk72 hk73
    have hnnt7 : PTree.get id.nnt le7 =
        some (.Vint (ir ((cells n lab ptn level).starts.size : Int))) := by
      rw [ho7 _ (by decide) (by decide)]; exact hnnt6
    -- `j = 0; maxcnt = -1;`
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    rw [cast_int_long_ir (a := 0) ⟨by decide, by decide⟩]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop, ir_neg, E0_append]
    let le7' := PTree.set id.maxcnt (.Vint (ir (-1))) (PTree.set id.j (.Vlong (lr 0)) le7)
    show Wp xi sge F _ _ empty_env le7' m7
    have hF7' := hF7.temps (le' := le7') fun x hx => by
      simp only [le7']
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- the pruned loop over the cells
    wp_step
    refine wp_prune hF7' hgood (hw1'.unch hu7 (hF6.not23 0 (.inl rfl))) hS1
      (hw2'.unch hu7 (hF6.not23 1 (.inr rfl))) hW2' hw3z (fun k hk => (hz k hk).1)
      (by simp only [le7']; rw [temps_gso _ _ (by decide), temps_gso _ _ (by decide)]; exact hnnt7)
      (by simp only [le7']; rw [temps_gso _ _ (by decide), temps_gss]) (temps_gss _ _ _) ?_
    intro le8 m8 hj8 hu8 ⟨W3f, hw3f, hz3f, hkf⟩ hout8 hk82 hk83 hik8 hg8 ho8
    have hH8 : ∀ c, n ≤ c → HitsOk m c (w 2) → HitsOk m8 c (w 2) := fun c hC2 hH => by
      obtain ⟨T, hT, ha⟩ := hH6 c hH
      -- in `m7`, `HITS` past the cells still holds `T`
      have hO7 : Outside m6 m7 (w 2) (0 + csize .Mint32 * ((0 : Nat) : Int))
          (0 + csize .Mint32 * (((0 + (cells n lab ptn level).starts.size : Nat)) : Int)) := by
        have h7 : Outside m6 m7 (w 2) 0
            (0 + csize .Mint32 * ((cells n lab ptn level).starts.size : Int)) := hout7
        simpa using h7
      have ha7 := ha.outside 0 _ (hw3z.slice 0 (cells n lab ptn level).starts.size
        (by omega)) hO7
      have hN7 : ∀ i < n, Nat31 (W3z i) := fun i hi => by
        by_cases hik : i < (cells n lab ptn level).starts.size
        · exact ⟨0, by decide, (hz i hik).1⟩
        · have e := (hw3z.load i hi).symm.trans (ha7.load i (by omega))
          simp only [Nat.zero_le, true_and, Nat.zero_add, hik, ite_false] at e
          exact ⟨T i, hT i, Option.some.inj e⟩
      have hN8 : ∀ i < n, Nat31 (W3f i) := fun i hi => by
        rcases hkf i hi with e | e
        · rw [e]; exact hN7 i hi
        · exact e
      have ho : Outside m6 m8 (w 2) (0 + csize .Mint32 * ((0 : Nat) : Int))
          (0 + csize .Mint32 * (((0 + n : Nat)) : Int)) := by
        have := (outside_mono hout7 (Int.le_refl _) (show (0 : Int) + csize .Mint32 *
          ((cells n lab ptn level).starts.size : Int) ≤ 0 + csize .Mint32 * (n : Int) by
            simp only [show csize .Mint32 = 4 from rfl]; omega)).trans hout8
        simpa using this
      have hf := ha.outside 0 _ (hw3f.slice 0 n (by omega)) ho
      refine ⟨fun i => if hi : i < n then Classical.choose (hN8 i hi) else T i, fun i => ?_,
        hf.congr fun i _ => ?_⟩
      · by_cases hi : i < n
        · simp only [dite_eq_left hi]; exact (Classical.choose_spec (hN8 i hi)).1
        · simp only [dite_eq_right hi]; exact hT i
      · by_cases hi : i < n
        · simp only [Nat.zero_le, true_and, Nat.zero_add, hi, ite_true, Nat.sub_zero, dite_eq_left hi]
          exact (Classical.choose_spec (hN8 i hi)).2
        · simp only [Nat.zero_le, true_and, Nat.zero_add, hi, ite_false, dite_false]
    have hF8 := (hF7'.unch (hu8.mono fun _ hz => hz.elim (fun e => ⟨2, e⟩) (fun e => ⟨3, e⟩))).temps
      (le' := le8) fun x hx => ho8 x (args_not_p x hx)
    have hmod8 := hF7'.mod23 hu8 hk82 hk83
    have hw1c := (hw1'.unch hu7 (hF6.not23 0 (.inl rfl))).unch hu8 (hF7.not23 0 (.inl rfl))
    let K := (cells n lab ptn level).starts.size
    let cnt := countAt (Graph.ofGraph G) lab (cells n lab ptn level)
    have hb1 : (bestAt cnt K).1 < (cells n lab ptn level).starts.size := by
      rcases bestAt_bound cnt K with ⟨h0, -⟩ | ⟨-, h1, -⟩
      · exact absurd h0 hK0
      · exact h1
    -- `return START[j];`
    wp_step; wp_step
    apply wp_return_some_eval
    rw [Exec.evalExpr, eval_idx_l (pe := .Etempvar id.work1 (tptr tint)) (ofs := Ptrofs.zero)
      (e := empty_env) hw1c (by omega) (eval_wt hF8.t1) rfl rfl rfl (tl id.j) (bestAt cnt K).1
      (by omega) hj8 rfl, (hS1 (bestAt cnt K).1 hb1).1]
    simp only [typeof, cop, sparse.fn.bestcell_sg_core.fn_return_eq, Isautom.free_empty]
    have hst := hgood.startLt (bestAt cnt K).1 hb1
    have hb : Hex.GraphIso.Nauty.Sparse.bestcell (Graph.ofGraph G) lab ptn level =
        (cells n lab ptn level).starts[(bestAt cnt K).1]! := by
      rw [bestcell_eq, ite_eq_right (by simpa [Array.isEmpty] using hK0),
        bestAt_choose (Graph.ofGraph G) lab (cells n lab ptn level) (by omega)]
    refine ⟨rfl, ?_, Nat.le_of_lt (hb ▸ hst), (hmod6.trans hmod7).trans hmod8,
      (hik6.trans hik7).trans hik8, hH8, fun z h => hg8 _ (hg7 _ (hg6 _ h))⟩
    rw [hb, cast_int_long_ir ⟨by omega, by omega⟩]

end NautyVerified.Proofs.Sparse.Bestcell
