import NautyVerified.Proofs.Bestcell.Spec
import NautyVerified.Proofs.Bestcell.CoreSat
import NautyVerified.Proofs.Set.Global
import NautyVerified.Proofs.Alloc.Dyn3W
import NautyVerified.Proofs.Alloc.WordsFoot

/-!
# `bestcell` meets its specification

After its three `DYNALLOC1`s, `bestcell` zeroes `workperm[0..n)` and `bucket[0..n)`
(`wp_zeroLoop`), stores `bestcell_core`'s arguments into `nv_bc_arg` (`wp_bcArgs`), clears
`workset` and calls `bestcell_core(&nv_bc_arg)` (`wp_coreCall`, the one use of `coreSpec`,
which `bestcellCore_satisfies` proves for the C function). The zeroing and the clearing leave
the regions `bestcell_core` writes holding `int`s and plain bytes, as `CorePre` asks, so that
the call is certified (`BestcellCore.Cert`).
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell
open NautyVerified.Proofs.Set (BitTable longs)
open NautyVerified.Proofs.Alloc (DynAt Keep dyn3Set ne_new)
open NautyVerified.Proofs.Graph (GraphAt)
open NautyVerified.Proofs.Refine (FieldsAt CellsOk)
open NautyVerified.Proofs.Updatecan (tv)
open Hex.GraphIso.Nauty (VSet cells)

def entryTemps (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level tcLevel M n : Nat) : temp_env :=
  PTree.set id.n (.Vint (ir n)) (PTree.set id.m (.Vint (ir M))
    (PTree.set id.tc_level (.Vint (ir tcLevel)) (PTree.set id.level (.Vint (ir level))
      (PTree.set id.ptn (.Vptr bp pofs) (PTree.set id.lab (.Vptr bl lofs)
        (PTree.set id.g (.Vptr bg gofs)
          (create_undef_temps Source.dense.fn.«naugraph:bestcell».fn_temps)))))))

theorem valid_of_load {m : mem} {chunk : memory_chunk} {b : block} {ofs : Z} {v : val}
    (h : Mem.load chunk m b ofs = some v) : Mem.valid_block m b :=
  Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ h)

/-- A block of the old memory outside everything the prologue touches. -/
theorem not_dyn3 {m : mem} {capP capS capB : Nat} {bP bS bB z : block} (hv : Mem.valid_block m z)
    (h1 : z ≠ WPS) (h2 : z ≠ WP) (h3 : z ≠ WSS) (h4 : z ≠ WS) (h5 : z ≠ BKS) (h6 : z ≠ BK)
    (h7 : 0 < capP → z ≠ bP) (h8 : 0 < capS → z ≠ bS) (h9 : 0 < capB → z ≠ bB) :
    ¬ dyn3Set m capP bP capS bS capB bB z := by
  rintro (h | h | h | h | h | h | ⟨hc, h⟩ | ⟨hc, h⟩ | ⟨hc, h⟩ | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h
  · exact h6 h
  · exact h7 hc h
  · exact h8 hc h
  · exact h9 hc h
  · exact h hv

local notation "N" => Block.nvCellsArg

/-- `bestcell`'s result is at most `n`. -/
theorem bestcell_le {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (lab ptn : Array Nat) (level : Nat)
    (hs : ptn.size = n) (hlast : ptn[n - 1]! ≤ level) :
    Hex.GraphIso.Nauty.bestcell ctx lab ptn level ≤ n := by
  by_cases h : (startsOf (cells.go ptn level n (n - 0) 0)).length = 0
  · exact Nat.le_of_eq (bestcell_nil ctx lab ptn level h)
  · have hl : 0 < (startsOf (cells.go ptn level n (n - 0) 0)).length := by omega
    have := mem_starts hs hlast (n - 0) 0 _ (List.getElem_mem hl)
    exact Nat.le_of_lt (bestcell_mem ctx lab ptn level hs hlast this.2.1 this.2.2).1

/-- The `int` cast of a small `long`. -/
theorem repr_unsigned_lr {c : Nat} (hc : c < 2147483648) :
    Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned (lr c)) = ir c := by
  apply bv32_inj.1
  rw [bv32_repr, bv32_repr, intOfZ_Int64_unsigned, bv64_repr, intOfZ_zOfInt]
  congr 1
  rw [BitVec.toNat_ofInt]
  omega

theorem cast_li {x : Lib.Integers.int64} {m : mem} :
    Cfrontend.Cop.sem_cast (.Vlong x) tlong tint m =
      some (.Vint (Lib.Integers.Int.repr (Lib.Integers.Int64.unsigned x))) := rfl

theorem lval_bcArg {le : temp_env} {m : mem} :
    Exec.evalLvalue ge empty_env le m bcArg = some (N, Ptrofs.zero, .Full) := by
  rw [Exec.evalLvalue, show bcU = Refine.argU from rfl, Refine.eval_argU]; exact field_bc

theorem eval_bcArg {le : temp_env} {m : mem} :
    Exec.evalExpr ge empty_env le m bcArg = some (.Vptr N Ptrofs.zero) := by
  rw [Exec.evalExpr, show bcU = Refine.argU from rfl, Refine.eval_argU]
  simp only [show typeof Refine.argU = Refine.argTy from rfl, field_bc, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode]

variable {xi : ExternalCalls}

/-- The nine stores of `bestcell_core`'s arguments into `nv_bc_arg`. -/
theorem wp_bcArgs {f : function} {Q : NautyVerified.Logic.Post} {le : temp_env} {m : mem} {rest : statement}
    {n : Nat} {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs} {bp : block}
    {pofs : ptrofs} {level M : Nat} {bP bS bB : block}
    (hg : PTree.get id.g le = some (.Vptr bg gofs))
    (hl : PTree.get id.lab le = some (.Vptr bl lofs))
    (hp : PTree.get id.ptn le = some (.Vptr bp pofs))
    (hlv : PTree.get id.level le = some (.Vint (ir level)))
    (hm : PTree.get id.m le = some (.Vint (ir M)))
    (hn : PTree.get id.n le = some (.Vint (ir n)))
    (hpP : Mem.load .Mint64 m WP (zOfInt 0) = some (.Vptr bP Ptrofs.zero))
    (hpS : Mem.load .Mint64 m WS (zOfInt 0) = some (.Vptr bS Ptrofs.zero))
    (hpB : Mem.load .Mint64 m BK (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (hc : CellsOk m)
    (hQ : ∀ m', FieldsAt m' (bcFields n bg gofs bl lofs bp pofs level M bP bS bB) → CellsOk m' →
      Unch m m' (· = N) → Alloc.KeepA m m' → Wp xi ge f rest Q empty_env le m') :
    Wp xi ge f (bcArgs rest) Q empty_env le m := by
  have hm0 : Unch m m (· = N) := Unch.refl _ _
  have hk0 : Alloc.KeepA m m := Alloc.KeepA.refl _
  have hf0 : FieldsAt m [] := fun _ h => absurd h (List.not_mem_nil)
  refine Refine.wp_setFieldAcc 0 hf0 hc hm0 hk0 fieldB_g rfl (by simp only [Exec.evalExpr]; exact hg) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m1 hf1 hc1 hu1 hk1
  refine Refine.wp_setFieldAcc 1 hf1 hc1 hu1 hk1 fieldB_lab rfl (by simp only [Exec.evalExpr]; exact hl) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m2 hf2 hc2 hu2 hk2
  refine Refine.wp_setFieldAcc 2 hf2 hc2 hu2 hk2 fieldB_ptn rfl (by simp only [Exec.evalExpr]; exact hp) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m3 hf3 hc3 hu3 hk3
  refine Refine.wp_setFieldAcc 3 hf3 hc3 hu3 hk3 fieldB_workperm rfl
    (Refine.evalGi find_naugraphWorkperm (by rw [hu3.load _ _ _ (by decide)]; exact hpP)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m4 hf4 hc4 hu4 hk4
  refine Refine.wp_setFieldAcc 4 hf4 hc4 hu4 hk4 fieldB_workset rfl
    (Refine.evalG find_naugraphWorkset (by rw [hu4.load _ _ _ (by decide)]; exact hpS)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m5 hf5 hc5 hu5 hk5
  refine Refine.wp_setFieldAcc 5 hf5 hc5 hu5 hk5 fieldB_bucket rfl
    (Refine.evalGi find_naugraphBucket (by rw [hu5.load _ _ _ (by decide)]; exact hpB)) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m6 hf6 hc6 hu6 hk6
  refine Refine.wp_setFieldAcc 6 hf6 hc6 hu6 hk6 fieldB_level rfl (by simp only [Exec.evalExpr, tv]; exact hlv) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m7 hf7 hc7 hu7 hk7
  refine Refine.wp_setFieldAcc 6 hf7 hc7 hu7 hk7 fieldB_m rfl (by simp only [Exec.evalExpr, tv]; exact hm) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m8 hf8 hc8 hu8 hk8
  refine Refine.wp_setFieldAcc 7 hf8 hc8 hu8 hk8 fieldB_n rfl (by simp only [Exec.evalExpr, tv]; exact hn) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl ?_ (hA := fun _ => eval_bcArg)
  intro m9 hf9 hc9 hu9 hk9
  exact hQ m9 hf9 hc9 hu9 hk9

/-- `for (i = 0; i < n; ++i) { workperm[i] = 0; bucket[i] = 0; }`. -/
theorem wp_zeroLoop {Q : NautyVerified.Logic.Post} {le : temp_env} {m : mem} {n : Nat}
    {bP bB : block} {wv bv : Nat → val} {NP NB : Nat}
    (hn : PTree.get id.n le = some (.Vint (ir n))) (hNP : n ≤ NP) (hNB : n ≤ NB)
    (hPlt : NP < 2147483648) (hBlt : NB < 2147483648)
    (hpP : Mem.load .Mint64 m WP (zOfInt 0) = some (.Vptr bP Ptrofs.zero))
    (hpB : Mem.load .Mint64 m BK (zOfInt 0) = some (.Vptr bB Ptrofs.zero))
    (hw : ArrayAt m .Mint32 bP 0 wv NP) (hb : ArrayAt m .Mint32 bB 0 bv NB)
    (hwi : ∀ i, ∃ x, wv i = .Vint x) (hbi : ∀ i, ∃ x, bv i = .Vint x)
    (hPB : bP ≠ bB) (hWP : WP ≠ bP) (hWB : WP ≠ bB) (hKP : BK ≠ bP) (hKB : BK ≠ bB)
    (hQ : ∀ le' m' wv' bv', ArrayAt m' .Mint32 bP 0 wv' NP → (∀ i < n, wv' i = .Vint (ir 0)) →
      (∀ i, ∃ x, wv' i = .Vint x) →
      ArrayAt m' .Mint32 bB 0 bv' NB → (∀ i < n, bv' i = .Vint (ir 0)) →
      (∀ i, ∃ x, bv' i = .Vint x) →
      Unch m m' (fun z => z = bP ∨ z = bB) → Keep m m' bP → Keep m m' bB →
      (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.«naugraph:bestcell» zeroLoop Q empty_env le m := by
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ id.i → PTree.get x le' = PTree.get x le) ∧ ∃ wv' bv',
      ArrayAt m' .Mint32 bP 0 wv' NP ∧ (∀ i < k, wv' i = .Vint (ir 0)) ∧
      (∀ i, ∃ x, wv' i = .Vint x) ∧
      ArrayAt m' .Mint32 bB 0 bv' NB ∧ (∀ i < k, bv' i = .Vint (ir 0)) ∧
      (∀ i, ∃ x, bv' i = .Vint x) ∧
      Unch m m' (fun z => z = bP ∨ z = bB) ∧ Keep m m' bP ∧ Keep m m' bB
  refine wp_forLoop id.i id.n _ n (by omega)
    (fun k le' m' => k ≤ n ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < n ∧ PTree.get id.i le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hn⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx, wv, bv, hw,
      fun i hi => absurd hi (by omega), hwi, hb, fun i hi => absurd hi (by omega), hbi,
      Unch.refl _ _,
      Keep.refl _ _, Keep.refl _ _⟩
  · rintro k le' m' hk ⟨-, hi, ho, wv', bv', hw', hzw, hwi', hb', hzb, hbi', hu, kP, kB⟩
    have nP : ∀ z, z ≠ bP → z ≠ bB → ¬ (z = bP ∨ z = bB) :=
      fun z h1 h2 h => by rcases h with h | h <;> contradiction
    wp_step; wp_step; wp_step
    refine Alloc.wp_gstore rfl find_naugraphWorkperm
      (by rw [hu.load _ _ _ (nP _ hWP hWB)]; exact hpP) hw' hPlt (tv id.i) k (by omega) hi rfl
      (ci 0 tint) 0 rfl rfl ?_
    intro m1 hw1 hu1 k1
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step
    refine Alloc.wp_gstore rfl find_naugraphBucket
      (by rw [hu1.load _ _ _ hKP, hu.load _ _ _ (nP _ hKP hKB)]; exact hpB)
      (hb'.unch hu1 hPB.symm) hBlt (tv id.i) k (by omega) hi rfl (ci 0 tint) 0 rfl rfl ?_
    intro m2 hb2 hu2 k2
    refine ⟨rfl, hk, hi, ho, _, _, hw1.unch hu2 hPB, fun i hi' => ?_, fun i => ?_, hb2,
      fun i hi' => ?_, fun i => ?_,
      (hu.trans (hu1.mono fun _ h => .inl h)).trans (hu2.mono fun _ h => .inr h),
      (kP.trans k1).trans (Keep.unch hu2 hPB), (kB.trans (Keep.unch hu1 hPB.symm)).trans k2⟩
    · simp only [upd]; split
      · rfl
      · exact hzw i (by omega)
    · simp only [upd]; split
      · exact ⟨_, rfl⟩
      · exact hwi' i
    · simp only [upd]; split
      · rfl
      · exact hzb i (by omega)
    · simp only [upd]; split
      · exact ⟨_, rfl⟩
      · exact hbi' i
  · rintro k le' m' ⟨hk, hi, ho, rest⟩
    exact ⟨hi, by omega, temps_gss _ _ _, fun x hx => by rw [temps_gso _ _ hx, ho x hx], rest⟩
  · rintro le' m' ⟨-, -, ho, wv', bv', hw', hzw, hwi', hb', hzb, hbi', hu, kP, kB⟩
    exact hQ le' m' wv' bv' hw' hzw hwi' hb' hzb hbi' hu kP kB ho

/-- `return (int)bestcell_core(&nv_bc_arg);`: the one use of `coreSpec`. -/
theorem wp_coreCall {Q : NautyVerified.Logic.Post} {le : temp_env} {m : mem} {n : Nat} {bg : block} {gofs : ptrofs}
    {gw : Nat → Lib.Integers.int64} {grows : Array (VSet n)} {bl : block} {lofs : ptrofs}
    {lab : Array Nat} {bp : block} {pofs : ptrofs} {ptn : Array Nat} {level M : Nat}
    {bP bS bB : block}
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB))
    (hpre : CorePre m bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    (hQ : ∀ m', Mod m m' bP bS bB ∧ Hybrid.Footprint.AgreesB m (coreOut n M bP bS bB) m' →
      Q.ret E0 (.Vint (ir (Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level : Int))) m') :
    Wp xi ge Source.dense.fn.«naugraph:bestcell» coreCall Q empty_env le m := by
  wp_step; wp_step; wp_step
  refine wp_call (vf := .Vptr Block.bestcellCore Ptrofs.zero) (targs := [tptr bcTy])
    (tres := tlong) (cc := cc_default) _ (coreSpec bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB)
    (bestcellCore_satisfies bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB) rfl ?_ ?_ ?_ rfl
    ⟨rfl, hf, hpre⟩ ?_
  · simp only [Exec.evalExpr, Exec.lvalOfVar,
      show PTree.get Source.dense.id.bestcell_core (empty_env : env) = none from rfl,
      find_bestcellCore, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  · simp only [Exec.evalExprlist, Exec.evalExpr, lval_bcArg, typeof]
    rfl
  · simp [Genv.find_funct, funct_bestcellCore]
  rintro t v m' ⟨rfl, rfl, hmod, -⟩
  simp only [set_opttemp, seqPost, Post.after, E0_append]
  apply wp_return_some_eval
  have hr : Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level < 2147483648 := by
    have := bestcell_le (n := n) ⟨grows⟩ lab ptn level hpre.psize hpre.plast
    have := hpre.nlt; omega
  simp only [Exec.evalExpr, temps_gss, typeof, cop, Source.dense.fn.«naugraph:bestcell».fn_return_eq,
    Nextelement.free_empty, cast_li, repr_unsigned_lr hr]
  exact hQ m' hmod

theorem bestcell_satisfies {n : Nat} (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (grows : Array (VSet n)) (bl : block) (lofs : ptrofs)
    (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level tcLevel M capP : Nat)
    (bP : block) (capS : Nat) (bS : block) (capB : Nat) (bB : block) :
    Satisfies xi ge (.Internal Source.dense.fn.«naugraph:bestcell»)
      (bestcellSpec bg gofs gw grows bl lofs lab bp pofs ptn level tcLevel M capP bP capS bS capB bB) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = entryTemps bg gofs bl lofs bp pofs level tcLevel M n ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, entryTemps bg gofs bl lofs bp pofs level tcLevel M n, m,
      ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [Source.dense.fn.«naugraph:bestcell».fn_body_eq, body_eq]
    simp only [body]
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    have hMlt := hpre.Mlt
    have hM1 := hpre.M1
    have hnM := hpre.nM
    have cG := hpre.caller bg (.inl rfl)
    have cL := hpre.caller bl (.inr (.inl rfl))
    have cP := hpre.caller bp (.inr (.inr rfl))
    have hvWP := Alloc.valid_of_access hpre.dP.bpW
    have hvWPS := Alloc.valid_of_access hpre.dP.bsW
    have hvWS := Alloc.valid_of_access hpre.dS.bpW
    have hvWSS := Alloc.valid_of_access hpre.dS.bsW
    have hvBK := Alloc.valid_of_access hpre.dB.bpW
    have hvBKS := Alloc.valid_of_access hpre.dB.bsW
    have hvBIT : Mem.valid_block m BIT := valid_of_load (hpre.bit 0 (by decide))
    refine Alloc.wp_dyn3W' (xn := id.n) (xm := id.m) (n := n) (M := M) hpre.dP hpre.dS hpre.dB
      hpre.iP hpre.iS hpre.iB
      (by simp (config := {decide := true}) only [entryTemps, temps_gss])
      (by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss])
      (by omega) (by omega) (by decide) (by decide)
      (fun hc => have h := hpre.sP hc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun hc => have h := hpre.sS hc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
      (fun hc => have h := hpre.sB hc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) ?_
    intro le1 m1 capP' bP' capS' bS' capB' bB' hDP hDS hDB hcP hcS hcB hfP hfS hfB hgrow ho1 hU
      hPS hPB hSB iP1 iS1 iB1
    have hcP0 : 0 < capP' := by omega
    have hcS0 : 0 < capS' := by omega
    have hcB0 : 0 < capB' := by omega
    have nP : ∀ z, Mem.valid_block m z → (0 < capP → z ≠ bP) → z ≠ bP' :=
      fun z hv hz => ne_new hfP hv hz hcP0
    have nS : ∀ z, Mem.valid_block m z → (0 < capS → z ≠ bS) → z ≠ bS' :=
      fun z hv hz => ne_new hfS hv hz hcS0
    have nB : ∀ z, Mem.valid_block m z → (0 < capB → z ≠ bB) → z ≠ bB' :=
      fun z hv hz => ne_new hfB hv hz hcB0
    have cND : ∀ z, z = bg ∨ z = bl ∨ z = bp → ¬ dyn3Set m capP bP capS bS capB bB z := fun z hz =>
      have c := hpre.caller z hz
      not_dyn3 c.1 c.2.2.1 c.2.1 c.2.2.2.2.1 c.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2
    have bND : ¬ dyn3Set m capP bP capS bS capB bB BIT :=
      not_dyn3 hvBIT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun hc h => (hpre.sP hc).2.2.2.2.1 h.symm) (fun hc h => (hpre.sS hc).2.2.2.2.1 h.symm)
        (fun hc h => (hpre.sB hc).2.2.2.2 h.symm)
    have cNe : ∀ z, z = bg ∨ z = bl ∨ z = bp → z ≠ bP' ∧ z ≠ bS' ∧ z ≠ bB' := fun z hz =>
      have c := hpre.caller z hz
      ⟨nP z c.1 c.2.2.2.2.2.2.2.2.1, nS z c.1 c.2.2.2.2.2.2.2.2.2.1, nB z c.1 c.2.2.2.2.2.2.2.2.2.2⟩
    -- the globals and the new blocks
    have gP : bP' ≠ WP ∧ bP' ≠ WPS ∧ bP' ≠ WS ∧ bP' ≠ WSS ∧ bP' ≠ BK ∧ bP' ≠ BKS ∧ bP' ≠ BIT :=
      ⟨(hDP.bne hcP0).2, (hDP.bne hcP0).1,
        (nP WS hvWS fun hc h => (hpre.sP hc).1 h.symm).symm,
        (nP WSS hvWSS fun hc h => (hpre.sP hc).2.1 h.symm).symm,
        (nP BK hvBK fun hc h => (hpre.sP hc).2.2.1 h.symm).symm,
        (nP BKS hvBKS fun hc h => (hpre.sP hc).2.2.2.1 h.symm).symm,
        (nP BIT hvBIT fun hc h => (hpre.sP hc).2.2.2.2.1 h.symm).symm⟩
    have gS : bS' ≠ WP ∧ bS' ≠ WPS ∧ bS' ≠ WS ∧ bS' ≠ WSS ∧ bS' ≠ BK ∧ bS' ≠ BKS ∧ bS' ≠ BIT :=
      ⟨(nS WP hvWP fun hc h => (hpre.sS hc).1 h.symm).symm,
        (nS WPS hvWPS fun hc h => (hpre.sS hc).2.1 h.symm).symm,
        (hDS.bne hcS0).2, (hDS.bne hcS0).1,
        (nS BK hvBK fun hc h => (hpre.sS hc).2.2.1 h.symm).symm,
        (nS BKS hvBKS fun hc h => (hpre.sS hc).2.2.2.1 h.symm).symm,
        (nS BIT hvBIT fun hc h => (hpre.sS hc).2.2.2.2.1 h.symm).symm⟩
    have gB : bB' ≠ WP ∧ bB' ≠ WPS ∧ bB' ≠ WS ∧ bB' ≠ WSS ∧ bB' ≠ BK ∧ bB' ≠ BKS ∧ bB' ≠ BIT :=
      ⟨(nB WP hvWP fun hc h => (hpre.sB hc).1 h.symm).symm,
        (nB WPS hvWPS fun hc h => (hpre.sB hc).2.1 h.symm).symm,
        (nB WS hvWS fun hc h => (hpre.sB hc).2.2.1 h.symm).symm,
        (nB WSS hvWSS fun hc h => (hpre.sB hc).2.2.2.1 h.symm).symm,
        (hDB.bne hcB0).2, (hDB.bne hcB0).1,
        (nB BIT hvBIT fun hc h => (hpre.sB hc).2.2.2.2 h.symm).symm⟩
    obtain ⟨wv, hw⟩ := iP1
    obtain ⟨wsv, hws⟩ := Alloc.malloced_array (hDS.mal hcS0) .Mint64 8 rfl rfl M
      (Nat.mul_le_mul_left 8 hcS)
    obtain ⟨bv, hb⟩ := iB1
    -- the blocks the body changes lie in what the specification allows
    have memD : ∀ z, z = bP' ∨ z = bS' ∨ z = bB' → dyn3Set m capP bP capS bS capB bB z := by
      rintro z (rfl | rfl | rfl)
      · rcases hfP with ⟨hc, rfl⟩ | hnv
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hnv))))))))
      · rcases hfS with ⟨hc, rfl⟩ | hnv
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩)))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hnv))))))))
      · rcases hfB with ⟨hc, rfl⟩ | hnv
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, rfl⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hnv))))))))
    -- `nv_arg` and the arrays after the allocations
    have hvN : Mem.valid_block m N := Alloc.valid_of_access (hpre.cells 0 (by decide))
    have nND : ¬ dyn3Set m capP bP capS bS capB bB N :=
      not_dyn3 hvN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun hc => (hpre.nP hc).symm) (fun hc => (hpre.nS hc).symm) (fun hc => (hpre.nB hc).symm)
    have nN : N ≠ bP' ∧ N ≠ bS' ∧ N ≠ bB' :=
      ⟨nP N hvN fun hc => (hpre.nP hc).symm, nS N hvN fun hc => (hpre.nS hc).symm,
        nB N hvN fun hc => (hpre.nB hc).symm⟩
    have hC1 : CellsOk m1 := hpre.cells.unch hU nND
    have hT : ∀ k, k = id.g ∨ k = id.lab ∨ k = id.ptn ∨ k = id.level ∨ k = id.m ∨ k = id.n →
        PTree.get k le1 = PTree.get k (entryTemps bg gofs bl lofs bp pofs level tcLevel M n) :=
      fun k hk => ho1 k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have eg : PTree.get id.g le1 = some (.Vptr bg gofs) := by
      rw [hT _ (.inl rfl)]; simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have el : PTree.get id.lab le1 = some (.Vptr bl lofs) := by
      rw [hT _ (.inr (.inl rfl))]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have ep : PTree.get id.ptn le1 = some (.Vptr bp pofs) := by
      rw [hT _ (.inr (.inr (.inl rfl)))]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have elv : PTree.get id.level le1 = some (.Vint (ir level)) := by
      rw [hT _ (.inr (.inr (.inr (.inl rfl))))]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have em : PTree.get id.m le1 = some (.Vint (ir M)) := by
      rw [hT _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have en : PTree.get id.n le1 = some (.Vint (ir n)) := by
      rw [hT _ (.inr (.inr (.inr (.inr (.inr rfl)))))]
      simp (config := {decide := true}) only [entryTemps, temps_gss]
    have graph1 : GraphAt m1 bg gofs gw grows M :=
      ⟨hpre.graph.arr.unch hU (cND bg (.inl rfl)), hpre.graph.rep⟩
    have larr1 := hpre.larr.unch hU (cND bl (.inr (.inl rfl)))
    have parr1 := hpre.parr.unch hU (cND bp (.inr (.inr rfl)))
    -- what `bestcell` leaves
    have post : ∀ mF, Unch m1 mF (fun z => z = bP' ∨ z = bS' ∨ z = bB' ∨ z = N) →
        Keep m1 mF bP' → Keep m1 mF bS' → Keep m1 mF bB' → CellsOk mF →
        Alloc.IntsOk mF capP' bP' → Alloc.LongsOk mF capS' bS' → Alloc.IntsOk mF capB' bB' →
        Post m mF capP bP capS bS capB bB := fun mF hu kP kS kB hcF iPF iSF iBF => by
      have nd : ∀ z, z ≠ bP' → z ≠ bS' → z ≠ bB' → z ≠ N →
          ¬ (z = bP' ∨ z = bS' ∨ z = bB' ∨ z = N) :=
        fun z h1 h2 h3 h4 h => by rcases h with h | h | h | h <;> contradiction
      have memDN : ∀ z, (z = bP' ∨ z = bS' ∨ z = bB' ∨ z = N) →
          dyn3Set m capP bP capS bS capB bB z ∨ z = N := by
        rintro z (h | h | h | h)
        · exact .inl (memD z (.inl h))
        · exact .inl (memD z (.inr (.inl h)))
        · exact .inl (memD z (.inr (.inr h)))
        · exact .inr h
      exact ⟨capP', bP', capS', bS', capB', bB',
        hDP.keep hu (nd _ gP.1.symm gS.1.symm gB.1.symm (by decide))
          (nd _ gP.2.1.symm gS.2.1.symm gB.2.1.symm (by decide)) fun _ => kP,
        hDS.keep hu (nd _ gP.2.2.1.symm gS.2.2.1.symm gB.2.2.1.symm (by decide))
          (nd _ gP.2.2.2.1.symm gS.2.2.2.1.symm gB.2.2.2.1.symm (by decide)) fun _ => kS,
        hDB.keep hu (nd _ gP.2.2.2.2.1.symm gS.2.2.2.2.1.symm gB.2.2.2.2.1.symm (by decide))
          (nd _ gP.2.2.2.2.2.1.symm gS.2.2.2.2.2.1.symm gB.2.2.2.2.2.1.symm (by decide)) fun _ => kB,
        hfP, hfS, hfB, (hU.mono fun _ h => .inl h).trans (hu.mono memDN), hPS, hPB, hSB, hcF,
        iPF, iSF, iBF⟩
    -- `workperm[0..n)` and `bucket[0..n)` zeroed
    have hPS' := hPS hcP0 hcS0
    have hPB' := hPB hcP0 hcB0
    have hSB' := hSB hcS0 hcB0
    wp_step
    refine wp_zeroLoop en hcP (by omega) hDP.capLt hDB.capLt (hDP.ptr hcP0) (hDB.ptr hcB0) hw hb
      (fun i => ⟨_, rfl⟩) (fun i => ⟨_, rfl⟩) hPB' gP.1.symm gB.1.symm
      gP.2.2.2.2.1.symm gB.2.2.2.2.1.symm ?_
    intro lez mz wvz bvz hwz hwz0 hwzi hbz hbz0 hbzi huz kPz kBz hoz
    have ndz : ∀ z, z ≠ bP' → z ≠ bB' → ¬ (z = bP' ∨ z = bB') :=
      fun z h1 h2 h => by rcases h with h | h <;> contradiction
    have egz : PTree.get id.g lez = some (.Vptr bg gofs) := by rw [hoz _ (by decide)]; exact eg
    have elz : PTree.get id.lab lez = some (.Vptr bl lofs) := by rw [hoz _ (by decide)]; exact el
    have epz : PTree.get id.ptn lez = some (.Vptr bp pofs) := by rw [hoz _ (by decide)]; exact ep
    have elvz : PTree.get id.level lez = some (.Vint (ir level)) := by
      rw [hoz _ (by decide)]; exact elv
    have emz : PTree.get id.m lez = some (.Vint (ir M)) := by rw [hoz _ (by decide)]; exact em
    have enz : PTree.get id.n lez = some (.Vint (ir n)) := by rw [hoz _ (by decide)]; exact en
    have pPz : Mem.load .Mint64 mz WP (zOfInt 0) = some (.Vptr bP' Ptrofs.zero) := by
      rw [huz.load _ _ _ (ndz _ gP.1.symm gB.1.symm)]; exact hDP.ptr hcP0
    have pSz : Mem.load .Mint64 mz WS (zOfInt 0) = some (.Vptr bS' Ptrofs.zero) := by
      rw [huz.load _ _ _ (ndz _ gP.2.2.1.symm gB.2.2.1.symm)]; exact hDS.ptr hcS0
    have pBz : Mem.load .Mint64 mz BK (zOfInt 0) = some (.Vptr bB' Ptrofs.zero) := by
      rw [huz.load _ _ _ (ndz _ gP.2.2.2.2.1.symm gB.2.2.2.2.1.symm)]; exact hDB.ptr hcB0
    have hCz : CellsOk mz := hC1.unch huz (ndz _ nN.1 nN.2.2)
    -- the stores into `nv_bc_arg`
    refine wp_bcArgs egz elz epz elvz emz enz pPz pSz pBz hCz ?_
    intro m2 hf2 hc2 hu2 hk2
    -- `EMPTYSET(workset,m);`
    wp_step
    refine Set.wp_emptySetG (ofs := Ptrofs.zero) (by decide) rfl find_naugraphWorkset
      (by rw [hu2.load _ _ _ (by decide)]; exact pSz) gS.2.2.1.symm
      ((hws.unch huz (ndz _ hPS'.symm hSB')).unch hu2 (Ne.symm nN.2.1)) hM1 (by omega) emz ?_
    intro le3 m3 hws3 hu3 hout3 hk3 hpl3 _
    simp only [seqPost, Post.after, E0_append]
    have hu13 : Unch m1 m3 (fun z => z = N ∨ z = bS' ∨ z = bP' ∨ z = bB') :=
      ((huz.mono fun _ h => .inr (.inr h)).trans (hu2.mono fun _ h => .inl h)).trans
        (hu3.mono fun _ h => .inr (.inl h))
    have nd13 : ∀ z, z ≠ N → z ≠ bS' → z ≠ bP' → z ≠ bB' →
        ¬ (z = N ∨ z = bS' ∨ z = bP' ∨ z = bB') :=
      fun z h1 h2 h3 h4 h => by rcases h with h | h | h | h <;> contradiction
    have nd3 : ∀ z, z = bg ∨ z = bl ∨ z = bp → ¬ (z = N ∨ z = bS' ∨ z = bP' ∨ z = bB') :=
      fun z hz => nd13 _ (hpre.cN z hz) (cNe z hz).2.1 (cNe z hz).1 (cNe z hz).2.2
    have hpre3 : CorePre m3 bg gofs gw grows bl lofs lab bp pofs ptn level M bP' bS' bB' :=
      { graph := ⟨graph1.arr.unch hu13 (nd3 bg (.inl rfl)), graph1.rep⟩
        larr := larr1.unch hu13 (nd3 bl (.inr (.inl rfl)))
        parr := parr1.unch hu13 (nd3 bp (.inr (.inr rfl)))
        lsmall := hpre.lsmall, psize := hpre.psize, psmall := hpre.psmall, plast := hpre.plast
        levlt := hpre.levlt
        wpA := ⟨fun _ => ir 0, (((hwz.shrink hcP).congr hwz0).unch hu2 nN.1.symm).unch hu3 hPS'⟩
        wsA := ⟨_, hws3⟩
        wsP := hpl3
        bkA := ⟨bvz, fun _ => ir 0, ((hbz.shrink hcB).unch hu2 nN.2.2.symm).unch hu3 hSB'.symm,
          hbz0⟩
        dGL := hpre.dGL, dGP := hpre.dGP, dLP := hpre.dLP
        nN := by
          rintro z (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hpre.cN _ (.inl rfl)
          · exact hpre.cN _ (.inr (.inl rfl))
          · exact hpre.cN _ (.inr (.inr rfl))
          · exact nN.1.symm
          · exact nN.2.1.symm
          · exact nN.2.2.symm
        dPS := hPS', dPB := hPB', dSB := hSB'
        owned := by
          rintro z (rfl | rfl | rfl)
          · exact ⟨(cNe bg (.inl rfl)).1.symm, (cNe bl (.inr (.inl rfl))).1.symm,
              (cNe bp (.inr (.inr rfl))).1.symm⟩
          · exact ⟨(cNe bg (.inl rfl)).2.1.symm, (cNe bl (.inr (.inl rfl))).2.1.symm,
              (cNe bp (.inr (.inr rfl))).2.1.symm⟩
          · exact ⟨(cNe bg (.inl rfl)).2.2.symm, (cNe bl (.inr (.inl rfl))).2.2.symm,
              (cNe bp (.inr (.inr rfl))).2.2.symm⟩
        n0 := hn0, nlt := hnlt, M1 := hM1, Mlt := hMlt, nM := hnM }
    refine wp_coreCall (fun x hx => by rw [hu3.load _ _ _ nN.2.1]; exact hf2 x hx) hpre3 ?_
    intro m4 ⟨hmod4, hag4⟩
    -- the work arrays still hold `int`s and `long`s up to their capacities
    have iP3 : Alloc.IntsOk m3 capP' bP' :=
      ((Alloc.IntsOk.of_vals hwz fun i _ => hwzi i).unch hu2 nN.1.symm).unch hu3 hPS'
    have iB3 : Alloc.IntsOk m3 capB' bB' :=
      ((Alloc.IntsOk.of_vals hbz fun i _ => hbzi i).unch hu2 nN.2.2.symm).unch hu3 hSB'.symm
    have iS3 : Alloc.LongsOk m3 capS' bS' :=
      ((iS1.unch huz (ndz _ hPS'.symm hSB')).unch hu2 (Ne.symm nN.2.1)).after 0 M
        (w := longs fun _ => lr 0) (by simpa using hws3) (fun i _ => ⟨_, rfl⟩)
        (by simpa using hout3)
    have iS4 : Alloc.LongsOk m4 capS' bS' :=
      iS3.agreesB hag4 (k := M) hpl3 (fun z ⟨l, hl, _, hb, h1, h2⟩ => by
        simp only [coreOut, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact absurd hb hPS'
        · simpa using And.intro h1 h2
        · exact absurd hb hSB'.symm)
    refine ⟨rfl, rfl, post m4 ?_ ?_ ?_ ?_ ?_ (iP3.agreesB hag4) iS4 (iB3.agreesB hag4)⟩
    · exact (((huz.mono fun _ h => by
          rcases h with h | h
          · exact .inl h
          · exact .inr (.inr (.inl h))).trans
        (hu2.mono fun _ h => .inr (.inr (.inr h)))).trans
        (hu3.mono fun _ h => .inr (.inl h))).trans
        (hmod4.1.mono fun _ h => by
          rcases h with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h)))
    · exact kPz.trans ((hk2 bP').trans ((Keep.unch hu3 hPS').trans hmod4.2.1))
    · exact (Keep.unch huz (ndz _ hPS'.symm hSB')).trans ((hk2 bS').trans (hk3.trans hmod4.2.2.1))
    · exact kBz.trans ((hk2 bB').trans ((Keep.unch hu3 hSB'.symm).trans hmod4.2.2.2))
    · exact (hc2.unch hu3 nN.2.1).unch hmod4.1 (by
        rintro (h | h | h); exact nN.1 h; exact nN.2.1 h; exact nN.2.2 h)

end NautyVerified.Proofs.Bestcell
