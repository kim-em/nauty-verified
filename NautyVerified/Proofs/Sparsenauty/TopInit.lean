import NautyVerified.Proofs.Sparsenauty.Init
import NautyVerified.Proofs.Top.NautySpecG

/-!
# What `nauty()` reads of the sparse program's initial memory

`topInit_sparse`: `TopInitG sparseRep` for the harness's options, the dummy
`outfile`, `emit_generator` and `dispatch_sparse`, in `Genv.init_mem
sparseProg`. nauty.c's and nautil.c's statics are `nautyInit_sparse`; the
validity and separation facts are decided on the block numbers;
`dispatch_sparse`'s initialiser is ten addresses of nausparse.c's procedures
(`refine_sg` twice) and a zero (`dvecInit`), read back by `loads_addr`; each
procedure and callback is a function (or, for `dummyfile`, a nonempty
variable) and so has a permission at its start (`perm_of_def`).
-/

namespace NautyVerified.Proofs.Sparsenauty

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Proofs
open NautyVerified.Source
open NautyVerified.Proofs.Dispatch (sparseRep sparseGlobs)
open NautyVerified.Proofs.Top (sparseProg infoG sparse_ge_eq TopInitG ReadOnlyG fnsG dispatchSrcG)

attribute [local instance] NautyEnv.sparse Top.TopEnv.sparse

/-- The procedures `dispatch_sparse` points at, in order. -/
abbrev dvecIds : List ident :=
  [sparse.id.isautom_sg, sparse.id.testcanlab_sg, sparse.id.updatecan_sg, sparse.id.refine_sg,
   sparse.id.refine_sg, sparse.id.cheapautom_sg, sparse.id.targetcell_sg, sparse.id.nausparse_freedyn,
   sparse.id.nausparse_check, sparse.id.init_sg]

/-- Their blocks. -/
abbrev dvecBlocks : List block :=
  [sparseRep.isautom, sparseRep.testcanlab, sparseRep.updatecan, sparseRep.refine, sparseRep.refine1,
   sparseRep.cheapautom, sparseRep.targetcell, sparseRep.freedyn, sparseRep.check, Sparse.Block.init]

/-- `dispatch_sparse`'s initialiser. -/
abbrev dvecInit : List init_data :=
  dvecIds.map (fun i => .Init_addrof i Ptrofs.zero) ++ [.Init_int64 (lr 0)]

kernel_rfl info_dvec : infoG sparseGe Block.dispatchSparse = some (dvecInit, false, false)
kernel_rfl find_dvec : dvecIds.map (Genv.find_symbol sparseGe.genv_genv) = dvecBlocks.map some
kernel_rfl dvec_src : dispatchSrcG sparseRep = dvecBlocks.map (fun b => .Vptr b Ptrofs.zero) ++ [Vnullptr]

/-- Reading back an initialiser of addresses. -/
theorem loads_addr {m : mem} {b : block} {rest : List init_data} :
    ∀ (ids : List ident) (bs : List block) (q : Int),
      ids.map (Genv.find_symbol sparseGe.genv_genv) = bs.map some →
      Genv.load_store_init_data sparseGe.genv_genv m b (zOfInt q)
        (ids.map (fun i => .Init_addrof i Ptrofs.zero) ++ rest) →
      (∀ k (hk : k < bs.length), Mem.load .Mint64 m b (zOfInt (q + 8 * k)) =
        some (.Vptr bs[k] Ptrofs.zero)) ∧
      Genv.load_store_init_data sparseGe.genv_genv m b (zOfInt (q + 8 * bs.length)) rest
  | [], [], q, _, h => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), by simpa using h⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | i :: ids, b' :: bs, q, hf, h => by
    simp only [List.map_cons, List.cons.injEq] at hf
    obtain ⟨⟨b'', hb'', hl⟩, hr⟩ := h
    rw [hf.1, Option.some.injEq] at hb''
    subst hb''
    have hr' : Genv.load_store_init_data sparseGe.genv_genv m b (zOfInt (q + 8))
        (ids.map (fun i => .Init_addrof i Ptrofs.zero) ++ rest) := by
      rw [show q + 8 = q + ((8 : Nat) : Int) from rfl, ← Init.zadd_ofs q 8 rfl]; exact hr
    obtain ⟨ih1, ih2⟩ := loads_addr ids bs (q + 8) hf.2 hr'
    refine ⟨fun k hk => ?_, ?_⟩
    · cases k with
      | zero =>
        have hl' : Mem.load .Mint64 m b (zOfInt q) = some (.Vptr b' Ptrofs.zero) := hl
        simpa using hl'
      | succ k =>
        have := ih1 k (by simpa using hk)
        rw [show q + 8 * ((k + 1 : Nat) : Int) = q + 8 + 8 * k by push_cast; omega]
        simpa using this
    · rw [List.length_cons, show q + 8 * ((bs.length + 1 : Nat) : Int) = q + 8 + 8 * bs.length by
        push_cast; omega]
      exact ih2

/-- A block holding a function, or a variable with a nonempty initialiser. -/
def defPermB (b : block) : Bool :=
  match Genv.find_def (Genv.globalenv sparseProg) b with
  | some (.Gfun _) => true
  | some (.Gvar v) => decide (0 < intOfZ (init_data_list_size v.gvar_init))
  | none => false

theorem perm_of_def {m : mem} (hm : Genv.init_mem sparseProg = some m) {b : block}
    (h : defPermB b = true) : Mem.perm m b (zOfInt 0) .Cur .Nonempty := by
  have hg := Genv.init_mem_characterization_gen _ _ _ _ hm b
  unfold defPermB at h
  split at h
  · rename_i f hf
    exact (hg _ hf).1
  · rename_i v hf
    have h1 := (hg _ hf).1
    apply Mem.perm_implies _ _ _ _ _ _ (h1 (zOfInt 0) ⟨Int.le_refl _, ?_⟩) (.perm_any_N _)
    change 0 < intOfZ _
    simpa using h
  · cases h

/-- The blocks of `fnsG` and `init_sg`. -/
abbrev roBlocks : List block := fnsG sparseRep Block.dummyfile Block.emitGenerator ++ [Sparse.Block.init]

kernel_rfl ro_dec : decide (∀ b ∈ roBlocks, defPermB b = true ∧ b ∉ (NautyEnv.sparse.blocks) ∧
  b ∉ sparseRep.wglobs ∧ b ≠ Block.options ∧ b ≠ sparseRep.wsP ∧ b ≠ sparseRep.wsS ∧
  b ∉ sparseRep.globs) = true

kernel_rfl ext_dec : decide (([Block.options, Block.dummyfile, Block.emitGenerator, Block.dispatchSparse].Pairwise (· ≠ ·)) ∧
  ∀ z ∈ [Block.options, Block.dummyfile, Block.emitGenerator, Block.dispatchSparse],
    z ∉ (NautyEnv.sparse.blocks) ∧ z ∉ sparseGlobs) = true

kernel_rfl small_env_dec : decide (∀ z ∈ NautyEnv.sparse.blocks ++ sparseGlobs ++
  [Block.options, Block.dummyfile, Block.emitGenerator, Block.dispatchSparse], posToNat z < 353) = true

theorem readOnly {m : mem} (hm : Genv.init_mem sparseProg = some m) {b : block} (hb : b ∈ roBlocks) :
    ReadOnlyG sparseRep Block.options m b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_decide_eq_true ro_dec b hb
  exact ⟨perm_of_def hm h1, h2, h3, h4, h5, h6, h7⟩

set_option maxRecDepth 20000 in
/-- `TopInitG` for the sparse harness. -/
theorem topInit_sparse {m : mem} (hm : Genv.init_mem sparseProg = some m) :
    TopInitG sparseRep Block.options Block.dummyfile Block.emitGenerator Block.dispatchSparse m := by
  have hs := of_decide_eq_true small_env_dec
  have he := of_decide_eq_true ext_dec
  obtain ⟨v, hv, hi, hro, hvol⟩ := Top.var_of_mapG info_dvec
  have h2 := (Top.var_initG sparse_ge_eq hm hv hvol).2
  have h1 := (Top.var_initG sparse_ge_eq hm hv hvol).1
  rw [hi] at h2 h1
  change Genv.load_store_init_data _ m _ (zOfInt 0) _ at h2
  obtain ⟨hl, hr⟩ := loads_addr dvecIds dvecBlocks 0 find_dvec h2
  refine ⟨Top.nautyInit_sparse hm,
    fun z hz => valid_init hm (hs z (List.mem_append_left _ (List.mem_append_left _ hz))),
    fun z hz => valid_init hm (hs z (List.mem_append_left _ (List.mem_append_right _ hz))), he.1,
    fun z hz => valid_init hm (hs z (List.mem_append_right _ hz)), he.2, ?_, ?_,
    fun b hb => readOnly hm (List.mem_append_left _ hb), ?_⟩
  · intro i hi
    rw [List.getElem_of_eq dvec_src]
    by_cases h10 : i < 10
    · rw [List.getElem_append_left (by simpa using h10), List.getElem_map]
      have := hl i (by simpa using h10)
      simpa using this
    · have hi10 : i = 10 := by omega
      subst hi10
      show Mem.load .Mint64 m _ (zOfInt (8 * ((10 : Nat) : Int))) = some (.Vlong (lr 0))
      exact hr.1
  · have hp : Genv.perm_globvar v = .Writable := by
      unfold Genv.perm_globvar; rw [hro, hvol]; rfl
    rw [hp] at h1
    intro o ho
    apply Mem.perm_implies _ _ _ _ _ _ (h1 o ⟨ho.1, ?_⟩) (.perm_W_R)
    have := ho.2
    change intOfZ o < 88 at this
    change intOfZ o < intOfZ (init_data_list_size dvecInit)
    have : intOfZ (init_data_list_size dvecInit) = 88 := by decide
    omega
  · intro b o hb
    have : b = Sparse.Block.init := by
      have := hb; simp only [sparseRep] at this; injection this with h; exact h.symm
    subst this
    exact readOnly hm (by simp)

end NautyVerified.Proofs.Sparsenauty
