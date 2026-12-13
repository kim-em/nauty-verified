import NautyVerified.Proofs.SparseHarness.Fields
import NautyVerified.Proofs.Harness.Opts

/-!
# The sparse harness's options

`optionsInit_sparse`: the sparse program's initial `options`
(`DEFAULTOPTIONS_SPARSEGRAPH`). `OptionsInitG.toAtG`: the harness's four
stores make it `OptionsAtG`. `wp_optsS`: those four stores in `sparse_main`.
-/

namespace NautyVerified.Proofs.SparseHarness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk)
open NautyVerified.Proofs.Search (FieldAt)
open NautyVerified.Proofs.Top (OptionsAtG infoG var_of_mapG var_initG sparse_ge_eq sparseProg)
open NautyVerified.Proofs.Harness (OptionsInitG load_store_far csize_Mint32 csize_Mint64 wp_storeOpt
  ofs_0 ofs_16 ofs_32 ofs_48)

local notation "SB.options" => Sparsenauty.Block.options
local notation "SB.emitGenerator" => Sparsenauty.Block.emitGenerator
local notation "SB.dummyfile" => Sparsenauty.Block.dummyfile
local notation "SB.dispatchSparse" => Sparsenauty.Block.dispatchSparse

/-- `DEFAULTOPTIONS_SPARSEGRAPH`'s initialiser. -/
def optionsInitS : List init_data :=
  [.Init_int32 (ir 0), .Init_int32 (ir 0), .Init_int32 (ir 0), .Init_int32 (ir 0),
   .Init_int32 (ir 1), .Init_int32 (ir 0), .Init_int32 (ir 78), .Init_space (zOfInt 4),
   .Init_int64 (lr 0), .Init_int64 (lr 0), .Init_int64 (lr 0), .Init_int64 (lr 0),
   .Init_int64 (lr 0), .Init_int64 (lr 0), .Init_int64 (lr 0), .Init_int32 (ir 100),
   .Init_int32 (ir 0), .Init_int32 (ir 1), .Init_int32 (ir 0),
   .Init_addrof sparse.id.dispatch_sparse Ptrofs.zero, .Init_int32 (ir 0), .Init_space (zOfInt 4),
   .Init_int64 (lr 0)]

kernel_rfl info_optionsS : infoG sparseGe SB.options = some (optionsInitS, false, false)

theorem optionsInit_sparse {m : mem} (hm : Genv.init_mem sparseProg = some m) :
    OptionsInitG m SB.options SB.dispatchSparse := by
  obtain ⟨v, hv, hi, hro, hvol⟩ := var_of_mapG info_optionsS
  have h := var_initG sparse_ge_eq hm hv hvol
  have hp : Genv.perm_globvar v = .Writable := by
    unfold Genv.perm_globvar; rw [hro, hvol]; rfl
  rw [hp, hi] at h
  obtain ⟨hperm, h⟩ := h
  simp only [optionsInitS, Genv.load_store_init_data] at h
  obtain ⟨h0, h4, h8, h12, h16, h20, h24, -, h32, h40, h48, h56, h64, h72, h80, h88, h92, h96, h100,
    ⟨bd, hbd, h104⟩, h112, -, h120, -⟩ := h
  rw [Sparsenauty.find_dispatchSparse] at hbd
  cases hbd
  exact ⟨hperm, h0, h4, h8, h12, h16, h20, h24, h32, h40, h48, h56, h64, h72, h80, h88, h92, h96,
    h100, h104, h112, h120⟩

/-- The harness's four stores turn an initial `optionstruct` into `OptionsAtG`. -/
theorem OptionsInitG.toAtG {m₀ m m₁ m₂ m₃ m₄ : mem} {S : block → Prop} {bo bdg bout bua : block}
    (h : OptionsInitG m₀ bo bdg)
    (hu : Unch m₀ m S) (hS : ¬ S bo)
    (h1 : Mem.store .Mint32 m bo (zOfInt 0) (.Vint (ir 1)) = some m₁)
    (h2 : Mem.store .Mint32 m₁ bo (zOfInt 16) (.Vint (ir 0)) = some m₂)
    (h3 : Mem.store .Mint64 m₂ bo (zOfInt 48) (.Vptr bua Ptrofs.zero) =
      some m₃)
    (h4 : Mem.store .Mint64 m₃ bo (zOfInt 32) (.Vptr bout Ptrofs.zero) =
      some m₄) :
    OptionsAtG m₄ bo bout bua bdg :=
  have acc4 : ∀ {c ofs}, Mem.valid_access m₀ c bo ofs .Writable →
      Mem.valid_access m₄ c bo ofs .Writable := fun hv =>
    Mem.store_valid_access_1 _ _ _ _ _ _ h4 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ h3 _ _ _ _
      (Mem.store_valid_access_1 _ _ _ _ _ _ h2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ h1 _ _ _ _
        (hu.access _ _ _ _ hS hv))))
  {
    getcanon := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inl (by simp only [csize_Mint32]; omega)), Mem.load_store_same _ _ _ _ _ _ h1]; rfl, acc4 (h.access .Mint32 0 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 0, rfl⟩)⟩
    digraph := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.digraph, acc4 (h.access .Mint32 4 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 1, rfl⟩)⟩
    writeautoms := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.writeautoms, acc4 (h.access .Mint32 8 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 2, rfl⟩)⟩
    writemarkers := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.writemarkers, acc4 (h.access .Mint32 12 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 3, rfl⟩)⟩
    defaultptn := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), Mem.load_store_same _ _ _ _ _ _ h2]; rfl, acc4 (h.access .Mint32 16 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 4, rfl⟩)⟩
    cartesian := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.cartesian, acc4 (h.access .Mint32 20 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 5, rfl⟩)⟩
    linelength := ⟨by rw [load_store_far h4 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint32]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.linelength, acc4 (h.access .Mint32 24 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 6, rfl⟩)⟩
    outfile := ⟨by rw [Mem.load_store_same _ _ _ _ _ _ h4]; rfl, acc4 (h.access .Mint64 32 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 4, rfl⟩)⟩
    userrefproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inl (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.userrefproc, acc4 (h.access .Mint64 40 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 5, rfl⟩)⟩
    userautomproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), Mem.load_store_same _ _ _ _ _ _ h3]; rfl, acc4 (h.access .Mint64 48 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 6, rfl⟩)⟩
    userlevelproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.userlevelproc, acc4 (h.access .Mint64 56 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 7, rfl⟩)⟩
    usernodeproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.usernodeproc, acc4 (h.access .Mint64 64 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 8, rfl⟩)⟩
    usercanonproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.usercanonproc, acc4 (h.access .Mint64 72 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 9, rfl⟩)⟩
    invarproc := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.invarproc, acc4 (h.access .Mint64 80 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 10, rfl⟩)⟩
    tcLevel := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.tcLevel, acc4 (h.access .Mint32 88 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 22, rfl⟩)⟩
    mininvarlevel := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.mininvarlevel, acc4 (h.access .Mint32 92 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 23, rfl⟩)⟩
    maxinvarlevel := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.maxinvarlevel, acc4 (h.access .Mint32 96 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 24, rfl⟩)⟩
    invararg := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.invararg, acc4 (h.access .Mint32 100 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 25, rfl⟩)⟩
    dispatch := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.dispatch, acc4 (h.access .Mint64 104 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 13, rfl⟩)⟩
    schreier := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.schreier, acc4 (h.access .Mint32 112 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 28, rfl⟩)⟩
    extraOptions := ⟨by rw [load_store_far h4 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h3 (.inr (by simp only [csize_Mint64]; omega)), load_store_far h2 (.inr (by simp only [csize_Mint32]; omega)), load_store_far h1 (.inr (by simp only [csize_Mint32]; omega)), hu.load _ _ _ hS]; exact h.extraOptions, acc4 (h.access .Mint64 120 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 15, rfl⟩)⟩ }

set_option maxRecDepth 100000 in
theorem lval_getcanonS :
    Exec.lvalOfField sparseGe (Tstruct sparse.id.optionstruct noattr) sparse.id.getcanon
      (.Vptr SB.options Ptrofs.zero) =
    some (SB.options, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 0)), .Full) := rfl
set_option maxRecDepth 100000 in
theorem lval_defaultptnS :
    Exec.lvalOfField sparseGe (Tstruct sparse.id.optionstruct noattr) sparse.id.defaultptn
      (.Vptr SB.options Ptrofs.zero) =
    some (SB.options, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 16)), .Full) := rfl
set_option maxRecDepth 100000 in
theorem lval_userautomprocS :
    Exec.lvalOfField sparseGe (Tstruct sparse.id.optionstruct noattr) sparse.id.userautomproc
      (.Vptr SB.options Ptrofs.zero) =
    some (SB.options, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 48)), .Full) := rfl
set_option maxRecDepth 100000 in
theorem lval_outfileS :
    Exec.lvalOfField sparseGe (Tstruct sparse.id.optionstruct noattr) sparse.id.outfile
      (.Vptr SB.options Ptrofs.zero) =
    some (SB.options, Ptrofs.add Ptrofs.zero (Ptrofs.repr (zOfInt 32)), .Full) := rfl

/-- The sparse harness's `options`, as `sparsenauty` takes it. -/
abbrev OptionsAtS (m : mem) : Prop := Sparsenauty.OptionsAt m

/-- The four option stores of `sparse_main`, then `s`. -/
abbrev optsS (s : statement) : statement :=
  (.Ssequence
    (sk (.Sassign (.Efield (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr))
      sparse.id.«getcanon» tint) (ci 1 tint)))
    (.Ssequence
      (sk (.Sassign (.Efield (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr))
        sparse.id.«defaultptn» tint) (ci 0 tint)))
      (.Ssequence
        (sk (.Sassign
          (.Efield (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr))
            sparse.id.«userautomproc» (tptr (tfun [tint, (tptr tint), (tptr tint), tint, tint, tint] Tvoid)))
          (.Evar sparse.id.«sparse_main:emit_generator» (tfun [tint, (tptr tint), (tptr tint), tint, tint, tint] Tvoid))))
        (.Ssequence
          (sk (.Sassign
            (.Efield (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr))
              sparse.id.«outfile» (tptr (Tstruct sparse.id.«_IO_FILE» noattr)))
            (.Ecast (.Eaddrof (.Evar sparse.id.«sparse_main:dummyfile» tschar) (tptr tschar))
              (tptr (Tstruct sparse.id.«_IO_FILE» noattr)))))
          s))))

set_option maxRecDepth 100000 in
theorem wp_optsS {f : function} {s : statement} {Q : Post} {e : env} {le : temp_env} {m₀ m : mem}
    (hEo : PTree.get sparse.id.«sparse_main:options» e = none)
    (hEg : PTree.get sparse.id.«sparse_main:emit_generator» e = none)
    (hEd : PTree.get sparse.id.«sparse_main:dummyfile» e = none)
    (hinit : OptionsInitG m₀ SB.options SB.dispatchSparse) (hu : Unch m₀ m (fun z => ¬ Mem.valid_block m₀ z))
    (hvo : Mem.valid_block m₀ SB.options)
    (hQ : ∀ m', OptionsAtS m' → Unch m m' (· = SB.options) →
      (∀ z, Mem.valid_block m z → Mem.valid_block m' z) →
      Wp Statement.xi sparseGe f s Q e le m') :
    Wp Statement.xi sparseGe f (optsS s) Q e le m := by
  have hlv : Exec.evalExpr sparseGe e le m
      (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr)) =
      some (.Vptr SB.options Ptrofs.zero) := by
    simp only [Exec.evalExpr, Exec.lvalOfVar, hEo, Sparsenauty.find_options]; rfl
  have hlv' : ∀ mm, Exec.evalExpr sparseGe e le mm
      (.Evar sparse.id.«sparse_main:options» (Tstruct sparse.id.«optionstruct» noattr)) =
      some (.Vptr SB.options Ptrofs.zero) := by
    intro mm; simp only [Exec.evalExpr, Exec.lvalOfVar, hEo, Sparsenauty.find_options]; rfl
  have hS : ¬ ¬ Mem.valid_block m₀ SB.options := fun h => h hvo
  have acc0 : ∀ c o, 0 ≤ o → o + csize c ≤ 128 →
      ZArith.BinInt.Z.divide (CompCert4Lean.Common.Memdata.align_chunk c) (zOfInt o) →
      Mem.valid_access m c SB.options (zOfInt o) .Writable := fun c o h0 h1 ha =>
    hu.access _ _ _ _ hS (hinit.access c o h0 h1 ha)
  wp_step; wp_step; wp_step
  refine wp_storeOpt (o := 0) (by simp only [Exec.evalLvalue, hlv' m, typeof, lval_getcanonS]) ofs_0
    rfl rfl rfl (acc0 .Mint32 0 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 0, rfl⟩)
    fun m1 h1 => ?_
  wp_step; wp_step; wp_step
  refine wp_storeOpt (o := 16) (by simp only [Exec.evalLvalue, hlv' m1, typeof, lval_defaultptnS]) ofs_16
    rfl rfl rfl (Mem.store_valid_access_1 _ _ _ _ _ _ h1 _ _ _ _
      (acc0 .Mint32 16 (by decide) (by simp only [csize_Mint32]; omega) ⟨zOfInt 4, rfl⟩))
    fun m2 h2 => ?_
  wp_step; wp_step; wp_step
  refine wp_storeOpt (o := 48) (v2 := .Vptr SB.emitGenerator Ptrofs.zero)
    (v := .Vptr SB.emitGenerator Ptrofs.zero) (by simp only [Exec.evalLvalue, hlv' m2, typeof, lval_userautomprocS])
    ofs_48 (by simp only [Exec.evalExpr, Exec.lvalOfVar, hEg, Sparsenauty.find_emitGenerator]; rfl) rfl rfl
    (Mem.store_valid_access_1 _ _ _ _ _ _ h2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ h1 _ _ _ _
      (acc0 .Mint64 48 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 6, rfl⟩)))
    fun m3 h3 => ?_
  wp_step; wp_step; wp_step
  refine wp_storeOpt (o := 32) (v2 := .Vptr SB.dummyfile Ptrofs.zero)
    (v := .Vptr SB.dummyfile Ptrofs.zero)
    (by simp only [Exec.evalLvalue, hlv' m3, typeof, lval_outfileS]) ofs_32
    (by simp only [Exec.evalExpr, Exec.evalLvalue, Exec.lvalOfVar, hEd, Sparsenauty.find_dummyfile]; rfl) rfl rfl
    (Mem.store_valid_access_1 _ _ _ _ _ _ h3 _ _ _ _
      (Mem.store_valid_access_1 _ _ _ _ _ _ h2 _ _ _ _ (Mem.store_valid_access_1 _ _ _ _ _ _ h1 _ _ _ _
      (acc0 .Mint64 32 (by decide) (by simp only [csize_Mint64]; omega) ⟨zOfInt 4, rfl⟩))))
    fun m4 h4 => ?_
  refine hQ m4 (OptionsInitG.toAtG hinit hu hS h1 h2 h3 h4) ?_ ?_
  · exact ((Unch.store (S := (· = SB.options)) h1 rfl).trans (Unch.store h2 rfl)).trans
      ((Unch.store (S := (· = SB.options)) h3 rfl).trans (Unch.store h4 rfl))
  · intro z hz
    exact Mem.store_valid_block_1 _ _ _ _ _ _ h4 _ (Mem.store_valid_block_1 _ _ _ _ _ _ h3 _
      (Mem.store_valid_block_1 _ _ _ _ _ _ h2 _ (Mem.store_valid_block_1 _ _ _ _ _ _ h1 _ hz)))

end NautyVerified.Proofs.SparseHarness
