import Track4.Sp.Fn.IOInit
import Track4.Sp.Lib.NautyTop
import Track4.Sp.Lib.Heap

/-!
# The harness's memory at process entry

`sparse_entry_mem`: in the process Linux starts from `sparseImage`, memory holds the initial
`InState`/`OutState` (`sparse_initial_io`), the stack, the options block as `.data` has it
(`optR.At optInit`, `DEFAULTOPTIONS_GRAPH`), `dispatch_sparse` (`DispAt`), `stdout`
(`Owned 8 stdoutA`), the allocator's empty `Heap`, and the statics of nauty.c, nautil.c and
naugraph.c as a fresh `.bss` has them; everything else is `Junk`.
-/

open Kraken.X64.Stack
open Std Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.Harness.Entry
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn Track4.Sp.NautyState Track4.Sp.NautyTop
open Track4.SparseDispatch (NausparseAt)

/-- The writable segment's bytes besides the I/O state and the stack
(the frame of `sparse_initial_io`). -/
def EntryRest : Mem 64 → Prop :=
  Eq (sparsePiece_14000.At (BitVec.ofNat 64 0x414000)) ⋆
      (Eq ((List.replicate 0x28 0).At 0x414120#64) ⋆ (Eq ((List.replicate 4 0).At 0x41414c#64) ⋆
      (Eq ((List.replicate 0x18 0).At 0x424168#64) ⋆ Eq ((List.replicate 0x340 0).At 0x434180#64))))

/-- `sparse_initial_io` with its frame named (`EntryRest`). -/
theorem initial_io_rest (stdin : List UInt8) (stackBytes : Nat) (σ : Proc)
    (h : EntryState sparseImage stdin stackBytes σ) :
      (σ.m.data.dmem =⋆ InState σ.os.stdin stdin ⋆ (OutState σ.os.out [] ⋆
        (Owned stackBytes (σ.m.data.regs.rsp.toBitVec - BitVec.ofNat 64 stackBytes) ⋆
          EntryRest))) ∧
      RomOk σ.m.data := by
  obtain ⟨stack, hsl, hmem⟩ := h.mem
  have hos := h.os
  have hlow := h.stackLow
  have hhigh := h.stackHigh
  have hp := sparsePiece_14000_length
  have hseg : (0x414000, sparsePiece_14000 ++ List.replicate 0x203a0 0) ∈
      sparseImage.segments ++ sparseImage.romSegments := by
    rw [sparse_segments]; exact List.mem_append_left _ (List.mem_singleton_self _)
  have hrseg : (0x411000, sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)) ∈
      sparseImage.segments ++ sparseImage.romSegments := by
    rw [sparse_romSegments]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hap1 := h.stackApartData _ hseg
  have hap2 := h.stackApartData _ hrseg
  simp only [List.length_append, List.length_replicate, hp, sparsePiece_11000_length,
    sparsePiece_12000_length, sparsePiece_13000_length, Apart] at hap1 hap2
  unfold userTop at hhigh
  rw [← UInt64.toNat_toBitVec] at hap1 hap2 hlow hhigh
  generalize σ.m.data.regs.rsp.toBitVec = rsp at hmem hlow hhigh hap1 hap2 ⊢
  have hsaN : (rsp - BitVec.ofNat 64 stackBytes).toNat = rsp.toNat - stackBytes := by
    have : rsp.toNat < 2 ^ 64 := rsp.isLt
    have hs : (BitVec.ofNat 64 stackBytes).toNat = stackBytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
  generalize rsp - BitVec.ofNat 64 stackBytes = sa at hmem hsaN ⊢
  -- keys of the stack
  have hsegl : (sparsePiece_14000 ++ List.replicate 0x203a0 (0 : UInt8)).length = 0x204c0 := by
    rw [List.length_append, List.length_replicate, hp]
  have hstackKey : ∀ k ∈ stack.At sa, sa.toNat ≤ k.toNat ∧ k.toNat < sa.toNat + stackBytes := by
    intro k hk; have := at_key hk (by omega); rwa [hsl] at this
  have hsegKey : ∀ k ∈ (sparsePiece_14000 ++ List.replicate 0x203a0 0).At (BitVec.ofNat 64 0x414000),
      0x414000 ≤ k.toNat ∧ k.toNat < 0x414000 + 0x204c0 := by
    intro k hk; have := at_key hk (by rw [hsegl]; decide); rwa [hsegl] at this
  have hfresh : ∀ k, k ∈ stack.At sa →
      k ∉ (sparsePiece_14000 ++ List.replicate 0x203a0 0).At (BitVec.ofNat 64 0x414000) := by
    intro k hk hk'
    have h1 := hstackKey k hk; have h2 := hsegKey k hk'
    rw [hsaN] at h1
    simp only [Nat.reduceAdd] at hap1 h2
    exact apart_arith _ _ _ hlow hap1 h1 h2
  have hdm : σ.m.data.dmem =⋆ Eq (stack.At sa) ⋆
      Eq ((sparsePiece_14000 ++ List.replicate 0x203a0 0).At (BitVec.ofNat 64 0x414000)) := by
    rw [hmem, sparse_dataMem]; exact storeBytes_fresh rfl hfresh
  rw [seg_sep] at hdm
  have hzl : (List.replicate 65536 (0 : UInt8)).length = bufCap := List.length_replicate
  generalize List.replicate 65536 (0 : UInt8) = z at hdm hzl
  refine ⟨?_, ?_, ?_⟩
  · rw [hos]; unfold EntryRest
    have hdm' : σ.m.data.dmem =⋆
        (cell 8 inposA (0 : Nat) ⋆ cell 8 inlenA (0 : Nat) ⋆ cell 4 ineofA (0 : Nat) ⋆
          Eq (z.At inbufA)) ⋆
        ((cell 8 outlenA (0 : Nat) ⋆ Eq (z.At outbufA)) ⋆
        (Eq (stack.At sa) ⋆ (Eq (sparsePiece_14000.At (BitVec.ofNat 64 0x414000)) ⋆
      (Eq ((List.replicate 0x28 0).At 0x414120#64) ⋆ (Eq ((List.replicate 4 0).At 0x41414c#64) ⋆
      (Eq ((List.replicate 0x18 0).At 0x424168#64) ⋆
        Eq ((List.replicate 0x340 0).At 0x434180#64))))))) := by ecancel
    refine sep_mono (fun m hm => ⟨0, 0, 0, z, hzl,
      le_refl _, by decide, by decide, fun h => absurd rfl h,
      by simp only [List.drop_zero, Nat.sub_self, List.take_zero, List.nil_append], hm⟩)
      (fun m hm => ?_) hdm'
    refine sep_mono (fun m hm => ⟨0, z, hzl, by decide,
      fun _ h => absurd h List.not_mem_nil,
      by simp only [List.flatMap_nil, List.take_zero, List.nil_append], hm⟩) (fun m hm => ?_) hm
    exact sep_mono (fun m hm => ⟨stack, hsl, hm⟩) (fun _ h => h) hm
  · rw [h.rom, sparse_romMem]; exact rom_mask _
  · rw [hmem, sparse_dataMem]
    simp only [Mem.storeBytes, union_eq, mem_union_iff, not_or]
    constructor
    · intro hk; have := hsegKey _ hk; simp at this
    · intro hk; have := hstackKey _ hk; simp at this; omega


/-! ## Regions and cell arrays as bytes -/

theorem flatMap_toBytes_length {α : Type} (w : α → Nat) (v : α → Int) :
    ∀ l : List α, (l.flatMap fun f => Int.toBytes (w f) (v f)).length = (l.map w).sum
  | [] => rfl
  | f :: l => by
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, flatMap_toBytes_length w v l,
      List.map_cons, List.sum_cons]

/-- A region whose fields tile the bytes from `a` is the bytes of its fields' values. -/
theorem region_cells_bytes {α : Type} [DecidableEq α] (R : Region α) (b : α → Int) :
    ∀ (l : List α) (a : BitVec 64), R.tiles l a = true → (l.map R.width).sum ≤ 2 ^ 64 →
      R.cells l b = Eq ((l.flatMap fun f => Int.toBytes (R.width f) (b f)).At a)
  | [], a, _, _ => by
    funext m; simp [Region.cells, sepList, emp, List.At, eq_comm]
  | f :: l, a, ht, hs => by
    simp only [Region.tiles, Bool.and_eq_true, beq_iff_eq] at ht
    simp only [List.map_cons, List.sum_cons] at hs
    have ih := region_cells_bytes R b l _ ht.2 (by omega)
    simp only [Region.cells, List.map_cons, sepList, List.flatMap_cons] at ih ⊢
    rw [ih, ht.1, cell, eqAt_append _ _ _ (by
      rw [Int.toBytes_length, flatMap_toBytes_length]; omega), Int.toBytes_length]

theorem range_toBytes_length (k : Nat) (vs : Nat → Int) :
    ∀ n, ((List.range n).flatMap fun i => Int.toBytes k (vs i)).length = k * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, range_toBytes_length k vs n,
      List.flatMap_singleton, Int.toBytes_length, Nat.mul_succ]

/-- `n` cells of `k` bytes are the bytes of their values. -/
theorem cellsAt_bytes (k : Nat) (a : BitVec 64) (vs : Nat → Int) :
    ∀ n, k * n ≤ 2 ^ 64 →
      CellsAt k a vs n = Eq (((List.range n).flatMap fun i => Int.toBytes k (vs i)).At a)
  | 0, _ => by funext m; simp [CellsAt, emp, List.At, eq_comm]
  | n + 1, h => by
    have h' : k * n ≤ 2 ^ 64 := Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_succ n)) h
    rw [CellsAt, cellsAt_bytes k a vs n h', List.range_succ, List.flatMap_append,
      List.flatMap_singleton, eqAt_append _ _ _ (by
        rw [range_toBytes_length, Int.toBytes_length]; rw [Nat.mul_succ] at h; omega),
      range_toBytes_length, cell, cellAddr]

/-! ## The options block and `dispatch_sparse` in `.data` -/

/-- The options block as `.data` holds it (`DEFAULTOPTIONS_GRAPH`): `defaultptn = TRUE`,
`linelength = 78`, `tc_level = 100`, `maxinvarlevel = 1`, `dispatch = &dispatch_sparse`, the
rest `0`/`NULL`. -/
def optInit : OptF → Int
  | .defaultptn => 1
  | .linelength => 78
  | .tcLevel => 100
  | .maxinvarlevel => 1
  | .dispatch => ptr dispA
  | _ => 0

/-- `main`'s `static char dummyfile` (`.bss`), the options' `outfile`. -/
abbrev dummyfileA : BitVec 64 := 0x434180#64

/-- The bytes of the initial options block. -/
def optBytes : List UInt8 := OptF.all.flatMap fun f => Int.toBytes (OptF.width f) (optInit f)

/-- The bytes of `dispatch_sparse`. -/
def dispBytes : List UInt8 := (List.range 11).flatMap fun i => Int.toBytes 8 (dispVals i)

theorem optBytes_length : optBytes.length = 128 := by decide
theorem dispBytes_length : dispBytes.length = 88 := by decide

theorem opt_bytes : optR.At optInit = Eq (optBytes.At optA) :=
  region_cells_bytes optR optInit OptF.all optA optR_tiles (by decide)

theorem disp_bytes : DispAt = Eq (dispBytes.At dispA) :=
  cellsAt_bytes 8 dispA dispVals 11 (by decide)

/-- `.data` from `0x414000`: the options block, the stamps `vmark2_val` (`0x414080`) and
`vmark1_val` (`0x414082`), both `32000`, 28 zero bytes, `dispatch_sparse`, then 40 more bytes. -/
theorem piece_split : sparsePiece_14000 = optBytes ++ (Int.toBytes 2 32000 ++ (Int.toBytes 2 32000 ++
    (List.replicate 28 0 ++ (dispBytes ++ sparsePiece_14000.drop 248)))) := by
  decide +kernel

theorem z28_split : List.replicate 0x28 (0 : UInt8) = List.replicate 8 0 ++ (List.replicate 8 0 ++
    (List.replicate 8 0 ++ (List.replicate 8 0 ++ List.replicate 8 0))) := by
  simp only [List.replicate_append_replicate]

theorem z340_split : List.replicate 0x340 (0 : UInt8) = List.replicate 0x20 0 ++
    (List.replicate 0x280 0 ++ List.replicate 0xa0 0) := by
  simp only [List.replicate_append_replicate]

theorem owned_rep {n : Nat} {a : BitVec 64} {m : Mem 64} (h : Eq ((List.replicate n 0).At a) m) :
    Owned n a m := by
  have := Owned.of_eq h; rwa [List.length_replicate] at this

theorem cell_rep {a : BitVec 64} {m : Mem 64} (h : Eq ((List.replicate 8 0).At a) m) :
    cell 8 a 0 m := by
  rw [cell, toBytes_zero]; exact h

/-- The rest of `.data` and `.bss` at entry: the options, `dispatch_sparse`, `stdout`, the empty
heap, the statics, and junk. -/
theorem rest_split {m : Mem 64} {F : Mem 64 → Prop} (h : m =⋆ EntryRest ⋆ F) :
    m =⋆ optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Heap ⋆
      (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆ (Junk ⋆ F))))))) := by
  have hp := sparsePiece_14000_length
  unfold EntryRest at h
  rw [piece_split, at_append _ _ _ 0x414080#64 (by rw [optBytes_length]; rfl)
      (by simp only [optBytes_length, List.length_append, Int.toBytes_length, List.length_replicate,
        dispBytes_length, List.length_drop, hp]; decide),
    at_append _ _ _ 0x414082#64 (by rw [Int.toBytes_length]; rfl)
      (by simp only [List.length_append, Int.toBytes_length, List.length_replicate,
        dispBytes_length, List.length_drop, hp]; decide),
    at_append _ _ _ 0x414084#64 (by rw [Int.toBytes_length]; rfl)
      (by simp only [List.length_append, Int.toBytes_length, List.length_replicate,
        dispBytes_length, List.length_drop, hp]; decide),
    at_append _ _ _ dispA (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_append, List.length_replicate,
        dispBytes_length, List.length_drop, hp]; decide),
    at_append _ _ _ 0x4140f8#64 (by rw [dispBytes_length]; rfl)
      (by rw [dispBytes_length, List.length_drop, hp]; decide),
    z28_split, at_append _ _ _ 0x414128#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate, List.length_append]; decide),
    at_append _ _ _ 0x414130#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate, List.length_append]; decide),
    at_append _ _ _ 0x414138#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate, List.length_append]; decide),
    at_append _ _ _ 0x414140#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate]; decide),
    z340_split, at_append _ _ _ 0x4341a0#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate, List.length_append]; decide),
    at_append _ _ _ 0x434420#64 (by rw [List.length_replicate]; rfl)
      (by simp only [List.length_replicate]; decide),
    ← opt_bytes, ← disp_bytes] at h
  have h2 : m =⋆ optR.At optInit ⋆ (DispAt ⋆ (Eq ((List.replicate 8 0).At 0x414128#64) ⋆
      ((Eq ((List.replicate 8 0).At 0x414140#64) ⋆ Eq ((List.replicate 8 0).At 0x414138#64)) ⋆
      (((Eq ((List.replicate 0x280 0).At 0x4341a0#64) ⋆ Eq ((Int.toBytes 2 32000).At 0x414082#64)) ⋆
        Eq ((Int.toBytes 2 32000).At 0x414080#64)) ⋆
      ((Eq ((sparsePiece_14000.drop 248).At 0x4140f8#64) ⋆
        (Eq ((List.replicate 8 0).At 0x414120#64) ⋆ (Eq ((List.replicate 8 0).At 0x414130#64) ⋆
        (Eq ((List.replicate 4 0).At 0x41414c#64) ⋆ (Eq ((List.replicate 0x18 0).At 0x424168#64) ⋆
        (Eq ((List.replicate 0x20 0).At 0x434180#64) ⋆ (Eq ((List.replicate 28 0).At 0x414084#64) ⋆
          Eq ((List.replicate 0xa0 0).At 0x434420#64)))))))) ⋆ F))))) := by ecancel
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => owned_rep h) (fun m h => ?_) h) h) h2
  have h3 : m =⋆ (cell 8 arenaAddr 0 ⋆ cell 8 arenaEndAddr 0) ⋆
      (((Eq ((List.replicate 0x280 0).At 0x4341a0#64) ⋆ Eq ((Int.toBytes 2 32000).At 0x414082#64)) ⋆
        Eq ((Int.toBytes 2 32000).At 0x414080#64)) ⋆ (_ ⋆ F)) :=
    sep_mono (fun _ h => sep_mono (fun _ h => cell_rep h) (fun _ h => cell_rep h) h)
      (fun _ h => h) h
  have h4 := Heap.init h3
  refine sep_mono (fun _ h => h) (fun _ h => ?_) h4
  have h5 := statics_init (R := _ ⋆ F) h
  refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h)
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ _ => trivial)
      (fun _ h => h) h) h) h) h5

/-- **The harness's memory at entry.** In the process Linux starts from `sparseImage` with
`stdin` on standard input: the I/O state, the stack, the options block as `.data` holds it,
`dispatch_sparse`, `stdout`, the empty heap, the statics of nauty.c, nautil.c and nausparse.c,
and junk; and `RomOk`. -/
theorem sparse_entry_mem (stdin : List UInt8) (stackBytes : Nat) (σ : Proc)
    (h : EntryState sparseImage stdin stackBytes σ) :
    (σ.m.data.dmem =⋆ optR.At optInit ⋆ (DispAt ⋆ (Owned 8 stdoutA ⋆ (Heap ⋆
      (nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆ (Junk ⋆
      (InState σ.os.stdin stdin ⋆ (OutState σ.os.out [] ⋆
        Owned stackBytes (σ.m.data.regs.rsp.toBitVec - BitVec.ofNat 64 stackBytes)))))))))))
      ∧ RomOk σ.m.data := by
  obtain ⟨h1, h2⟩ := initial_io_rest stdin stackBytes σ h
  refine ⟨rest_split ?_, h2⟩
  ecancel

/-- `main`'s four stores into the options block (`getcanon = TRUE`, `defaultptn = FALSE`,
`userautomproc = emit_generator`, `outfile = &dummyfile`, at `0x401267`..`0x401291`) turn the
`.data` options into the harness's options (`OptsAt (ptr dummyfileA)`). -/
theorem opts_main {m : Mem 64} :
    optR.At (setF (setF (setF (setF optInit .getcanon 1) .defaultptn 0) .userautomproc
      emitGeneratorA) .outfile (ptr dummyfileA)) m → OptsAt (ptr dummyfileA) m := fun h =>
  ⟨optInit, by rw [optR.At_congr (b' := optVals (ptr dummyfileA) optInit) (by intro f; cases f <;> rfl)] at h; exact h⟩

end Track4.Sp.Fn.Harness.Entry
