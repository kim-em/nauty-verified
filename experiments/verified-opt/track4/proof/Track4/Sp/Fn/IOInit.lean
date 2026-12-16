import Track4.Sp.Lib.IO
import Track4.Shared.Lib.Nauty

/-!
# The I/O state when the process starts

`sparse_initial_io`: in the process Linux starts from `sparseImage`, the zeroed `.bss` holds the
initial `InState` (logical input: all of standard input, nothing buffered) and the initial
`OutState` (no output), apart from the stack and the rest of memory; and the read-only mask
`nv_write` uses is in place (`RomOk`).
-/

open Kraken.X64.Stack
open Std Std.ExtHashMap

namespace Track4.Sp.Fn
open Track4.Sparse Track4.Sp.IO

/-- `Mem.At_append_sep` with the second address given. -/
theorem at_append (A B : List UInt8) (a b : BitVec 64) (hb : b = a + BitVec.ofNat 64 A.length)
    (hl : A.length + B.length ≤ 2 ^ 64) :
    Eq ((A ++ B).At a) = Eq (A.At a) ⋆ Eq (B.At b) := by
  rw [hb]; exact Mem.At_append_sep A B a hl

theorem empty_union_eq (m : Mem 64) : (∅ : Mem 64).union m = m := by
  apply ExtHashMap.ext_getElem?
  intro k
  simp only [union_eq, getElem?_union, not_mem_empty, not_false_eq_true,
    ExtHashMap.getElem?_eq_none, Option.or_none]

theorem loadBytes_of_get {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    m.loadBytes a bs.length = some bs := by
  rw [Mem.loadBytes]
  rw [show (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = bs.map some by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1]
  simpa using List.mapM_pure (m := Option) (f := id) (l := bs)

/-- The writable segment's bytes, cut at the runtime's globals. -/
theorem seg_eq : sparsePiece_14000 ++ List.replicate 0x203a0 0 =
    sparsePiece_14000 ++ (List.replicate 0x28 0 ++ (List.replicate 4 0 ++ (List.replicate 4 0 ++
      (List.replicate 8 0 ++ (List.replicate 8 0 ++ (List.replicate 65536 0 ++
      (List.replicate 8 0 ++ (List.replicate 0x18 0 ++ (List.replicate 65536 0 ++
      List.replicate 0x340 0))))))))) := by
  simp only [List.replicate_append_replicate]

theorem toBytes8_zero : Int.toBytes 8 ((0 : Nat) : Int) = List.replicate 8 0 := by decide
theorem toBytes4_zero : Int.toBytes 4 ((0 : Nat) : Int) = List.replicate 4 0 := by decide

/-- The data segment as separate parts: the runtime's I/O globals and buffers, and the rest. -/
theorem seg_sep :
    Eq ((sparsePiece_14000 ++ List.replicate 0x203a0 0).At (BitVec.ofNat 64 0x414000)) =
      Eq (sparsePiece_14000.At (BitVec.ofNat 64 0x414000)) ⋆
      (Eq ((List.replicate 0x28 0).At 0x414120#64) ⋆
      (cell 4 ineofA (0 : Nat) ⋆
      (Eq ((List.replicate 4 0).At 0x41414c#64) ⋆
      (cell 8 inlenA (0 : Nat) ⋆
      (cell 8 inposA (0 : Nat) ⋆
      (Eq ((List.replicate 65536 0).At inbufA) ⋆
      (cell 8 outlenA (0 : Nat) ⋆
      (Eq ((List.replicate 0x18 0).At 0x424168#64) ⋆
      (Eq ((List.replicate 65536 0).At outbufA) ⋆
      Eq ((List.replicate 0x340 0).At 0x434180#64)))))))))) := by
  have hp := sparsePiece_14000_length
  simp only [cell, toBytes8_zero, toBytes4_zero]
  rw [seg_eq]
  rw [at_append (b := 0x414120#64), at_append (b := 0x414148#64), at_append (b := 0x41414c#64),
    at_append (b := 0x414150#64), at_append (b := 0x414158#64), at_append (b := 0x414160#64),
    at_append (b := 0x424160#64), at_append (b := 0x424168#64), at_append (b := 0x424180#64),
    at_append (b := 0x434180#64)]
  all_goals first
    | (simp only [List.length_replicate, List.length_append, hp]; decide)
    | (simp only [List.length_replicate, List.length_append, hp]; done)
    | rfl

theorem sparse_segments :
    sparseImage.segments = [(0x414000, sparsePiece_14000 ++ List.replicate 0x203a0 0)] := rfl

theorem sparse_romSegments : sparseImage.romSegments =
    [(0x400000, sparsePiece_0000), (0x411000, sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000))] :=
  rfl

theorem sparse_dataMem : sparseImage.dataMem =
    (sparsePiece_14000 ++ List.replicate 0x203a0 0).At (BitVec.ofNat 64 0x414000) := by
  simp only [Image.dataMem, sparse_segments, segmentMem, List.foldl, Mem.storeBytes, empty_union_eq]

theorem mask_bytes : (sparsePiece_11000.drop 32).take 16 = revMaskBytes := by decide +kernel

theorem addr_toNat (a : BitVec 64) (i : Nat) (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem at_key {L : List UInt8} {a k : BitVec 64} (hk : k ∈ L.At a) (h : a.toNat + L.length < 2 ^ 64) :
    a.toNat ≤ k.toNat ∧ k.toNat < a.toNat + L.length := by
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).1 hk
  rw [addr_toNat _ _ (by omega)]; omega

theorem apart_arith (r sb x : Nat) (hlow : sb ≤ r)
    (hap : r - sb + sb ≤ 0x414000 ∨ 0x414000 + 0x204c0 ≤ r - sb)
    (h1 : r - sb ≤ x ∧ x < r - sb + sb) (h2 : 0x414000 ≤ x ∧ x < 0x414000 + 0x204c0) : False := by
  omega

theorem rom_mask (m : Mem 64) :
    Mem.loadBytes ((m.storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))) revMaskA 16 =
      some revMaskBytes := by
  have hl := sparsePiece_11000_length
  refine loadBytes_of_get (bs := revMaskBytes) fun i hi => ?_
  have hi' : i < 16 := hi
  have ha : revMaskA + BitVec.ofNat 64 i = BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (32 + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [ha, Mem.storeBytes, get?_eq_getElem?, union_eq, getElem?_union, ← get?_eq_getElem?,
    get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
  have h1 := congrArg (·[i]?) mask_bytes
  simp only [List.getElem?_take, List.getElem?_drop, hi', ↓reduceIte] at h1
  rw [List.getElem?_append_left (by omega), h1, List.getElem?_eq_getElem hi]
  rfl

theorem sparse_romMem : sparseImage.romMem =
    ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000) sparsePiece_0000).storeBytes
      (BitVec.ofNat 64 0x411000) (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)) := by
  simp only [Image.romMem, sparse_romSegments, segmentMem, List.foldl]

/-- **The I/O state at the start.** In the process Linux starts from `sparseImage` with `stdin` on
standard input, memory holds the initial `InState` (the logical input is all of `stdin`), the
initial `OutState` (nothing written), the stack, and a frame `R`; and `RomOk` holds. -/
theorem sparse_initial_io (stdin : List UInt8) (stackBytes : Nat) (σ : Proc)
    (h : EntryState sparseImage stdin stackBytes σ) :
    ∃ R : Mem 64 → Prop,
      (σ.m.data.dmem =⋆ InState σ.os.stdin stdin ⋆ (OutState σ.os.out [] ⋆
        (Owned stackBytes (σ.m.data.regs.rsp.toBitVec - BitVec.ofNat 64 stackBytes) ⋆ R))) ∧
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
  refine ⟨Eq (sparsePiece_14000.At (BitVec.ofNat 64 0x414000)) ⋆
      (Eq ((List.replicate 0x28 0).At 0x414120#64) ⋆ (Eq ((List.replicate 4 0).At 0x41414c#64) ⋆
      (Eq ((List.replicate 0x18 0).At 0x424168#64) ⋆ Eq ((List.replicate 0x340 0).At 0x434180#64)))),
    ?_, ?_, ?_⟩
  · rw [hos]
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

end Track4.Sp.Fn
