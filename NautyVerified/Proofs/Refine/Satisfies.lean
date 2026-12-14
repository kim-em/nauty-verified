import NautyVerified.Proofs.Refine.Finish
import NautyVerified.Proofs.Alloc.Dyn3
import NautyVerified.Proofs.Alloc.Dyn3W
import NautyVerified.Proofs.Refine.Zero
import NautyVerified.Proofs.Refine.LinkLoop
import NautyVerified.Proofs.Refine.Upd

/-!
# `refine` satisfies its specification

`refineSpec`: called on memory holding HexGraphIso's partition `lab`, `ptn`,
active set and cell count (with the graph, a `count` array and a `code` cell),
nauty's general `refine` leaves memory holding `refine ctx level lab ptn
active numcells`: its labelling, partition, active set and cell count, and its
code in `*code`. The three `DYNALLSTAT` arrays may have been reallocated.

`refine_satisfies_of` proves it from the two splitting passes
(`TrivialPass`, `NontrivialPass`).
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open NautyVerified.Proofs.Alloc (DynAt Keep dyn3Set)
open Hex.GraphIso.Nauty

set_option linter.unusedSimpArgs false

/-- The facts about `refine`'s locations before its allocations. -/
structure PreOk (n : Nat) (L : Loc) : Prop where
  distinct : L.blocks.Pairwise (· ≠ ·)
  n0 : 0 < n
  nM : n ≤ 64 * L.M
  M1 : 0 < L.M
  Mlt : L.M < 33554432
  levlt : L.level < 2147483648
  nlt : n < 1073741823

/-- The state HexGraphIso's `refine` starts from. -/
def initSt {n : Nat} (lab ptn : Array Nat) (active : VSet n) (numcells : Nat) : RefineSt n :=
  { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells }

/-- `L` with new work blocks and capacities. -/
def Loc.withWork (L : Loc) (capW : Nat) (bW : block) (capS : Nat) (bS : block) (capB : Nat)
    (bB : block) : Loc :=
  { L with capW, bW, capS, bS, capB, bB }

def refineSpec {n : Nat} (L : Loc) (ctx : Ctx n) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (aw : Nat → Lib.Integers.int64) : FunSpec where
  pre args m := args = [.Vptr L.bg L.gofs, .Vptr L.bl L.lofs, .Vptr L.bp L.pofs,
      .Vint (ir L.level), .Vptr L.bn L.nofs, .Vptr L.bc L.cofs, .Vptr L.ba L.aofs,
      .Vptr L.bk L.kofs, .Vint (ir L.M), .Vint (ir n)] ∧
    PreOk n L ∧ Mem m L ctx (initSt lab ptn active numcells) aw ∧
    (∃ kv, ArrayAt m .Mint32 L.bk L.kb kv 1) ∧
    (∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk], Mem.valid_block m z) ∧
    StOk n L.level (initSt lab ptn active numcells) ∧ (∀ i < n, ptn[i]! < 2147483648) ∧
    numcells ≤ n ∧ CellsOk m ∧
    -- the work arrays hold plain `int`s / `long`s up to their capacities, `count` `int`s
    (Alloc.IntsOk m L.capW L.bW ∧ Alloc.LongsOk m L.capS L.bS ∧ Alloc.IntsOk m L.capB L.bB ∧
      ∃ v : Nat → Lib.Integers.int, ArrayAt m .Mint32 L.bc L.cb (fun i => .Vint (v i)) n)
  post _ m t _ m' := t = E0 ∧ ∃ capW bW capS bS capB bB aw',
    Mem m' (L.withWork capW bW capS bS capB bB) ctx
      (refine ctx L.level lab ptn active numcells) aw' ∧
    ArrayAt m' .Mint32 L.bk L.kb
      (fun _ => .Vint (ir (refine ctx L.level lab ptn active numcells).longcode)) 1 ∧
    n ≤ capW ∧ n + 2 ≤ capB ∧
    ((capW = L.capW ∧ bW = L.bW) ∨ ¬ Mem.valid_block m bW) ∧
    ((capS = L.capS ∧ bS = L.bS) ∨ ¬ Mem.valid_block m bS) ∧
    ((capB = L.capB ∧ bB = L.bB) ∨ ¬ Mem.valid_block m bB) ∧
    bW ≠ bS ∧ bW ≠ bB ∧ bS ≠ bB ∧
    Unch m m' (fun z => (z = L.bl ∨ z = L.bp ∨ z = L.bn ∨ z = L.bc ∨ z = L.ba) ∨ z = L.bk ∨
      dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z ∨ z = Block.nvCellsArg) ∧
    (∀ z ∈ [L.bl, L.bp, L.bn, L.bc, L.ba, L.bk, Block.nvCellsArg], Keep m m' z) ∧
    -- the work arrays hold plain `int`s / `long`s up to their capacities, `count` `int`s
    (Alloc.IntsOk m' capW bW ∧ Alloc.LongsOk m' capS bS ∧ Alloc.IntsOk m' capB bB ∧
      ∃ v : Nat → Lib.Integers.int, ArrayAt m' .Mint32 L.bc L.cb (fun i => .Vint (v i)) n)

/-- The first `k` entries of an array. -/
theorem _root_.NautyVerified.Logic.ArrayAt.takeW {m : mem} {chunk : memory_chunk} {b : block}
    {base : Int} {vals : Nat → val} {N : Nat} (h : ArrayAt m chunk b base vals N) {k : Nat}
    (hk : k ≤ N) : ArrayAt m chunk b base vals k := by
  have hc := csize_pos chunk
  have : csize chunk * (k : Int) ≤ csize chunk * N :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  exact ⟨h.base_nonneg, by have := h.fits; omega, fun i hi => h.load i (by omega),
    fun i hi => h.writable i (by omega)⟩

theorem zeroW_ints {k : Nat} {v : Nat → Lib.Integers.int} :
    IntArr (zeroW k fun i => .Vint (v i)) := fun j => by
  unfold zeroW; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The temporaries on entry. -/
def entryTemps (L : Loc) (n : Nat) : temp_env :=
  PTree.set dense.id.n (.Vint (ir n)) (PTree.set dense.id.m (.Vint (ir L.M))
    (PTree.set dense.id.code (.Vptr L.bk L.kofs) (PTree.set dense.id.active (.Vptr L.ba L.aofs)
      (PTree.set dense.id.count (.Vptr L.bc L.cofs) (PTree.set dense.id.numcells (.Vptr L.bn L.nofs)
        (PTree.set dense.id.level (.Vint (ir L.level)) (PTree.set dense.id.ptn (.Vptr L.bp L.pofs)
          (PTree.set dense.id.lab (.Vptr L.bl L.lofs) (PTree.set dense.id.g (.Vptr L.bg L.gofs)
            (create_undef_temps dense.fn.refine.fn_temps))))))))))

theorem Loc.blocks_eq (L : Loc) : L.blocks = [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
    [L.bW, L.bS, L.bB] ++
    [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
     Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
     Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg] := rfl

/-- After the allocations: `Ok` for the new work blocks. -/
theorem PreOk.withWork {n : Nat} {L : Loc} {m : mem} (hp : PreOk n L)
    (hv : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
      [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
       Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg],
      Mem.valid_block m z)
    {capW capS capB : Nat} {bW bS bB : block} (hcW : n ≤ capW) (hcS : 0 < capS)
    (hcB : n + 2 ≤ capB)
    (hbW : (capW = L.capW ∧ bW = L.bW) ∨ ¬ Mem.valid_block m bW)
    (hbS : (capS = L.capS ∧ bS = L.bS) ∨ ¬ Mem.valid_block m bS)
    (hbB : (capB = L.capB ∧ bB = L.bB) ∨ ¬ Mem.valid_block m bB)
    (hWS : bW ≠ bS) (hWB : bW ≠ bB) (hSB : bS ≠ bB) :
    Ok n (L.withWork capW bW capS bS capB bB) := by
  have d := hp.distinct
  rw [Loc.blocks_eq, List.pairwise_append, List.pairwise_append] at d
  obtain ⟨⟨dA, -, dAN⟩, dG, dANG⟩ := d
  have hn0 := hp.n0
  refine { hp with distinct := ?_, capW := hcW, capB := hcB, nlt := by have := hp.nlt; omega }
  rw [Loc.blocks_eq, List.pairwise_append, List.pairwise_append]
  have hnew : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
      [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
       Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg],
      z ≠ bW ∧ z ≠ bS ∧ z ≠ bB := by
    intro z hz
    have hzv := hv z hz
    have hold : z ≠ L.bW ∧ z ≠ L.bS ∧ z ≠ L.bB := by
      rcases List.mem_append.1 hz with hz | hz
      · exact ⟨dAN z hz _ (by simp), dAN z hz _ (by simp), dAN z hz _ (by simp)⟩
      · exact ⟨fun h => dANG _ (List.mem_append.2 (.inr (by simp))) z hz h.symm,
          fun h => dANG _ (List.mem_append.2 (.inr (by simp))) z hz h.symm,
          fun h => dANG _ (List.mem_append.2 (.inr (by simp))) z hz h.symm⟩
    exact ⟨Alloc.ne_new hbW hzv (fun _ => hold.1) (by omega),
      Alloc.ne_new hbS hzv (fun _ => hold.2.1) hcS,
      Alloc.ne_new hbB hzv (fun _ => hold.2.2) (by omega)⟩
  refine ⟨⟨dA, ?_, fun a ha b hb => ?_⟩, dG, fun a ha b hb => ?_⟩
  · simp [Loc.withWork, hWS, hWB, hSB]
  · have := hnew a (List.mem_append.2 (.inl ha))
    simp only [Loc.withWork, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  · rcases List.mem_append.1 ha with ha | ha
    · exact dANG a (List.mem_append.2 (.inl ha)) b hb
    · have := hnew b (List.mem_append.2 (.inr hb))
      simp only [Loc.withWork, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact Ne.symm this.1
      · exact Ne.symm this.2.1
      · exact Ne.symm this.2.2

/-- Caller blocks and tables are none of the blocks the allocations change. -/
theorem PreOk.notDyn {n : Nat} {L : Loc} {m : mem} (hp : PreOk n L) {z : block}
    (hz : z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ∨
      z = Block.naugraphBit ∨ z = Block.naugraphBytecount ∨ z = Block.leftbit)
    (hv : Mem.valid_block m z) : ¬ dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z := by
  have d := hp.distinct
  rw [Loc.blocks_eq, List.pairwise_append, List.pairwise_append] at d
  obtain ⟨⟨-, -, dAN⟩, dG, dANG⟩ := d
  have hG : ∀ g ∈ [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
      Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz], z ≠ g := by
    intro g hg
    rcases hz with hz | hz
    · exact dANG z (List.mem_append.2 (.inl hz)) g (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · rcases hz with rfl | rfl | rfl <;> simp at hg <;>
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hN : ∀ b ∈ [L.bW, L.bS, L.bB], z ≠ b := by
    intro b hb
    rcases hz with hz | hz
    · exact dAN z hz b hb
    · intro h
      exact dANG b (List.mem_append.2 (.inr hb)) z (by rcases hz with rfl | rfl | rfl <;> simp)
        h.symm
  unfold dyn3Set
  rintro (h | h | h | h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h)
  · exact hG _ (by simp) h
  · exact hG _ (by simp) h
  · exact hG _ (by simp) h
  · exact hG _ (by simp) h
  · exact hG _ (by simp) h
  · exact hG _ (by simp) h
  · exact hN _ (by simp) h
  · exact hN _ (by simp) h
  · exact hN _ (by simp) h
  · exact h hv

/-- `Mem` across the allocations, with the new work blocks. -/
theorem Mem.withWork {n : Nat} {m m' : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} (hp : PreOk n L) (hm : Mem m L ctx st aw)
    (hv : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk], Mem.valid_block m z)
    (hu : Unch m m' (dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB))
    {capW capS capB : Nat} {bW bS bB : block}
    (hW : DynAt m' Block.naugraphWorkperm Block.naugraphWorkpermSz 4 capW bW)
    (hS : DynAt m' Block.naugraphWorkset Block.naugraphWorksetSz 8 capS bS)
    (hB : DynAt m' Block.naugraphBucket Block.naugraphBucketSz 4 capB bB) :
    Mem m' (L.withWork capW bW capS bS capB bB) ctx st aw := by
  have nd : ∀ z, z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] →
      ¬ dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z := fun z hz => hp.notDyn (.inl hz) (hv z hz)
  have vbit : Mem.valid_block m Block.naugraphBit := by
    obtain h0 := hm.bit 0 (by decide)
    exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ h0)
  have vbytes : Mem.valid_block m Block.naugraphBytecount := by
    obtain h0 := hm.bytes 0 (by decide)
    exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ h0)
  have vleft : Mem.valid_block m Block.leftbit := by
    obtain h0 := hm.left 0 (by decide)
    exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ h0)
  obtain ⟨cv, hcv⟩ := hm.cnt
  exact
    { graph := ⟨hm.graph.arr.unch hu (nd _ (by simp)), hm.graph.rep⟩
      lab := hm.lab.unch hu (nd _ (by simp))
      ptn := hm.ptn.unch hu (nd _ (by simp))
      nc := hm.nc.unch hu (nd _ (by simp))
      act := hm.act.unch hu (nd _ (by simp))
      actRep := hm.actRep
      cnt := ⟨cv, hcv.unch hu (nd _ (by simp))⟩
      dW := hW, dS := hS, dB := hB
      bit := hm.bit.unch hu (hp.notDyn (.inr (.inl rfl)) vbit)
      bytes := BytecountTable.unch hm.bytes hu (hp.notDyn (.inr (.inr (.inl rfl))) vbytes)
      left := LeftbitTable.unch hm.left hu (hp.notDyn (.inr (.inr (.inr rfl))) vleft) }

/-- The caller blocks, globals and tables `Mem` mentions are valid. -/
theorem Mem.valid_fixed {n : Nat} {m : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} (hm : Mem m L ctx st aw)
    (hv : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk], Mem.valid_block m z) :
    ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
      [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
       Block.naugraphBit, Block.naugraphBytecount, Block.leftbit], Mem.valid_block m z := by
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hv z hz
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Alloc.valid_of_access hm.dW.bpW
    · exact Alloc.valid_of_access hm.dW.bsW
    · exact Alloc.valid_of_access hm.dS.bpW
    · exact Alloc.valid_of_access hm.dS.bsW
    · exact Alloc.valid_of_access hm.dB.bpW
    · exact Alloc.valid_of_access hm.dB.bsW
    · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bit 0 (by decide)))
    · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bytes 0 (by decide)))
    · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.left 0 (by decide)))

/-- `Mem` survives changes outside the caller blocks, the globals and the work blocks in use. -/
theorem Mem.unch {n : Nat} {m m' : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} (hm : Mem m L ctx st aw) {S : block → Prop}
    (hu : Unch m m' S)
    (hS : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
      [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
       Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
       Block.naugraphBit, Block.naugraphBytecount, Block.leftbit], ¬ S z)
    (hW : 0 < L.capW → ¬ S L.bW) (hS' : 0 < L.capS → ¬ S L.bS) (hB : 0 < L.capB → ¬ S L.bB) :
    Mem m' L ctx st aw := by
  obtain ⟨cv, hcv⟩ := hm.cnt
  exact
    { graph := ⟨hm.graph.arr.unch hu (hS _ (by simp)), hm.graph.rep⟩
      lab := hm.lab.unch hu (hS _ (by simp))
      ptn := hm.ptn.unch hu (hS _ (by simp))
      nc := hm.nc.unch hu (hS _ (by simp))
      act := hm.act.unch hu (hS _ (by simp))
      actRep := hm.actRep
      cnt := ⟨cv, hcv.unch hu (hS _ (by simp))⟩
      dW := hm.dW.keep hu (hS _ (by simp)) (hS _ (by simp)) fun hc => Keep.unch hu (hW hc)
      dS := hm.dS.keep hu (hS _ (by simp)) (hS _ (by simp)) fun hc => Keep.unch hu (hS' hc)
      dB := hm.dB.keep hu (hS _ (by simp)) (hS _ (by simp)) fun hc => Keep.unch hu (hB hc)
      bit := hm.bit.unch hu (hS _ (by simp))
      bytes := BytecountTable.unch hm.bytes hu (hS _ (by simp))
      left := LeftbitTable.unch hm.left hu (hS _ (by simp)) }

/-- Only the `code` cell changed: `Mem` holds. -/
theorem Mem.unchCode {n : Nat} {m m' : mem} {L : Loc} {ctx : Ctx n} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} (hok : Ok n L) (hm : Mem m L ctx st aw)
    (hu : Unch m m' (· = L.bk)) : Mem m' L ctx st aw := by
  have d := hok.distinct
  obtain ⟨cv, hcv⟩ := hm.cnt
  exact
    { graph := ⟨hm.graph.arr.unch hu (pw_ne d 0 6 (by decide) (by simp [Loc.blocks])), hm.graph.rep⟩
      lab := hm.lab.unch hu (pw_ne d 1 6 (by decide) (by simp [Loc.blocks]))
      ptn := hm.ptn.unch hu (pw_ne d 2 6 (by decide) (by simp [Loc.blocks]))
      nc := hm.nc.unch hu (pw_ne d 3 6 (by decide) (by simp [Loc.blocks]))
      act := hm.act.unch hu (pw_ne d 5 6 (by decide) (by simp [Loc.blocks]))
      actRep := hm.actRep
      cnt := ⟨cv, hcv.unch hu (pw_ne d 4 6 (by decide) (by simp [Loc.blocks]))⟩
      dW := hm.dW.keep hu (Ne.symm (pw_ne d 6 10 (by decide) (by simp [Loc.blocks])))
        (Ne.symm (pw_ne d 6 11 (by decide) (by simp [Loc.blocks])))
        fun _ => Keep.unch hu (Ne.symm (pw_ne d 6 7 (by decide) (by simp [Loc.blocks])))
      dS := hm.dS.keep hu (Ne.symm (pw_ne d 6 12 (by decide) (by simp [Loc.blocks])))
        (Ne.symm (pw_ne d 6 13 (by decide) (by simp [Loc.blocks])))
        fun _ => Keep.unch hu (Ne.symm (pw_ne d 6 8 (by decide) (by simp [Loc.blocks])))
      dB := hm.dB.keep hu (Ne.symm (pw_ne d 6 14 (by decide) (by simp [Loc.blocks])))
        (Ne.symm (pw_ne d 6 15 (by decide) (by simp [Loc.blocks])))
        fun _ => Keep.unch hu (Ne.symm (pw_ne d 6 9 (by decide) (by simp [Loc.blocks])))
      bit := hm.bit.unch hu (Ne.symm (pw_ne d 6 16 (by decide) (by simp [Loc.blocks])))
      bytes := BytecountTable.unch hm.bytes hu (Ne.symm (pw_ne d 6 17 (by decide) (by simp [Loc.blocks])))
      left := LeftbitTable.unch hm.left hu (Ne.symm (pw_ne d 6 18 (by decide) (by simp [Loc.blocks]))) }

theorem refine_satisfies_of {xi : ExternalCalls} (hT : TrivialPass xi) (hN : NontrivialPass xi)
    {n : Nat} (L : Loc) (ctx : Ctx n) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (aw : Nat → Lib.Integers.int64) :
    Satisfies xi ge (.Internal dense.fn.refine) (refineSpec L ctx lab ptn active numcells aw) := by
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = entryTemps L n ∧ m = m₀) ?_ ?_
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, entryTemps L n, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hp, hm, ⟨kv, hk⟩, hv, hok0, hps, hnc, hcells, hIW, hLS, hIB, -⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [dense.fn.refine.fn_body_eq, body_eq]
    simp only [body]
    have d := hp.distinct
    rw [Loc.blocks_eq, List.pairwise_append, List.pairwise_append] at d
    obtain ⟨⟨dA, dN, dAN⟩, dG, dANG⟩ := d
    have dNG : ∀ b ∈ [L.bW, L.bS, L.bB], ∀ g ∈ [Block.naugraphWorkperm, Block.naugraphWorkpermSz,
        Block.naugraphWorkset, Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
        Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg], b ≠ g :=
      fun b hb g hg => dANG b (List.mem_append.2 (.inr hb)) g hg
    simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at dN dNG
    have hn0 := hp.n0
    have hnl := hp.nlt
    have hMl := hp.Mlt
    refine Alloc.wp_dyn3W (xn := dense.id.n) (xm := dense.id.m) (n := n) (M := L.M)
      (kB := 2 * n + 2) hm.dW hm.dS hm.dB hIW hLS hIB
      (by simp (config := {decide := true}) only [entryTemps, temps_gss])
      (by simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss])
      (by omega) (by omega)
      (fun le' _ h => by
        simp only [Exec.evalExpr, h, typeof, cop, ir_mul, ir_add]; push_cast; rfl)
      rfl (show 2 * n + 2 < 2147483648 by have := hp.nlt; omega) (by decide) (by decide)
      (fun _ => ⟨dNG.1.2.2.1, dNG.1.2.2.2.1, dNG.1.2.2.2.2.1, dNG.1.2.2.2.2.2.1, fun _ => dN.1.1,
        fun _ => dN.1.2⟩)
      (fun _ => ⟨dNG.2.1.1, dNG.2.1.2.1, dNG.2.1.2.2.2.2.1, dNG.2.1.2.2.2.2.2.1, fun _ => dN.2.1⟩)
      (fun _ => ⟨dNG.2.2.1, dNG.2.2.2.1, dNG.2.2.2.2.1, dNG.2.2.2.2.2.1⟩) ?_
    intro le3 m3 capW bW capS bS capB bB hW hS hB hcW hcS hcB hbW hbS hbB hg3 ho3 hu3 hWS hWB hSB
      iW3 iS3 iB3
    have hvG : ∀ z ∈ [L.bg, L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ++
        [Block.naugraphWorkperm, Block.naugraphWorkpermSz, Block.naugraphWorkset,
         Block.naugraphWorksetSz, Block.naugraphBucket, Block.naugraphBucketSz,
         Block.naugraphBit, Block.naugraphBytecount, Block.leftbit, Block.nvCellsArg],
        Mem.valid_block m z := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hv z hz
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Alloc.valid_of_access hm.dW.bpW
        · exact Alloc.valid_of_access hm.dW.bsW
        · exact Alloc.valid_of_access hm.dS.bpW
        · exact Alloc.valid_of_access hm.dS.bsW
        · exact Alloc.valid_of_access hm.dB.bpW
        · exact Alloc.valid_of_access hm.dB.bsW
        · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bit 0 (by decide)))
        · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.bytes 0 (by decide)))
        · exact Alloc.valid_of_access (Mem.load_valid_access _ _ _ _ _ (hm.left 0 (by decide)))
        · exact Alloc.valid_of_access (hcells 0 (by decide))
    have hok : Ok n (L.withWork capW bW capS bS capB bB) :=
      hp.withWork hvG hcW (by have := hp.M1; omega) (by omega) hbW hbS hbB (hWS (by omega) (by have := hp.M1; omega))
        (hWB (by omega) (by omega)) (hSB (by have := hp.M1; omega) (by omega))
    have hm3 := hm.withWork hp hv hu3 hW hS hB
    have hT3 : ∀ k, k ≠ idOf 703 → k ≠ idOf 704 → k ≠ idOf 705 → k ≠ idOf 706 → k ≠ idOf 707 →
        k ≠ idOf 708 → PTree.get k le3 = PTree.get k (entryTemps L n) := ho3
    have hcp3 : PTree.get dense.id.count le3 = some (.Vptr L.bc L.cofs) := by
      rw [hT3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have hn3 : PTree.get dense.id.n le3 = some (.Vint (ir n)) := by
      rw [hT3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    obtain ⟨cv, hcv⟩ := hm3.cnt
    obtain ⟨wv, hwv⟩ := iW3
    obtain ⟨bv, hbv⟩ := iB3
    have d4 := hok.wd
    refine wp_zeroThenW (by omega) hcW hcB hm3.dW.capLt hm3.dB.capLt hcp3 hn3 hcv hwv
      (hm3.dW.ptr (show 0 < capW by omega)) hbv
      (hm3.dB.ptr (show 0 < capB by omega)) d4.bc_bW d4.bc_bB d4.bW_bB (Ne.symm d4.bc_g0) (Ne.symm d4.bW_g0)
      (Ne.symm d4.bB_g0) (Ne.symm d4.bc_g4) (Ne.symm d4.bW_g4) (Ne.symm d4.bB_g4) ?_
    intro le4 m4 ho4 hc4 hw4 hb4 hu4 hk4
    have n3 : ∀ {z : block}, z ≠ L.bc → z ≠ bW → z ≠ bB → ¬ (z = L.bc ∨ z = bW ∨ z = bB) :=
      fun h1 h2 h3 h => by rcases h with h | h | h <;> contradiction
    have hm4 : Mem m4 (L.withWork capW bW capS bS capB bB) ctx (initSt lab ptn active numcells) aw :=
      hm3.frame hok (hu4.mono fun z h => by
          rcases h with h | h | h
          · exact .inr (.inr (.inr (.inl h)))
          · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
          · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
        (hk4 _) (hk4 _) (hk4 _) (hm3.lab.unch hu4 (n3 d4.bl_bc d4.bl_bW d4.bl_bB))
        (hm3.ptn.unch hu4 (n3 d4.bp_bc d4.bp_bW d4.bp_bB))
        (hm3.nc.unch hu4 (n3 d4.bn_bc d4.bn_bW d4.bn_bB))
        (hm3.act.unch hu4 (n3 (Ne.symm d4.bc_ba) d4.ba_bW d4.ba_bB)) hm3.actRep ⟨_, hc4⟩
    have hT4 : ∀ k, k ≠ idOf 703 → k ≠ idOf 704 → k ≠ idOf 705 → k ≠ idOf 706 → k ≠ idOf 707 →
        k ≠ idOf 708 → k ≠ dense.id.i → PTree.get k le4 = PTree.get k (entryTemps L n) :=
      fun k h1 h2 h3 h4 h5 h6 h7 => (ho4 k h7).trans (hT3 k h1 h2 h3 h4 h5 h6)
    have dN0 : L.bW ≠ Block.nvCellsArg ∧ L.bS ≠ Block.nvCellsArg ∧ L.bB ≠ Block.nvCellsArg :=
      ⟨pw_ne hp.distinct 7 19 (by decide) (by simp [Loc.blocks]),
        pw_ne hp.distinct 8 19 (by decide) (by simp [Loc.blocks]),
        pw_ne hp.distinct 9 19 (by decide) (by simp [Loc.blocks])⟩
    have dNc : L.bc ≠ Block.nvCellsArg := pw_ne hok.distinct 4 19 (by decide) (by simp [Loc.blocks])
    have dNW : bW ≠ Block.nvCellsArg := pw_ne hok.distinct 7 19 (by decide) (by simp [Loc.blocks])
    have dNB : bB ≠ Block.nvCellsArg := pw_ne hok.distinct 9 19 (by decide) (by simp [Loc.blocks])
    have hN3 : ¬ dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB Block.nvCellsArg := by
      have vN : Mem.valid_block m Block.nvCellsArg := Alloc.valid_of_access (hcells 0 (by decide))
      rintro (h | h | h | h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h)
      all_goals first | exact absurd h (by decide) | exact h vN | skip
      · exact dN0.1 h.symm
      · exact dN0.2.1 h.symm
      · exact dN0.2.2 h.symm
    -- the list of cells
    have hTn : PTree.get dense.id.n le4 = some (.Vint (ir n)) := by
      rw [hT4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have hTc : PTree.get dense.id.count le4 = some (.Vptr L.bc L.cofs) := by
      rw [hT4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have hTp : PTree.get dense.id.ptn le4 = some (.Vptr L.bp L.pofs) := by
      rw [hT4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have hTl : PTree.get dense.id.level le4 = some (.Vint (ir L.level)) := by
      rw [hT4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss]
    have hpsz : ptn.size = n := hok0.ptnSize
    have hlast : ptn[n - 1]! ≤ L.level := by
      have := hok0.ptnEnd; simp only [initSt] at this; rwa [hpsz] at this
    -- posp = bucket + (n + 2)
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [eval_pospE rfl find_naugraphBucket (hm4.dB.ptr (by show 0 < capB; omega)) hTn (by omega)]
    dsimp only
    generalize hle4p : PTree.set dense.id.posp
      (.Vptr (L.withWork capW bW capS bS capB bB).bB (pospOfs n)) le4 = le4p
    have hp4 : ∀ k, k ≠ dense.id.posp → PTree.get k le4p = PTree.get k le4 := fun k hk => by
      rw [← hle4p]; exact temps_gso _ _ hk
    have hpt4 : PTree.get dense.id.posp le4p = some (.Vptr bB (pospOfs n)) := by
      rw [← hle4p]; exact temps_gss _ _ _
    replace hTn : PTree.get dense.id.n le4p = some (.Vint (ir n)) := by rw [hp4 _ (by decide)]; exact hTn
    replace hTc : PTree.get dense.id.count le4p = some (.Vptr L.bc L.cofs) := by
      rw [hp4 _ (by decide)]; exact hTc
    replace hTp : PTree.get dense.id.ptn le4p = some (.Vptr L.bp L.pofs) := by
      rw [hp4 _ (by decide)]; exact hTp
    replace hTl : PTree.get dense.id.level le4p = some (.Vint (ir L.level)) := by
      rw [hp4 _ (by decide)]; exact hTl
    wp_step; wp_step; wp_step
    refine wp_storeV hc4 (by omega) dense.id.count hTc (ci 0 tint) 0 hn0 rfl rfl
      (tv dense.id.n) n hTn rfl ?_
    intro m4' hcv4 hu4' hk4'
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    generalize hleL : PTree.set dense.id.cell1 (.Vint (Lib.Integers.Int.repr (zOfInt 0)))
      (PTree.set dense.id.prev (.Vint (Lib.Integers.Int.repr (zOfInt 0))) le4p) = leL
    have hoL : ∀ z, z ≠ dense.id.cell1 → z ≠ dense.id.prev → PTree.get z leL = PTree.get z le4p :=
      fun z h1 h2 => by rw [← hleL, temps_gso _ _ h1, temps_gso _ _ h2]
    have hm4' := Mem.setCnt hok hm4 hu4' hcv4
    have hBc : ¬ (L.bc = bB) := fun h => (hok.ne 4 9 (by omega)) h
    have hBp : ¬ (L.bp = bB) := fun h => (hok.ne 2 9 (by omega)) h
    have hcp : ¬ (L.bp = L.bc) := fun h => (hok.ne 2 4 (by omega)) h
    have hb4' := hb4.unch hu4' (Ne.symm hBc)
    have hptL : PTree.get dense.id.posp leL = some (.Vptr bB (pospOfs n)) := by
      rw [hoL _ (by decide) (by decide)]; exact hpt4
    refine wp_linkLoopG (x := dense.id.cell1) (y := dense.id.cell2) (c := 0) (e := n - 1)
      (W := (· = bB))
      (Xm := fun mm p => ArrayAt mm .Mint32 L.bp L.pb (ints ptn) n ∧
        ∃ bv, ArrayAt mm .Mint32 bB 0 bv capB ∧ IntArr bv ∧
          ∀ c', c' < p → CellList.Start ptn L.level c' →
            ∃ e : Nat, bv (n + 2 + c') = .Vint (ir (e : Int)) ∧ CellList.IsEnd ptn L.level c' e)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩ hok hpsz hlast
      (by rw [hoL _ (by decide) (by decide)]; exact hTc) (Nat.zero_le _) (by omega) hlast
      (Nat.le_refl _) (.inl rfl) hBc ?_
      (fun _ _ _ ⟨h1, bv, h2, h3, h4⟩ hu => ⟨h1.unch hu hcp, bv, h2.unch hu (Ne.symm hBc), h3, h4⟩)
      ⟨hm4'.ptn, _, hb4', zeroW_ints, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      ?_ (fun _ _ _ => rfl) rfl ?_ rfl (by rw [← hleL, temps_gss]; rfl)
      (by rw [← hleL, temps_gso _ _ (by decide), temps_gss]; rfl) hcv4
      ((IntArr.ints (fun _ => ir 0)).upd _ _)
      (by rw [dec_upd (by omega)]; exact CellList.SpliceInv.init _ _ _ _ _) ?_
    · intro r Q' le' m'' p _ hpe hstp hxp ho ⟨hparr, bv, hba, hbi, hpo⟩ hk
      have hpn : p < n := by omega
      obtain ⟨hq1, hq2, hq3, hq4⟩ := Spec.cellEnd_spec hpsz hpn hlast
      wp_step
      refine wp_scanEnd (x := dense.id.cell2) (y := dense.id.cell1) (by decide) (by decide) hparr
        (by omega)
        (by rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hTp)
        (by rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hTl)
        hok.levlt hps hxp hq1 hq2 hq3 hq4 ?_
      intro le1 hy1 ho1
      wp_step; wp_step; wp_step
      refine wp_storeW (k := n + 2) hba hm4.dB.capLt (pospOfs_base (n := n) (by omega)) dense.id.posp
        (by rw [ho1 _ (by decide), ho _ (by decide) (by decide) (by decide)]; exact hptL)
        (tv dense.id.cell1) p (by omega) (by show PTree.get _ _ = _; rw [ho1 _ (by decide)]; exact hxp) rfl
        (tv dense.id.cell2) (cellEnd ptn L.level p : Nat) hy1 rfl ?_
      intro m1 hba1 hu1 hk1
      refine hk le1 m1 hy1 ho1 hu1 hk1 ⟨hparr.unch hu1 hBp, _, hba1, hbi.upd _ _, fun c' hc' hs' => ?_⟩
      change c' < cellEnd ptn L.level p + 1 at hc'
      by_cases hcp' : c' < p
      · obtain ⟨e, h1, h2⟩ := hpo c' hcp' hs'
        exact ⟨e, by rw [Logic.upd_ne _ _ (by omega)]; exact h1, h2⟩
      · by_cases hce : c' = p
        · subst hce
          exact ⟨_, Logic.upd_same _ _ _, CellList.isEnd_cellEnd hpsz hlast hpn⟩
        · exfalso
          rcases hs' with h0 | h0
          · omega
          · have := hq4 (c' - 1) (by omega) (by omega); omega
    · intro s1 s2 Q' le' m'' p hx ho hp hW
      have h2 := ho dense.id.n (by decide) (by decide) (by decide)
      rw [hoL _ (by decide) (by decide)] at h2
      apply wp_if_eval
      simp only [Exec.evalExpr, hx, h2, hTn, typeof, cop]
      rw [ir_lt (a := (p : Int)) (b := (n : Int)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
      by_cases h : p < n - 1 + 1
      · rw [if_pos h] at hW; rw [if_pos (by simp; omega)]; exact hW
      · rw [if_neg h] at hW; rw [if_neg (by simp; omega)]; exact hW
    · intro le' m'' ho
      show PTree.get _ _ = _
      rw [ho _ (by decide) (by decide) (by decide), hoL _ (by decide) (by decide)]; exact hTn
    rintro leB mB prevB vB - hvB hiB huB hkB hoB hSpl - ⟨-, bvB, hbaB, hbiB, hpoB⟩
    have hmB : Mem mB (L.withWork capW bW capS bS capB bB) ctx (initSt lab ptn active numcells) aw :=
      hm4'.away hok (huB.mono fun z h => by
        rcases h with h | h
        · exact .inl h
        · exact .inr (.inl h)) (hkB _) (hkB _) ⟨vB, hvB⟩
    obtain ⟨bcB, hbcB, -⟩ := hbiB.arr hbaB
    have hpaB : ArrayAt mB .Mint32 bB (intOfZ (Ptrofs.unsigned (pospOfs n))) (fun j => bvB (n + 2 + j)) n := by
      rw [pospOfs_base (by omega)]; exact hbaB.upper (by omega)
    have hxB : CntList (L.withWork capW bW capS bS capB bB) mB (initSt lab ptn active numcells) :=
      ⟨⟨vB, hvB, hiB,
        CellList.SpliceInv.built (by omega) (by rw [Nat.sub_add_cancel (by omega)] at hSpl; exact hSpl)⟩,
        ⟨_, hpaB, fun c' hc' hs' => hpoB c' (by omega) hs'⟩, hcB⟩
    have huL : Unch m4 mB (fun z => z = L.bc ∨ z = bB) := (hu4'.mono fun _ h => .inl h).trans huB
    have hkL : Alloc.KeepA m4 mB := hk4'.trans hkB
    have hTB : ∀ k, k ≠ idOf 703 → k ≠ idOf 704 → k ≠ idOf 705 → k ≠ idOf 706 → k ≠ idOf 707 →
        k ≠ idOf 708 → k ≠ dense.id.i → k ≠ dense.id.cell1 → k ≠ dense.id.cell2 → k ≠ dense.id.prev →
        k ≠ dense.id.posp →
        PTree.get k leB = PTree.get k (entryTemps L n) := fun k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
      rw [hoB k h8 h9 h10, hoL k h8 h10, hp4 k h11]; exact hT4 k h1 h2 h3 h4 h5 h6 h7
    have hcWB : ¬ (bW = L.bc ∨ bW = bB) := by
      rintro (h | h); exact d4.bc_bW h.symm; exact d4.bW_bB h
    have hplain : Plain n (L.withWork capW bW capS bS capB bB) mB := by
      obtain ⟨cB, hcB', -⟩ := hiB.arr hvB
      have h4 : csize .Mint32 = 4 := rfl
      have hpre : ArrayAt mB .Mint32 bB 0 (fun i => .Vint (bcB i)) (n + 2) :=
        ⟨Int.le_refl _, by have := hbcB.fits; rw [h4] at this ⊢; omega,
          fun j hj => hbcB.load j (by omega), fun j hj => hbcB.writable j (by omega)⟩
      have hup : ArrayAt mB .Mint32 bB (intOfZ (Ptrofs.unsigned (pospOfs n)))
          (fun j => .Vint (bcB (n + 2 + j))) n := by
        rw [pospOfs_base (by omega)]; exact hbcB.upper (by omega)
      exact ⟨⟨cB, hcB'⟩, ⟨fun _ => ir 0, ((hw4.unch huL hcWB).takeW hcW).congr fun j hj => by
          simp [zeroW, hj]⟩, ⟨_, hpre⟩,
        ((hcells.unch hu3 hN3).unch hu4 (n3 (Ne.symm dNc) (Ne.symm dNW) (Ne.symm dNB))).unch huL
          (by rintro (h | h); exact dNc h.symm; exact dNB h.symm), ⟨_, hup⟩⟩
    have hu4B : Unch m3 mB (fun z => z = L.bc ∨ z = bW ∨ z = bB) :=
      hu4.trans (huL.mono fun _ h => h.elim .inl fun h => .inr (.inr h))
    have hk4B : Alloc.KeepA m3 mB := hk4.trans hkL
    clear hm4' hcv4
    have hnc4 : Exec.evalExpr ge empty_env leB mB (.Ederef (pi dense.id.numcells) tint) =
        some (.Vint (ir numcells)) := by
      simp only [Exec.evalExpr, pi]
      rw [hTB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss, Exec.derefLoc,
        Cfrontend.Ctypes.access_mode]
      apply load_array hmB.nc (show 0 < 1 by decide)
      unfold elemOfs
      rw [show csize .Mint32 * ((0 : Nat) : Int) = 0 by simp, Int.add_zero, Loc.withWork, Loc.nb,
        zOfInt_intOfZ]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    rw [Exec.evalExpr, hnc4]
    simp only [typeof, cop, cast_int_long_ir (a := numcells) ⟨by omega, by omega⟩]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    simp only [seqPost, Post.after, E0_append]
    wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr]
    simp only [seqPost, Post.after, E0_append]
    wp_step
    let st₀ : RefineSt n := initSt lab ptn active numcells
    have ht4 : Tmp (PTree.set dense.id.maxpos (.Vint (ir 0)) (PTree.set dense.id.hint (.Vint (ir 0))
        (PTree.set dense.id.split1 (.Vint (Lib.Integers.Int.neg (ir 1)))
          (PTree.set dense.id.longcode (.Vlong (lr numcells)) leB)))) (L.withWork capW bW capS bS capB bB)
        st₀ := by
      constructor <;>
        (simp (config := {decide := true}) only [temps_gso, temps_gss, Loc.withWork, st₀, initSt]) <;>
        (rw [hTB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]) <;>
        (simp (config := {decide := true}) only [entryTemps, temps_gso, temps_gss])
    have hi0 : StInv n (L.withWork capW bW capS bS capB bB) st₀ :=
      { ok := hok0, ptnSmall := hps, ncSmall := by simp [st₀, initSt]; omega
        hint := hn0, maxpos := hn0, code := by simp [st₀, initSt]; omega }
    have hwB : WorkT (L.withWork capW bW capS bS capB bB) mB := by
      have nS : ¬ (bS = L.bc ∨ bS = bW ∨ bS = bB) := by
        rintro (h | h | h)
        · exact d4.bc_bS h.symm
        · exact d4.bW_bS h.symm
        · exact d4.bS_bB h
      exact ⟨Alloc.IntsOk.of_vals (hw4.unch huL hcWB) fun i _ => zeroW_ints i,
        (iS3.unch hu4 nS).unch huL (fun h => nS (h.elim .inl fun h => .inr (.inr h))),
        Alloc.IntsOk.of_vals hbaB fun i _ => hbiB i⟩
    refine wp_mainLoop hT hN hok hcS ⟨aw, hmB, ht4, hi0⟩ ⟨⟨hxB, hplain⟩, hwB⟩ ?_
    intro le5 m5 ⟨aw5, hm5, ht5, hi5⟩ hu5 hkA5 hx5
    have hkn : ¬ dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB L.bk :=
      hp.notDyn (.inl (by simp)) (hv _ (by simp))
    have hkw : ¬ (L.withWork capW bW capS bS capB bB).writesN L.bk := by
      have := hok.distinct
      rintro ((h | h | h | h | h | h | h | h) | h)
      · exact pw_ne this 1 6 (by decide) (by simp [Loc.blocks]) h.symm
      · exact pw_ne this 2 6 (by decide) (by simp [Loc.blocks]) h.symm
      · exact pw_ne this 3 6 (by decide) (by simp [Loc.blocks]) h.symm
      · exact pw_ne this 4 6 (by decide) (by simp [Loc.blocks]) h.symm
      · exact pw_ne this 5 6 (by decide) (by simp [Loc.blocks]) h.symm
      · exact pw_ne this 6 7 (by decide) (by simp [Loc.blocks]) h
      · exact pw_ne this 6 8 (by decide) (by simp [Loc.blocks]) h
      · exact pw_ne this 6 9 (by decide) (by simp [Loc.blocks]) h
      · exact pw_ne this 6 19 (by decide) (by simp [Loc.blocks]) h
    have hk4n : ¬ (L.bk = L.bc ∨ L.bk = bW ∨ L.bk = bB) :=
      n3 (pw_ne hok.distinct 4 6 (by decide) (by simp [Loc.blocks])).symm
        (pw_ne hok.distinct 6 7 (by decide) (by simp [Loc.blocks]))
        (pw_ne hok.distinct 6 9 (by decide) (by simp [Loc.blocks]))
    have hk5 : ArrayAt m5 .Mint32 L.bk L.kb kv 1 := ((hk.unch hu3 hkn).unch hu4B hk4n).unch hu5 hkw
    refine wp_finish hok hm5 ht5 hi5 (kv := kv) hk5 ?_
    intro m6 harr6 hu6 hkA6
    have hpos : 0 < capW ∧ 0 < capS ∧ 0 < capB := ⟨by omega, by have := hp.M1; omega, by omega⟩
    have hnew : ∀ {cap cap' : Nat} {b b' : block}, 0 < cap' →
        ((cap' = cap ∧ b' = b) ∨ ¬ Mem.valid_block m b') → ∀ z, z = b' →
        (0 < cap ∧ z = b) ∨ ¬ Mem.valid_block m z := by
      rintro cap cap' b b' hc (⟨rfl, rfl⟩ | hnv) z rfl
      · exact .inl ⟨hc, rfl⟩
      · exact .inr hnv
    have dW' : ∀ z, z = bW → dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew hpos.1 hbW z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h'))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    have dS' : ∀ z, z = bS → dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew hpos.2.1 hbS z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h')))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    have dB' : ∀ z, z = bB → dyn3Set m L.capW L.bW L.capS L.bS L.capB L.bB z := fun z h => by
      rcases hnew hpos.2.2 hbB z h with h' | h'
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h'))))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h'))))))))
    have hkN : Keep m mB Block.nvCellsArg :=
      (Keep.unch hu3 hN3).trans (hk4B _)
    refine ⟨m6, Nextelement.free_empty m6, by simp, capW, bW, capS, bS, capB, bB, aw5,
      (hm5.unchCode hok hu6).congr rfl rfl rfl rfl, harr6, hcW, by omega, hbW, hbS, hbB,
      hWS hpos.1 hpos.2.1, hWB hpos.1 hpos.2.2, hSB hpos.2.1 hpos.2.2, ?_, fun z hz => ?_, ?_⟩
    · refine ((hu3.mono fun z hz => .inr (.inr (.inl hz))).trans ((hu4B.mono fun z hz => ?_).trans
        (hu5.mono fun z hz => ?_))).trans (hu6.mono fun z hz => .inr (.inl hz))
      · rcases hz with h | h | h
        · exact .inl (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inl (dW' z h)))
        · exact .inr (.inr (.inl (dB' z h)))
      · rcases hz with (h | h | h | h | h | h | h | h) | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr (.inl h)))
        · exact .inl (.inr (.inr (.inr (.inl h))))
        · exact .inl (.inr (.inr (.inr (.inr h))))
        · exact .inr (.inr (.inl (dW' z h)))
        · exact .inr (.inr (.inl (dS' z h)))
        · exact .inr (.inr (.inl (dB' z h)))
        · exact .inr (.inr (.inr h))
    · have hz' : z ∈ [L.bl, L.bp, L.bn, L.bc, L.ba, L.bk] ∨ z = Block.nvCellsArg := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz ⊢
        rcases hz with h | h | h | h | h | h | h
        all_goals first | exact .inr h | exact .inl (by simp [h])
      rcases hz' with hz' | rfl
      · have k3 : Keep m m3 z := Keep.unch hu3 (hp.notDyn (.inl (List.mem_cons_of_mem _ hz'))
          (hv z (List.mem_cons_of_mem _ hz')))
        exact ((k3.trans (hk4B z)).trans (hkA5 z)).trans (hkA6 z)
      · exact (hkN.trans (hkA5 _)).trans (hkA6 _)
    · -- the work arrays and `count` (`refine` writes `*code` last)
      have D6 := hok.distinct
      obtain ⟨cI, hcI⟩ := hx5.1.1.ints
      exact ⟨hx5.2.1.unch hu6 (pw_ne D6 6 7 (by decide) (by simp [Loc.blocks])).symm,
        hx5.2.2.1.unch hu6 (pw_ne D6 6 8 (by decide) (by simp [Loc.blocks])).symm,
        hx5.2.2.2.unch hu6 (pw_ne D6 6 9 (by decide) (by simp [Loc.blocks])).symm,
        cI, hcI.unch hu6 (pw_ne D6 4 6 (by decide) (by simp [Loc.blocks]))⟩

end NautyVerified.Proofs.Refine
