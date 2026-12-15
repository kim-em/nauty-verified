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

This file has the specification and the facts about `refine`'s allocations; `refine` is now
a wrapper around the recorded `refine_core`, and `refine_satisfies_of` (`Refine/Wrapper.lean`)
proves it from `refine_core`'s specification (`RefineCore/C/Spec.lean`). The proof of the old
body after its allocations (git e02fa7f8, this file's `refine_satisfies_of`) is the template
of `refine_core`'s.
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
    numcells ≤ n ∧ GSymm ctx ∧ CellsOk m ∧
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

end NautyVerified.Proofs.Refine
