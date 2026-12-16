import Track4.Dense.Whole

/-!
# From a chunk to the whole dense program

`dense_chunkWF i` is the layout `denseLayout` induces on the `i`-th chunk. A proof about the
chunk under it transfers to `denseProg` (`dense_eventually`), with the chunk's addresses
translated by `dense_addrOf_chunk` and its start given by `dense_chunk_start`. `Chunks.lean`
instantiates these for each chunk.
-/

namespace Track4.Dense

open Kraken (Layout WellFormedLayout)

set_option maxRecDepth 100000

/-- `denseLayout`, seen as a layout of `catAll denseProgs` (the same program). -/
@[instance_reducible]
noncomputable def denseLayoutCat : WellFormedLayout (catAll denseProgs) := denseLayout

/-- The layout of the `i`-th chunk induced by `denseLayout`. -/
@[instance_reducible]
noncomputable def dense_chunkWF (i : Nat) (h : i < denseProgs.length) :
    WellFormedLayout denseProgs[i] :=
  chunkWF denseProgs denseLayoutCat i h

theorem dense_eventually (i : Nat) (h : i < denseProgs.length) {post : MachineState → Prop}
    {init : MachineState}
    (hev : letI := dense_chunkWF i h; Eventually (step1 denseProgs[i].toExecutable) post init) :
    Eventually (step1 denseProg.toExecutable) post init :=
  eventually_chunk denseProgs denseLayoutCat denseProgs_closed i h post init hev

theorem dense_addrOf_chunk (i : Nat) (h : i < denseProgs.length) (k : Nat)
    (hk : k ≤ denseProgs[i].length) :
    (letI := dense_chunkWF i h; denseProgs[i].toExecutable.addrOf k) =
      denseProg.toExecutable.addrOf (((denseProgs.take i).map List.length).sum + k) :=
  addrOf_chunk denseProgs denseLayoutCat i h k hk

/-- The address of directive `n` of the program. -/
theorem dense_addrOf (n : Nat) :
    denseProg.toExecutable.addrOf n =
      denseImage.exe.startAddr + Int64.ofNat (denseSizes.take n).sum := by
  rw [← denseImage_exe]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  congr 2
  rw [← denseDecoded_snd, ← List.map_take]
  simp only [denseImage, ← List.map_take, List.map_map]
  rfl

theorem dense_chunk_start (i : Nat) (h : i < denseProgs.length) :
    (dense_chunkWF i h).start =
      denseImage.exe.startAddr + Int64.ofNat (((denseSizeLists.take i).map List.sum).sum) := by
  have hs := start_chunk denseProgs denseLayoutCat i h
  have hl : (denseProgs.take i).map List.length = (denseSizeLists.take i).map List.length := by
    rw [denseProgs_eq, denseSizeLists_eq]
    simp [List.map_take, Function.comp_def]
  rw [hl] at hs
  refine hs.trans ?_
  rw [show (@Kraken.Layout.apply _ _ (catAll denseProgs) denseLayoutCat.toLayout) =
    denseProg.toExecutable from rfl, dense_addrOf, denseSizes_eq, take_catAll, sum_catAll]

/-! ## Each chunk on its own

Under `dense_chunkWF i`, the size of a directive of the chunk is looked up in the whole
program's size list. `dense_chunk_exe` replaces that layout by `sizedLayout` of the chunk's own
size list, so that proofs about the chunk do not depend on the rest of the program.
-/

theorem denseDss_length : denseDss.length = denseProgs.length := by
  rw [denseProgs_eq, List.length_map]

theorem denseSizeLists_length : denseSizeLists.length = denseProgs.length := by
  rw [denseProgs_eq, denseSizeLists_eq, List.length_map, List.length_map]

theorem denseDss_getElem_fst (i : Nat) (h : i < denseProgs.length) :
    (denseDss[i]'(denseDss_length ▸ h)).map Prod.fst = denseProgs[i] := by
  simp only [denseProgs_eq, List.getElem_map]
  rfl

theorem denseDss_getElem_snd (i : Nat) (h : i < denseProgs.length) :
    (denseDss[i]'(denseDss_length ▸ h)).map Prod.snd = denseSizeLists[i]'(denseSizeLists_length ▸ h) := by
  simp only [denseSizeLists_eq, List.getElem_map]
  rfl

theorem denseDss_getElem_sizeOk (i : Nat) (h : i < denseProgs.length) :
    (denseDss[i]'(denseDss_length ▸ h)).all SizeOk = true :=
  List.all_eq_true.mp denseDss_sizeOk _ (List.getElem_mem _)

theorem dense_size (m : Nat) (hm : m < denseDecoded.length) :
    (denseLayout.toLayout).size m = denseDecoded[m].2 :=
  sizedLayout_size' denseDecoded_fst denseDecoded_snd denseDecoded_sizeOk m hm

theorem dense_chunk_size (i : Nat) (h : i < denseProgs.length) (j : Nat)
    (hj : j < denseProgs[i].length) :
    (dense_chunkWF i h).toLayout.size j =
      ((denseDss[i]'(denseDss_length ▸ h))[j]'(by
        rw [← List.length_map (f := Prod.fst), denseDss_getElem_fst]; exact hj)).2 := by
  have hs := size_chunk denseProgs denseLayoutCat i h j hj
  have hl : (denseProgs.take i).map List.length = (denseDss.take i).map List.length := by
    rw [denseProgs_eq]
    simp [List.map_take, Function.comp_def]
  rw [hl] at hs
  have hj' : j < (denseDss[i]'(denseDss_length ▸ h)).length := by
    rw [← List.length_map (f := Prod.fst), denseDss_getElem_fst]; exact hj
  have he := getElem?_catAll denseDss i (denseDss_length ▸ h) j hj'
  rw [← denseDecoded_eq] at he
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp he
  refine hs.trans ?_
  rw [show (denseLayoutCat.toLayout).size (((denseDss.take i).map List.length).sum + j) =
    (denseLayout.toLayout).size (((denseDss.take i).map List.length).sum + j) from rfl,
    dense_size _ hlt, heq]

/-- The `i`-th chunk, placed by the layout `denseLayout` induces on it, is the chunk placed at
its start with its own sizes. -/
theorem dense_chunk_exe (i : Nat) (h : i < denseProgs.length) (s : Int64)
    (hs : (dense_chunkWF i h).start = s) :
    (dense_chunkWF i h).toLayout.apply denseProgs[i] =
      (sizedLayout s denseProgs[i] (denseSizeLists[i]'(denseSizeLists_length ▸ h))).apply
        denseProgs[i] :=
  apply_congr _ _ hs fun j hj => (dense_chunk_size i h j hj).trans
    (sizedLayout_size' (denseDss_getElem_fst i h) (denseDss_getElem_snd i h)
      (denseDss_getElem_sizeOk i h) j _).symm

end Track4.Dense
