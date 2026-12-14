import Track4.Sparse.Whole
import Track4.Dense.LayoutOpen

/-!
# From a chunk to the whole sparse program

`sparse_chunkWF i` is the layout `sparseLayout` induces on the `i`-th chunk. A proof about the
chunk under it transfers to `sparseProg` (`sparse_eventually`), with the chunk's addresses
translated by `sparse_addrOf_chunk` and its start given by `sparse_chunk_start`. `Chunks.lean`
instantiates these for each chunk.
-/

namespace Track4.Sparse

open Track4.Dense

open Kraken (Layout WellFormedLayout)

set_option maxRecDepth 100000

/-- `sparseLayout`, seen as a layout of `catAll sparseProgs` (the same program). -/
@[instance_reducible]
noncomputable def sparseLayoutCat : WellFormedLayout (catAll sparseProgs) := sparseLayout

/-- The layout of the `i`-th chunk induced by `sparseLayout`. -/
@[instance_reducible]
noncomputable def sparse_chunkWF (i : Nat) (h : i < sparseProgs.length) :
    WellFormedLayout sparseProgs[i] :=
  chunkWF sparseProgs sparseLayoutCat i h

/-- Only the chunk itself must be closed (`eventually_chunk_own`). `hc` defaults to
`sparseProgs_closed`, which `Whole.lean` has when every chunk is closed; the default is
elaborated where `sparse_eventually` is used, so this file does not need it. When some chunk is
open, `Chunks.lean` passes `hc` (`chunkNNN_closed`) for each closed chunk. -/
theorem sparse_eventually (i : Nat) (h : i < sparseProgs.length) {post : MachineState → Prop}
    {init : MachineState}
    (hev : letI := sparse_chunkWF i h; Eventually (step1 sparseProgs[i].toExecutable) post init)
    (hc : Closed sparseProgs[i] := by exact sparseProgs_closed _ (List.getElem_mem _)) :
    Eventually (step1 sparseProg.toExecutable) post init :=
  eventually_chunk_own sparseProgs sparseLayoutCat i h hc post init hev

theorem sparse_addrOf_chunk (i : Nat) (h : i < sparseProgs.length) (k : Nat)
    (hk : k ≤ sparseProgs[i].length) :
    (letI := sparse_chunkWF i h; sparseProgs[i].toExecutable.addrOf k) =
      sparseProg.toExecutable.addrOf (((sparseProgs.take i).map List.length).sum + k) :=
  addrOf_chunk sparseProgs sparseLayoutCat i h k hk

/-- The address of directive `n` of the program. -/
theorem sparse_addrOf (n : Nat) :
    sparseProg.toExecutable.addrOf n =
      sparseImage.exe.startAddr + Int64.ofNat (sparseSizes.take n).sum := by
  rw [← sparseImage_exe]
  simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
  congr 2
  rw [← sparseDecoded_snd, ← List.map_take]
  simp only [sparseImage, ← List.map_take, List.map_map]
  rfl

theorem sparse_chunk_start (i : Nat) (h : i < sparseProgs.length) :
    (sparse_chunkWF i h).start =
      sparseImage.exe.startAddr + Int64.ofNat (((sparseSizeLists.take i).map List.sum).sum) := by
  have hs := start_chunk sparseProgs sparseLayoutCat i h
  have hl : (sparseProgs.take i).map List.length = (sparseSizeLists.take i).map List.length := by
    rw [sparseProgs_eq, sparseSizeLists_eq]
    simp [List.map_take, Function.comp_def]
  rw [hl] at hs
  refine hs.trans ?_
  rw [show (@Kraken.Layout.apply _ _ (catAll sparseProgs) sparseLayoutCat.toLayout) =
    sparseProg.toExecutable from rfl, sparse_addrOf, sparseSizes_eq, take_catAll, sum_catAll]

/-! ## Each chunk on its own

Under `sparse_chunkWF i`, the size of a directive of the chunk is looked up in the whole
program's size list. `sparse_chunk_exe` replaces that layout by `sizedLayout` of the chunk's own
size list, so that proofs about the chunk do not depend on the rest of the program.
-/

theorem sparseDss_length : sparseDss.length = sparseProgs.length := by
  rw [sparseProgs_eq, List.length_map]

theorem sparseSizeLists_length : sparseSizeLists.length = sparseProgs.length := by
  rw [sparseProgs_eq, sparseSizeLists_eq, List.length_map, List.length_map]

theorem sparseDss_getElem_fst (i : Nat) (h : i < sparseProgs.length) :
    (sparseDss[i]'(sparseDss_length ▸ h)).map Prod.fst = sparseProgs[i] := by
  simp only [sparseProgs_eq, List.getElem_map]
  rfl

theorem sparseDss_getElem_snd (i : Nat) (h : i < sparseProgs.length) :
    (sparseDss[i]'(sparseDss_length ▸ h)).map Prod.snd = sparseSizeLists[i]'(sparseSizeLists_length ▸ h) := by
  simp only [sparseSizeLists_eq, List.getElem_map]
  rfl

theorem sparseDss_getElem_sizeOk (i : Nat) (h : i < sparseProgs.length) :
    (sparseDss[i]'(sparseDss_length ▸ h)).all SizeOk = true :=
  List.all_eq_true.mp sparseDss_sizeOk _ (List.getElem_mem _)

theorem sparse_size (m : Nat) (hm : m < sparseDecoded.length) :
    (sparseLayout.toLayout).size m = sparseDecoded[m].2 :=
  sizedLayout_size' sparseDecoded_fst sparseDecoded_snd sparseDecoded_sizeOk m hm

theorem sparse_chunk_size (i : Nat) (h : i < sparseProgs.length) (j : Nat)
    (hj : j < sparseProgs[i].length) :
    (sparse_chunkWF i h).toLayout.size j =
      ((sparseDss[i]'(sparseDss_length ▸ h))[j]'(by
        rw [← List.length_map (f := Prod.fst), sparseDss_getElem_fst]; exact hj)).2 := by
  have hs := size_chunk sparseProgs sparseLayoutCat i h j hj
  have hl : (sparseProgs.take i).map List.length = (sparseDss.take i).map List.length := by
    rw [sparseProgs_eq]
    simp [List.map_take, Function.comp_def]
  rw [hl] at hs
  have hj' : j < (sparseDss[i]'(sparseDss_length ▸ h)).length := by
    rw [← List.length_map (f := Prod.fst), sparseDss_getElem_fst]; exact hj
  have he := getElem?_catAll sparseDss i (sparseDss_length ▸ h) j hj'
  rw [← sparseDecoded_eq] at he
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp he
  refine hs.trans ?_
  rw [show (sparseLayoutCat.toLayout).size (((sparseDss.take i).map List.length).sum + j) =
    (sparseLayout.toLayout).size (((sparseDss.take i).map List.length).sum + j) from rfl,
    sparse_size _ hlt, heq]

/-- The `i`-th chunk, placed by the layout `sparseLayout` induces on it, is the chunk placed at
its start with its own sizes. -/
theorem sparse_chunk_exe (i : Nat) (h : i < sparseProgs.length) (s : Int64)
    (hs : (sparse_chunkWF i h).start = s) :
    (sparse_chunkWF i h).toLayout.apply sparseProgs[i] =
      (sizedLayout s sparseProgs[i] (sparseSizeLists[i]'(sparseSizeLists_length ▸ h))).apply
        sparseProgs[i] :=
  apply_congr _ _ hs fun j hj => (sparse_chunk_size i h j hj).trans
    (sizedLayout_size' (sparseDss_getElem_fst i h) (sparseDss_getElem_snd i h)
      (sparseDss_getElem_sizeOk i h) j _).symm

end Track4.Sparse
