import Track4.Final.Sparse

/-!
# Track 3's sparse theorem

`Track4/Final/Sparse.lean` is track 4's file, unchanged. This module only restates its
end-to-end theorem under track 3's name.
-/

/-- **Track 3's sparse theorem.** On branch `opt/track3`, `Track4.Sparse.sparseElf` is generated
from the track-3 sparse ELF (the assembly-only build of `experiments/verified-opt/track3/build.sh`),
whose sha256 is `elf_sha256.sparse` in `experiments/verified-opt/track3/receipt.json`;
`check_trust.sh` there checks that the bytes in the proof hash to it. -/
theorem Track3.sparse_elf_correct :
    ∃ img, Track4.load Track4.Sparse.sparseElf Track4.Sparse.sparseSplits = .ok img ∧
      Track4.SparseCorrect img Track4.Sp.Fn.Harness.Top.sparseStackNeed :=
  Track4.Final.sparse_elf_correct
