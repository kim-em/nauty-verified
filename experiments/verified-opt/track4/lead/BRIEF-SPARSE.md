# Track 4 sparse: addendum to BRIEF.md (read BRIEF.md first)

- Goal: `SparseCorrect sparseImage stackNeed` for the sparse ELF (sha256 867f7cd0…8875).
- Design: lead/SPARSE-DESIGN.md (strategy P': script port plus a sparse model layer keeping the
  dense lemma names). Statements of the sparse dispatch contracts: proof/Track4/Lib/SparseDispatch.lean.
- L0: proof/Track4/Sparse/ (namespace Track4.Sparse: `sparseProg`, `sparseImage`, `chunkNNN`,
  `sparse_load`). Chunk map: lead/chunkmap.txt. Chunks 000-043 are the same functions with the
  same directive counts as dense (global index = dense - 2 for 001-043); 044-069 are sparse-only.
- Ports of dense-specific modules live at proof/Track4/Sp/<same relative path>, namespace
  `Track4.Sp.<…>`, made by gen/port_sparse.py (see its header). Never edit a ported file's dense
  original. New sparse-only functions: proof/Track4/Sp/Fn/<Name>.lean (or a directory).
- Disassembly: ~/track4-scratch/lead/sparse.dis (dense: dense.dis).
- Scratch: `SEED=spL0 /local/home/kmorrsn/nauty-verified.worktrees/opt-track4/experiments/verified-opt/track4/lead/mkscratch2.sh <name>`
  gives ~/track4-scratch/<name> with the dense build, the sparse L0 and the model modules built.
- When a file builds with no sorry, append `<agent>: <path> builds, no sorry` to
  ~/track4-scratch/lead/sparse/ready.log (the lead commits from it). Report to the lead (your
  final message), not to the main session.
- Handoffs: ~/track4-scratch/lead/handoffs/HANDOFF-sp-<track>.txt.
- Model: HexGraphIso's sparse search (`Hex.GraphIso.Nauty.Sparse`, `Generic.node` at
  `Sparse.policy`); CompCert-free Clight model modules importable from NautyVerified:
  Proofs.Sparse.{Refine.Model, Refine.Count.Model, Refine.Nontrivial.Model, Refine.Nontrivial.Scan,
  Refine.Trivial.Model, Bestcell.Model, Bestcell.Cells, Distvals.Model, Testcanlab.Rows}. The
  Clight proofs (NautyVerified/Proofs/Sparse/*, Proofs/Dispatch/Sparse/*) show the decomposition
  of each C function; copy CompCert-free statements, never import CompCert modules.
