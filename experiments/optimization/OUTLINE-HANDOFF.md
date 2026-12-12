# Handoff to track 2: refine's nontrivial cell loop, outlined

Track 1 is not pursuing this change. It is a cycle loss under CompCert, and the function is
now track 2's (manager decision, December 2026). Nothing here is proved.

- **Source generator:** `c_source.cells_out_source(original, struct_place="local", base=None)`
  in `experiments/optimization/c_source.py`, added in commit 3a13e74 on `opt/track1`.
  - Candidates `cellsout` (struct in refine's frame) and `cellsoutg` (static struct) are
    built on trivout3a, which is `c/opt/naugraph.c`.
  - `cellsonlyg` is the static-struct version built on window2.
  - Build one with
    `python3 explore.py /tmp/CompCert OUT -I ../../.lake/guard-headers --variant dense --candidate cellsout --baseline BASE --bench x --cpu 0 --build-only`.
- **Interface:** `static void refine_cells(struct nv_cells *a)`. `struct nv_cells` holds `g`,
  `lab`, `ptn`, `numcells`, `count`, `active`, `workset`, `bucket`, `workperm`, `level`, `m`,
  `n`, `wlo`, `wn`, `hint`, `maxpos` and `longcode`.
  - The callee loads the fields into locals named as in refine, runs refine's loop text
    unchanged, and stores `longcode`, `hint` and `maxpos` back.
  - In this variant the loop still reads `workset`, `bucket` and `workperm`, and the `bit[]`
    and `bytecount[]` tables, through naugraph.c's statics. Track 2's no-global-table
    requirement means reading the arrays through the struct and replacing the table lookups.
- **Measurements and design notes:** in `TRACK1.md`, section "Outlining refine's nontrivial
  cell loop (measured, not proved)", committed in 1dd982a and 8a0a149. That section gives:
  - the cycle counts;
  - the spec shape: `NontrivialPassAt` behind a call, with a frame for the struct block;
  - what track 2's pure-contents certificate adds on top.
- **Proof pieces to reuse:**
  - `Proofs/Refine/CellN.lean` (`cellNG`) and `Proofs/Refine/NontrivialN.lean`, for the loop
    in the D0 dialect;
  - `Proofs/Refine/TrivialCall.lean`, for the pattern of a callee whose temporaries match
    refine's;
  - the SWAR proof modules behind `c_guard.py --swar-lemmas`, for a table-free popcount.
