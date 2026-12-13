# Track 4 function-contract brief (common to all agents)

Note: the machine rebooted at 03:33 on 2026-12-13 and /tmp was wiped. Never put anything in /tmp.
Lead files are in /home/kmorrsn/track4-scratch/lead: this brief, handoffs/HANDOFF-*.txt (recovered from transcripts: each
entry is the raw command an agent ran to append it), dense.dis (objdump -d of the dense ELF, sha
99bb6608...), scripts/mkscratch.sh.

Goal of the project: a Lean proof, under Kraken's x86-64 semantics, that the exact gcc-compiled
dense nauty ELF is correct end to end. You prove contracts for a disjoint set of its functions.
No `sorry`, no `native_decide`, no new axioms (`#print axioms` must show only propext,
Classical.choice, Quot.sound). No hypotheses that assume what a callee or the code does: callees
are used only through their proved contracts.

## Where things are
- Worktree: /local/home/kmorrsn/nauty-verified.worktrees/opt-track4 (branch opt/track4). Proof sources: experiments/verified-opt/track4/proof/Track4/.
  You may create files only under the paths your task names, and edit the uncommitted files your
  task names. Do not edit committed files; if you need a change, message the lead with the exact
  text. Do not commit (the lead commits). Do not touch .lake/kraken* or other worktrees.
- Build in a scratch Lake project under ~/track4-scratch (existing, already built: agK4, agL2, agN3,
  agO3; or `/home/kmorrsn/track4-scratch/lead/scripts/mkscratch.sh <name>`). `cd` there and `lake build Track4.Fn.X.Y` (it
  compiles the worktree's sources into its own .lake), or `lake env lean <file>` for a fast
  single-file check once imports are built. Never build inside the worktree's proof/ directory.
  Keep all logs and scratch files in your scratch project, never in /tmp.
- Commit-safety: the lead commits proved pieces often. Tell the lead (SendMessage) as soon as a
  file builds with no sorry, so a crash loses little.
- Kraken (semantics, tactics, examples): /local/home/kmorrsn/nauty-verified.worktrees/opt-track4/.lake/kraken (read-only). Kraken/X64/Semantics.lean,
  Kraken/Tactics.lean (`kstep`), Kraken/X64/SysV.lean, Kraken/SeparationMem.lean.
- Disassembly of the dense ELF: /home/kmorrsn/track4-scratch/lead/dense.dis. C sources: experiments/verified-opt/track4/
  freestanding.c and the nauty sources (see build.sh). gcc 11.5 -O4 -mpopcnt -DWORDSIZE=64, MAXN=0.

## What exists
- Track4/Dense/Program.lean, Chunks.lean: `denseProg`, per chunk `chunkNNN`, `chunkNNN_addrOf`,
  `chunkNNN_eventually`, `chunkNNN_layout`. Track4/Contract.lean: `ProcSpec`, `ProcSpec.call`.
  Track4/Lib/Nauty.lean: `call_step1`, `call_proc`, `load_rom`, `RomCells`. Lib/Cells.lean:
  `CellsAt`. Lib/Heap.lean, Lib/RomInv.lean (`RomInv`, `ProcSpec.romInv`), Lib/NautyState.lean
  (statics regions, `SLoc`, `SLoc.Ok` incl. `pAlt`, `wsLt`, `bssOf`, `DynBlock`, `AutosAt`),
  Lib/NautyTop.lean (`nautyContract`), Fn/Search/Spec.lean (`nodeSpec`, `NodesAt`, `nodes_spec`,
  `ChainOk M`, `emitStack = 80`), Fn/Search/Emit.lean (emission lemmas), Fn/Search/Sweep.lean.
  Fn/DenseDispatch.lean (`denseDispatchFull`), Fn/EmitGenerator.lean (`dense_userautom`),
  Fn/NvRead.lean, Fn/NvWrite.lean (`dense_nv_write_spec`), Fn/Harness/* (main, densenauty, Top).
- Callee contracts: memset, memcpy, malloc, calloc, nauty_zalloc(_cells), free, nextelement,
  cheapautom, isautom, orbjoin, shortprune, longprune, permset, fmptn, breakout, fmperm,
  testcanlab, updatecan, doref, targetcell, maketargetcell, refine, refine1, exit, nv_read,
  nv_write, the freedyn functions, nautil_check, naugraph_check, densenauty.
- Mathematical specs: /local/home/kmorrsn/nauty-verified.worktrees/opt-track4/NautyVerified/ (only the lakefile.toml NautyVerified globs are
  importable; copy CompCert-free statements verbatim into your own file otherwise).

## Report
Theorem names and statements (main ones), files, axiom audit, and design issues.

## Binding rules
- Unreached calls/branches: a contract covers every branch. A call to a function without a
  contract must be discharged inside your contract by proving its guard is not taken, from
  precondition facts. Never assume "not called" as a premise. List each site and its lemma. The
  ledger is experiments/verified-opt/track4/STATUS.md (the lead keeps it).
- Waiting: wait only on the build's own PID (`cmd > log 2>&1 & pid=$!; wait $pid`) or on a marker the
  command writes (`cmd > log 2>&1; echo "EXIT $?" >> log`, then wait for `^EXIT`). Never wait on
  `^real` or on `pgrep` of any kind. Always bound loops (`end=$((SECONDS+600)); until ...`).
- Never run `find` over `/` or follow symlinks across the filesystem.
- Concurrency: at most about 6 live sub-agents in total. Do not start forks or sub-agents.
- Context economy: read only what you need (grep declaration names, `sed -n a,bp`); never cat
  whole proof files or build logs; extract disassembly ranges; build only your module.
- Name clashes: Track4.lean imports everything; do not reuse existing lemma names; make helpers
  `private` or put them in your own namespace.
- `bv_decide` only if `#print axioms` stays clean.
- When your context reaches about 200k tokens, append a precise handoff to
  /home/kmorrsn/track4-scratch/lead/handoffs/HANDOFF-<track>.txt and stop.

## Known kstep pitfalls
- After a 32-bit `lea` or `mov` to a 32-bit register, kstep leaves un-normalised terms; normalise
  right after (`simp only [address_size, ...]`, rewrite to a literal), or split the segment.
- `kstep 2` over test/cmp + jcc times out when the tested value is symbolic: `kstep 1` the test;
  `rename_i vt _`; prove vt's value; `clear_value vt; subst`; `simp only` flags; `kstep 1` the jump.
  Keep segments short: maxHeartbeats is per declaration.
- Give implicit value arguments explicitly in `rw [lemma (v := ...)]`.
- `shl $3`: substitute 3 for the count, then simp `3 == 0`, `3 == 1`, `Nat.reduceLT`, `ite_true`.
- On continuations holding addrOf targets use `rw [if_pos h] at hk ⊢`, not `simp only [h, ite_true]`.
- `ecancel` panics on left-nested `(A ⋆ B) ⋆ C`: `exact sep_ac (by ac_rfl) h` / `sep_eqv`.
- Chunk address equations: Fn/Nauty/Addr.lean's `aval` pattern, not `decide`.
- Two global AVX kspecs (Shortprune, KStep): use `use_prune_avx` (Fn/TargetcellCore.lean).
- An unknown identifier inside a tactic can make the elaborator hang: check names first.

## Kernel pitfall (N10, L10)
After a 32-bit `lea`, further steps or multi-field `rfl` posts in the same lemma can make the kernel report
"deep recursion detected". End the lemma right after the lea with a post `∃ v, st.data = {s with regs := {s.regs with rax := v}}`
(see Fn/Nauty/Root1.lean `g512`) or `generalize` the value to a free variable (Othernode/BetterEntry.lean). Avoid `decide`/`rfl`
on `BitVec.ofNat 64 (2^64-1)` forms.
