# Track 3 agent brief (common to all agents)

Goal: replace hot dispatched routines of the dense nauty ELF by hand-written x86-64 assembly in the
free region F (0x4098c0..0x40ce15), and prove each against the unchanged contract of its dispatch
slot, under Kraken's semantics, so that `Track3.dense_elf_correct` holds about the new bytes.
Read `track3/ARCHITECTURE.md` (rules 1-4, the loop) and `track3/LEAD-HANDOFF.md` first.
No `sorry`, no `native_decide`, no new axioms (`#print axioms` shows only propext, Classical.choice,
Quot.sound). Callees only through their proved contracts.

## Where things are
- Worktree `/local/home/kmorrsn/nauty-verified.worktrees/opt-track3` (branch `opt/track3`); `T3` below
  means `experiments/verified-opt/track3`, `P` means `experiments/verified-opt/track4/proof`.
- Assembly: `T3/asm/*.s` (gcc output of track 4, maintained); new code only in `T3/asm/t3.s`.
  Build `bash T3/build.sh [OUTDIR]` (default `.lake/verified-opt/track3`; use your own OUTDIR for
  experiments, e.g. `~/track3-scratch/<you>/build`). Decoder check `bash T3/check_decoder.sh`.
  Output check `python3 -I T3/tools/outcheck.py ELF` (149 instances vs the manifest).
  Counts `python3 -I experiments/optimization/counters/counts.py OUT.json dense BASE CAND`
  (user-mode instructions and cycles; base = `.lake/verified-opt/track3/frames/f4234e15/dense`).
- The decoder (trusted, frozen): `P/Track4/Decode.lean`. New assembly may use only its encodings.
- Contracts: `P/Track4/Lib/Refine.lean` (`RefineC.RefineContract`), `P/Track4/Lib/NautyState.lean`
  (`NaugraphAt`, `DynBlock`, addresses), `P/Track4/Fn/DenseDispatch.lean` (the bundle).
- Track 4's proof of gcc's `refine`: `P/Track4/Fn/Refine/*.lean` (17.9k lines; State.lean has the
  segment statements). Kraken: `/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/.lake/kraken`
  (read-only): `Kraken/X64/Semantics.lean`, `Kraken/Tactics.lean` (`kstep`), `Kraken/X64/SysV.lean`.
- HexGraphIso spec: `P/.lake/packages/hex-graph-iso/HexGraphIso/Nauty/Search/Refine.lean`.
- Pure cell-list layer (ported from track 1, compiled here): `NautyVerified/Proofs/Refine/CellList.lean`.
- Other tracks (read-only references): `../opt-track1/c/opt/naugraph.c` (the clist/clpair C),
  `../opt-track2/experiments/hybrid/asm/refine_cells.S` and `Cells*.lean` (Kraken proof of a
  refine pass, layout-generic), `../opt-track2/NautyVerified/Proofs/RefineCells/*.lean`.

## Building Lean
- Make a scratch project: `bash T3/lead/mkscratch.sh <name>` -> `~/track3-scratch/<name>`; it compiles
  the worktree's sources and starts from an already-built `.lake`. `cd` there and
  `lake build Track4.Fn.T3Refine.X` (or `lake env lean F.lean` once imports are built). Never build in
  the worktree's `P` directory. If you add a module under `NautyVerified/`, add its glob to your
  scratch `lakefile.toml` and tell the lead (who adds it to `P/lakefile.toml`).
- Do not rebuild `Track4.Final.Dense` or anything importing `Track4.Dense.All` unless your task says
  so (an hour of machine time).

## Files and commits
- Create files only under the paths your task names. Do not edit committed files outside your
  task; if you need a change, put the exact text in your report. Do not commit (the lead does).
- Scratch only in your scratch project or `~/track3-scratch/<you>`, never `/tmp`. Never overwrite
  result logs: new name per run.

## Binding rules
- Waiting: bounded, non-spinning. `cmd > log 2>&1; echo "EXIT $?" >> log` in the background, then
  `end=$((SECONDS+170)); until grep -q '^EXIT' log || [ $SECONDS -ge $end ]; do sleep 10; done`.
  Never `pgrep`/`pkill`; kill only PIDs you recorded.
- No sub-agents, no forks.
- Context economy: grep declaration names, `sed -n a,bp`; never cat whole proof files or build logs.
- Name clashes: everything is imported together at the end; use your own namespace
  (e.g. `Track3.Refine`), make helpers `private` where possible.
- Unreached branches: a contract covers every branch; discharge a call/branch "not taken" by proof.
- At about 200k tokens of context, write a precise handoff (statements, files, what is proved,
  what remains, pitfalls) to `T3/lead/handoffs/<your-name>.md` and stop; your final message is your
  report to the lead and should say where the handoff is.

## Known Kraken pitfalls (from track 4, `track4/lead/BRIEF.md`)
- After a 32-bit `lea`/`mov` to a 32-bit register, kstep leaves un-normalised terms; normalise right
  after or split the segment. Kernel "deep recursion" after 32-bit lea: end the lemma right after
  it with an `∃ v` post, or `generalize`.
- `kstep 2` over test/cmp + jcc on symbolic values times out: `kstep 1`, name the value, prove it,
  then step the jump. Keep segments short (maxHeartbeats is per declaration).
- `ecancel` panics on left-nested `(A ⋆ B) ⋆ C`: use `sep_ac`/`sep_eqv`.
- An unknown identifier inside a tactic can make elaboration hang: check names first.
- Write the assembly with the proof in mind: 64-bit address arithmetic (no 32-bit wrap in
  pointer/bound compares), no flags read after a shift by `cl` (count 0 leaves flags), simple
  loop shapes with one invariant per loop head.
