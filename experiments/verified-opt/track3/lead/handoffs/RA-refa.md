# RA: `t3_refa` (refine's dispatch wrapper) — handoff

Status: asm DONE (build-1, commit `501e12fd` on `t3/ra` in `~/track3-scratch/wt-ra`). Proof: entry block and the contract composition DONE (commits `f1f4b81e`, L0 `28b4a795`); the grow path `SegGrow` (§5) is NOT proved yet: `dense_t3_refa_spec_of` takes it as a hypothesis.

## 1. Asm (`T3/asm/t3.s`, header comment before `t3_refa` is the authoritative map)

Layout (build-1): t3_refine 0x4098c0, t3_pad0 0x409ffc, t3_targetcell 0x40a000, t3_pad1 0x40a2fd,
t3_isautom 0x40a300, **t3_pad2 0x40a3b0** (own .globl, `.p2align 6`), **t3_refa 0x40a3c0..0x40a505**,
t3_free 0x40a505. `naugraph.s` dispatch_graph: `.quad t3_refine` -> `.quad t3_refa` (.data 0x410098).

| Label | addr | What |
|---|---|---|
| `t3_refa` | 0x40a3c0 | guard as t3_refine's: `movslq 32(rsp),rax; cmp 0x4303b0,rax; ja grow; movslq 24(rsp),r10; cmp 0x4303c0,r10; ja grow; lea 2(rax),r11; cmp 0x4303a0,r11; ja grow`; `jmp t3_refine` (0x40a3ec) |
| `.Lra_grow` | 0x40a3f1 | push rdi rsi rdx rcx r8 r9; sub $8,rsp (rsp = r-56, 16-aligned) |
| (workperm) | 0x40a3fd | rax = n (movslq 88(rsp)); rdx = workperm_sz; `jbe .Lra_ws`; rdx==0 -> `.Lra_wp`; `free(workperm)` |
| `.Lra_wp` | 0x40a421 | rax = n; workperm_sz = rax; rdi = 4n; `call nauty_zalloc`; workperm = rax; rax==0 -> `.Lra_err` |
| `.Lra_ws` | 0x40a44c | same with m (80(rsp)), 0x4303c0/0x4303c8, rdi = 8m (`.Lra_ws1` the alloc) |
| `.Lra_bk` | 0x40a497 | same with n+2 (`lea 2(rax),rax`), 0x4303a0/0x4303a8, rdi = 4(n+2) (`.Lra_bk1`) |
| `.Lra_done` | | add $8,rsp; pop r9 r8 rcx rdx rsi rdi; `jmp t3_refine` |
| `.Lra_err` | 0x40a4fb | `movl $0x40d327,%edi` ("refine", the old .LC2); `call alloc_error` (0x406450) — the old refine's .L88 |

Allocation sequence vs the old refine (0x407d10 .. .L84/.L86/.L89, .L217/.L218/.L222, .L85/.L87/.L90, .L88):
same order (workperm n, workset m, bucket n+2), same tests (unsigned `k > sz`; `sz != 0` -> `free(p)`),
same stores (`sz = k` before the call, `p = rax` after), same callees (`free` 0x401e20,
`nauty_zalloc` 0x402020 with rdi = 4n / 8m / 4(n+2)), same error path (`alloc_error("refine")`).
Differences: n+2 is a 64-bit `lea` of the sign-extended n (gcc: 32-bit `leal` then `movslq`; equal for
n < 2^30); sizes re-read from the caller's stack args after each call instead of a frame slot.
The error path is unreachable under nauty_zalloc's contract (returns p > 0).

Register map of `.Lra_grow` (r = entry rsp): rdi..r9 saved at r-8..r-48, pad r-56; n = 88(rsp),
m = 80(rsp); rax = k, rdx = old size, rdi = callee arg. Hot path writes only rax, r10, r11, flags.
Stack: 56 + 8 (ret) + 24 (nauty_zalloc's Call 24) = 88 bytes of 280 (free: Call 0); t3_refine is
entered at rsp = r with its own 192 bytes. Fits d = 280.
Encodings: movslq, cmp r64,m64 (abs disp32), ja/jbe/je rel8/rel32 inside the chunk, lea, push/pop,
sub/add imm8, mov m64<->r64 (abs disp32), test r,r, call rel32 / jmp rel32 to absolute targets,
mov r32,imm32.

## 2. Tests (build-1)

- ELF `~/track3-scratch/ra/build-1/dense`, sha256 `f4c0817b002111a808e931e002f34a7bf325b858c1c345d6084ceff3119c0f3b`.
- layout_check vs fabe1075: code differs only in 0x40a3b0..0x40a509 (t3_pad2, t3_refa, t3_free's
  nops); .data only 0x410099 (refine slot); plus 1 byte at 0x400028 (ELF header e_shoff low byte:
  the symbol table grew by t3_pad2/t3_refa; section headers are not loaded content).
- decoder (`check_decoder_to.sh`, `~/track3-scratch/ra/dc-1`): 62 regions, 10469 instructions, 0 disagreements.
- outcheck: OK 149/149. randtest vs fabe1075: seeds 1, 2 x 120: 120/120 identical each.
- counts (`~/track3-scratch/ra/counts-1.json`, base fabe1075, base/cand): instructions total 1.0111,
  paired geomean 1.0286; cycles total 1.0064 (23.870 G -> 23.718 G), paired geomean 1.0155.
- perf (cycles:u, 149 inputs, `~/track3-scratch/ra/perf-1.data`): old `refine` absent from the
  profile; t3_refa 0.01%, calloc 0.03%; t3_refine 74.0%, t3_isautom 10.1%, t3_targetcell 9.8%.
- Note: the hot path repeats t3_refine's guard (10 instructions per refine call). Jumping past
  t3_refine's guard (its fast path 0x4098f8, for which `fast_spec` already gives `FastContract`) would save them, but then t3_refa must establish `GuardMem` itself (track the compares); not done.

## 3. Proof: files (all `P/Track4/Fn/T3Refa/`, namespace `Track3.Refa`, built in `~/track3-scratch/ralean`)

L0 regenerated in wt-ra from build-1 (`gen_dense.py`, commit `28b4a795`): 62 chunks; Code00..Code08
textually identical to fabe1075's L0 (generated to `~/track3-scratch/ra/gen-fabe`) but for the
sha header; Code09: chunk057 t3_pad1, chunk058 t3_isautom identical, then chunk059
`[0x40a3b0, 0x40a3c0) t3_pad2`, **chunk060 `[0x40a3c0, 0x40a505) t3_refa`** (83 directives),
chunk061 t3_free. (Code10/Code11.lean in the tree are stale track-4 files, not imported.)

| file | tier | content |
|---|---|---|
| `Prog.lean` | A (Kraken.X64.Syntax only) | `refaProg`, chunk060 as a literal program (chunk2prog.py) |
| `Entry.lean` | A (+ T3Refine.MainLib, PlumbDefs) | `EntryPost`, `e_jmp`, `e_b`, `e_m`, **`entry_spec`** |
| `Contract.lean` | C (+ Plumb, Dense.All) | `chunk060_eq` (decide), `ra_entry`/`ra_grow`/`ra_t3` (addresses), **`dense_entry`**, `Keep`, **`SegGrow`** (def), `RefPost.keep`, `Keep.of_agree`, `Keep.trans`, **`dense_t3_refa_spec_of`** |

Directive indices of refaProg: 0-8 guard, 9 `jmp t3_refine` (target `addrOf 10 + -2865` =
0x4098c0, `ra_t3`), 10 label .Lra_grow (0x40a3f1, `ra_grow`), 11-16 pushes, 17 sub, 18-25
workperm head (21 jbe -> 34, 23 jz -> 26, 25 `call free`), 26 label .Lra_wp, 27-30 (28 store sz,
30 `call nauty_zalloc`), 31 store ptr, 33 jz -> 79; 34 label .Lra_ws, 35-42 (42 `call free`), 43
label .Lra_ws1, 44-47 (47 call zalloc), 48 store, 50 jz; 51 label .Lra_bk, 52-60 (60 call free),
61 label .Lra_bk1, 62-66 (66 call zalloc), 67 store, 69 jz; 70 label .Lra_done, 71 add, 72-77
pops, 78 `jmp t3_refine` (target `addrOf 79 + -3131`); 79 label .Lra_err, 80 movl, 81 call
alloc_error.

## 4. Statements proved

```lean
theorem entry_spec [WellFormedLayout refaProg] (t : MachineData) (vn vM wp bk ws : BitVec 64)
    {F1 F2 F3 F4 F5 : Mem 64 → Prop} (hm : … vn at rsp+32) (hM : … vM at rsp+24)
    (hwp hbk hws : … the three size statics) :
    Eventually (step1 refaProg.toExecutable) (EntryPost t) ⟨t, refaProg.toExecutable.addrOf 0⟩
-- EntryPost t st := Agree t st.data ∧ (st.pc = addrOf 10 + -2865 ∨ st.pc = addrOf 10)
-- (no comparison is tracked: both successors are correct whatever the sizes)
theorem dense_entry (d …) (t) (hpre : RefPre d … ra t) :
    Eventually (step1 denseImage.exe)
      (fun st => Agree t st.data ∧ (st.pc = Int64.ofInt 0x4098c0 ∨ st.pc = Int64.ofInt 0x40a3f1))
      ⟨t, Int64.ofInt 0x40a3c0⟩
def SegGrow (d …) : Prop := ∀ os t, RefPre d … ra t →
    Eventually (Proc.step denseImage)
      (fun σ => σ.exit = none ∧ σ.m.pc = Int64.ofInt 0x4098c0 ∧ σ.os = os ∧ Keep t σ.m.data ∧
        RefPre d … ra σ.m.data)
      ⟨⟨t, Int64.ofInt 0x40a3f1⟩, os, none⟩
-- Keep t s := s.rsp = t.rsp ∧ SavedRegs t s
theorem dense_t3_refa_spec_of (d …) (hgrow : SegGrow d … ra)
    (h3 : RefineContract (Int64.ofInt 0x4098c0) d ctx … R ra) :
    RefineContract (Int64.ofInt 0x40a3c0) d ctx … R ra
```
`#print axioms` (dense_t3_refa_spec_of, entry_spec): propext, Classical.choice, Quot.sound.
No sorry. Key simplification: t3_refine's contract (with its old-refine fallback) holds for
*any* sizes, so neither the hot path nor the grow path has to prove that the guard passes
afterwards; `SegGrow` only needs `RefPre` back (same parameters, `NaugraphAt dnSz dn` with the
new blocks) and `Keep`.

## 5. Remaining: `SegGrow` (plan)

Then the final theorem is
```lean
theorem dense_t3_refa_spec (d) (hd : 280 ≤ d) … (h3 : RefineContract (Int64.ofInt 0x4098c0) d …) :
    RefineContract (Int64.ofInt 0x40a3c0) d … :=
  dense_t3_refa_spec_of d … (seg_grow d hd …) h3
```
Plan for `seg_grow` (model: track 4's `Fn/Refine/{Prologue0,Prologue1,Prologue2,PrologueCall,Prologue}.lean`,
which prove exactly this DYNALLOC1 sequence for the old refine; copy, do not import):
1. Memory (Tier B). With r = rsp at .Lra_grow:
   `GM fr nb X := SavedF r v ⋆ (naugraphR.At nb ⋆ (Owned 40 (r - 88) ⋆ (StackArgs r pact pcode M n ⋆ (Heap ⋆ X))))`
   with `SavedF` the six pushed cells at r-8 … r-48 (values `t.rdi … t.r9 .toInt`), the 40 bytes
   [r-88, r-48) = callee reserve 24 + return slot 8 + pad 8, and the rest of Reserve 280
   (`Owned (d-88) (r-d)`), `RetCell ra r`, RefineMem without NaugraphAt, `Owned 4 pcode`, R and the
   not-yet-visited DynBlocks inside X. Entry conversion from `RefPre` memory: split `Reserve d r`
   (Owned.split) and open `NaugraphAt` as `guard_cells` does.
2. Tier A blocks on `refaProg` (each `Eventually (step1 refaProg.toExecutable) … ⟨s, addrOf k⟩`):
   pushes (10 -> 18: six `push` into the six Owned 8 cells, `sub`; pattern `pr_s0`);
   per stage (3 copies, indices above): head (load n/m via `low4`/StackInt.load at rsp+88/80,
   load sz, `cmp; jbe` -> next stage / `test; jz` -> alloc label / load ptr, `call free` ->
   pc = `addrOf 26 + -34305` etc. with RetCell at r-64), alloc (load n, store sz (naugraphR.store),
   `lea`, `call nauty_zalloc`), post (store ptr from rax, `test; jz` not taken since p > 0:
   `pr_s23` pattern); done (70 -> 78: add, six pops via `BitVec.ofInt_ofBytes_toBytes`, jmp).
   Use `by_cases` on the flags as in `Entry.lean` where the branch does not matter.
3. Tier C: chunk060_eventually' transfer per block (as `dense_entry`), `ProcSpec.call` with
   `Track4.Fn.dense_free_spec` (Call 0) and `Track4.Fn.dense_nauty_zalloc_cells 4 n` / `8 M` /
   `4 (n+2)` (Call 24; `pr_call24`/`pr_ret24`/`pr_call0`/`pr_ret0` pattern), callee addresses
   by `letI := chunk060_layout; decide` (`= denseFree` / `denseNautyZalloc`, i.e. chunk008/017
   entries). Per allocation: absorb the old `DynBlock` into the heap (`Heap.absorb`, Lib/Heap.lean)
   before the call; after it, the `CellsAt k p 0 cap` block gives the new `DynBlock k cap p`
   (`0 ≤ cap`, `p + k*cap ≤ 2^47` from zalloc's post). The `je .Lra_err` are not taken
   (zalloc's p > 0), so alloc_error needs no contract. The sizes: `4n ≤ 2^40`, `8M ≤ 2^40`
   from `RefinePre` (n < 2^30, M < 2^25).
4. `Absent 0x40dba0 512` and `rom` after the calls: `eventually_romInv dense_nautilBit_inRom`
   (Lib/RomInv.lean) on the whole grow Eventually (check `nautilBit = 0x40dba0#64`).
5. Stack: 56 + 8 + 24 = 88 ≤ 280 (`d - 88` bytes of Reserve stay Owned in the frame).

## 6. Rule-2 diff (exact; apply after `seg_grow` lands)

`P/Track4/Lib/NautyState.lean` line 59:
```lean
abbrev refineA : Int := 0x40a3c0  -- track 3: t3_refa (grows naugraph.c's blocks, then t3_refine; the old refine at 0x407d10 is t3_refine's fallback)
```
`P/Track4/Fn/DenseDispatch.lean`: `import Track4.Fn.T3Refa.Contract` (keep `T3Refine.Contract`), and the
refine field of `denseDispatchFull`:
```lean
    (fun ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra =>
      Track3.Refa.dense_t3_refa_spec _ (by decide) ctx g gw M pl pp level pnc pcnt pact pcode
        lab ptn active numcells dnSz dn R ra
        (Track3.Refine.dense_t3_refine_spec _ (by decide) ctx g gw M pl pp level pnc pcnt pact
          pcode lab ptn active numcells dnSz dn R ra
          (by rw [← entry_refine]
              exact Track4.Fn.RefineP.dense_refine_spec _ (by decide) ctx g gw M pl pp level pnc
                pcnt pact pcode lab ptn active numcells dnSz dn R ra)))
```
(docstring line 12: "`refine` from track 3's `dense_t3_refa_spec` (`t3_refa` at 0x40a3c0, which
grows the blocks and jumps to `t3_refine` at 0x4098c0, falling back to the old refine)").
`Fn/Harness/Entry.piece_split` re-decides the .data bytes (slot now 0x40a3c0). Nothing under
Statement* or Final/ changes. The old refine stays in the import graph (t3_refine's fallback).

## 7. Pitfalls

- `subst` on `os' = os` from a `rintro` pattern replaces `os` (use `_` afterwards).
- Generator: use W's `gen/gen_dense.py` (wt-ra's lacks the built decodercheck); it leaves
  `Track4/Dense/.regions.tmp` on failure (delete it).
- The layout diff shows 1 byte in the ELF header (0x400028, e_shoff) because the symbol table grew.
- `push` in kstep needs no `h_mem`: it leaves `dmem := Mem.storeInt t.dmem rsp✝ 8 t.regs.rdi.toBitVec.toInt`
  with `rsp✝` a `let` (= rsp - 8). Pattern for each push: `rename_i vsp`, prove `vsp = r - 8i`
  (zetaDelta + bv_omega), `clear_value vsp; subst`, `generalize hA : Mem.storeInt … = dm`, then
  `Kraken.storeInt_sep _ 8 bs _ _ ⟨h, hl⟩ _` with the bytes from `Owned.elim` of that slot. Keep the
  done cells grouped (`m =⋆ E ⋆ (D ⋆ (Owned 8 next ⋆ C))` -> `Owned 8 next ⋆ ((E ⋆ D) ⋆ C)` by one
  `ac_rfl` rewrite lemma) and `ac_rfl` to `SavedF ⋆ F` at the end. Work in progress (imports,
  `SavedF`, `Slots`, `swap1`, the statement `push_spec`, first step only):
  `~/track3-scratch/ra/Push-wip.lean` (not in the tree; it needs `import Track4.Fn.KStep` and
  `import Kraken.X64.SysV` besides MainLib).

## 8. Status / next steps

1. Prove `seg_grow : SegGrow d …` for `280 ≤ d` (§5), starting from `Push-wip.lean`.
2. Add `dense_t3_refa_spec` (§5) and apply the rule-2 diff (§6); the lead builds Final.
Scratch Lake project `~/track3-scratch/ralean` (srcDir = wt-ra) has everything up to
`Track4.Fn.T3Refa.Contract` built (`lake build Track4.Fn.T3Refa.Contract`, about 1 min).

## RA2 (successor): `SegGrow` proved, `dense_t3_refa_spec` closed, rule 2 applied

Status: DONE. No sorry, no native_decide, no new axioms. `#print axioms` of `seg_grow`,
`dense_t3_refa_spec` and `Track4.Dispatch.denseDispatchFull` (after rule 2): propext,
Classical.choice, Quot.sound. `SegGrow` as RA stated it is proved unchanged.

### Commits on `t3/ra` (`~/track3-scratch/wt-ra`)
- `5487cf29`: Grow{Defs,WS,B,PP,Call}.lean (blocks and stages).
- `0edf5163`: Grow.lean (`seg_grow`, `dense_t3_refa_spec`).
- `4556c683`: the rule-2 diff (Lib/NautyState.lean, Fn/DenseDispatch.lean).

### Files (all `P/Track4/Fn/T3Refa/`, namespace `Track3.Refa`)
| file | tier | content |
|---|---|---|
| `GrowDefs.lean` | A (Prog, T3Refine.MainLib, KStep, Lib.NautyState, SysV) | `GP` (r, vM, vn, M, n), `GP.Ok`, body memory `GM`, callee-entry memory `GC`, states `GB` (rsp = r-56) and `GK` (rsp = r-64, ret at r-64), loads/stores of the statics, `g_cut`, `GB.mono`/`GK.mono`, `g_sx` (movslq of n/M) |
| `GrowWS.lean` | A | `g_ne_zero`; workperm: `g_wh` (18: to 34 / 26 / `free` with ret 26), `g_wa` (26: stores `workperm_sz = n`, to `nauty_zalloc` with rdi = 4n, ret 31), `g_wp` (31: stores the pointer, `je` not taken, to 34); workset `g_sh` (34), `g_sa` (43), `g_sp` (48) |
| `GrowB.lean` | A | bucket `g_bh` (51), `g_ba` (61, size n+2, rdi = 4(n+2)), `g_bp` (67, to 70); `g_add2`, `g_add2'` (the `lea 2(%rax)`) |
| `GrowPP.lean` | A | `SavedF r t` (six cells r-8..r-48 = rdi..r9), `Slots r`, `push_pre`/`push_post`, `savedF_pick`, **`g_push`** (10 to 18), **`g_pop`** (70 to `addrOf 79 + -3131`, rdi..r9 restored, rsp = r) |
| `GrowCall.lean` | C (+ Contract, Free, Calloc) | `gA`, `g_run` (block lemma into the process via `chunk060_eventually'`), call targets `g_cf1..3` (= `denseFree`), `g_cz1..3` (= `denseNautyZalloc`), `g_t3`, `g_grow`; `g_call24`/`g_ret24`/`g_call0`/`g_ret0`, `g_zal`, `g_fre`; `NB3`, `g_drop{W,S,B}` (old block into the heap, `Heap.absorb`), `g_build{W,S,B}` (zero block as the new `DynBlock`); **`g_st1`, `g_st2`, `g_st3`** |
| `Grow.lean` | C (+ Isautom, RomInv) | `g_owned_lt` (copy of `Track3.Refine.owned_lt`, to avoid importing T3Refine.Entry), `g_reserve`, `savedF_slots`, `g_inS`, `g_cast`, `pack_si`, `pack_ng`, **`seg_grow`**, **`dense_t3_refa_spec`** |

### Exact theorems
```lean
theorem seg_grow (hd : 280 ≤ d) :
    SegGrow d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
theorem dense_t3_refa_spec (d : Nat) (hd : 280 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
    (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
    (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (h3 : RefineContract (Int64.ofInt 0x4098c0) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra) :
    RefineContract (Int64.ofInt 0x40a3c0) d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra
```
`seg_grow`'s proof: `RefPre`'s memory is opened (Reserve cut by `g_reserve`; StackInt m/n and
`NaugraphAt` opened with `pr_foc'`+`ecancel`) into `Slots r ⋆ GM P nb (NB3 nb ⋆ Y)`, `Y` being
whatever `ecancel` leaves; the closing direction (`hclose`) is proved in the same anonymous
constructor so it sees `Y`. Run: `g_push`, `g_st1`, `g_st2`, `g_st3`, `g_pop`, all under
`eventually_romInv (RomCells.inRom dense_bitTbl)` (bitTbl = 0x40dba0; note `nautilBit` is 0x40d9a0,
not the address in `RefinePre`). The old blocks are absorbed into `Heap` (no `Junk` needed).

### Rule-2 diff (applied, commit `4556c683`)
Exactly §6 above, with one change: DenseDispatch imports **`Track4.Fn.T3Refa.Grow`** (where
`dense_t3_refa_spec` lives), in addition to `Track4.Fn.T3Refine.Contract`.

### Builds (`~/track3-scratch/ralean`)
- `lake build Track4.Fn.DenseDispatch Track4.Fn.Harness.Entry` after the NautyState change: 961 s
  wall (NautyState rebuilds ~280 modules). Per-module times there: NautyState 7.4 s, GrowDefs 1.8 s,
  GrowWS 4.2 s, GrowB 3.8 s, GrowPP 4.4 s, Contract 2.1 s, GrowCall 4.0 s, Grow 3.0 s,
  DenseDispatch 1.7 s (OK), T3Refine.ContractGuard 27 s, Refine.Prologue1 83 s.
  Log: `~/track3-scratch/ra2/rule2-build1.log`.
- **`Track4.Fn.Harness.Entry` FAILS** (`piece_split`, `decide` proves it false), and not because
  of t3_refa: L0 (`Dense/Pieces02.lean`, from ELF f4c0817b) has the dispatch vector
  `isautom 0x40a300 (t3_isautom), testcanlab 0x407a30, updatecan 0x407be0, refine 0x40a3c0,
  refine1 0x4087e0, cheapautom 0x4090d0, targetcell 0x40a000 (t3_targetcell), …`, while wt-ra's
  NautyState still has `isautomA = 0x4078a0`, `targetcellA = 0x4091b0`. The refine slot now matches.
  The rule-2 diffs of t3_targetcell and t3_isautom (not on `t3/ra`) are needed too; then
  `piece_split` should hold (it failed before RA2's change as well).
- Not built: Track4.Final.Dense (lead).

### Pitfalls
- A mistyped address in a block's post (e.g. `A 43 + -34305` instead of `-34384`) does not give a
  type error: the elaborator times out at `whnf` at the declaration. Check addresses first.
- Text substitution between stages: `"A 34"` matches inside `"gA 34"`; substitute carefully.
- The first `push` needs no `h_mem` case (kstep finds the bytes); the next five do (the address is
  `(rsp - 8) - 8`, not syntactically `r - 16`): `case h_mem => exact sep_at_eq hb (by simp
  (config := {zetaDelta := true}) only <;> bv_omega)`, then `kstep 0`.
- `test %rdx,%rdx` leaves a `let v` and a non-let Bool (`af`): `rename_i v _; clear_value v`, then
  `by_cases hz : (v == BitVec.zero 64) = true`. The `jbe` after `cmp` is `if (st.cf || st.zf) = true`.
- `movslq` store value appears as `(ofNat 64 (ofNat 64 x.toNat).toNat).toInt`: `simp only
  [ofNat_toNat_bv]` first, then `g_sx`.
- `ecancel` panics on goals with left-nested `⋆` and fails on `… ⋆ emp` / literal `r + 24` vs
  `r + 24#64`: right-associate (`simp only [sep_assoc]`), `simp only [sep_emp] at h`, rewrite the
  literals by `rfl`, then `exact g_cast h (by ac_rfl)`.
- `g_wp`'s bound must be `p ≤ 2^47` (from `p + 4n ≤ 2^47` with n possibly 0 in `GP.Ok`).
- `lake env lean` loops: pass `timeout` > 120 s to the Bash tool or the wait is cut.
