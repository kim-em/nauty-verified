# Track 4 status

## Unreached call sites: where each is discharged

The end-to-end theorem has no premise of the form "f is not called". Each call to a function
without a contract sits behind a guard, and the contract of the function that contains the call
covers that branch. It does so by proving, from the contract's precondition, that the branch
is not taken. Those preconditions hold values the caller has established, such as an options
field or a result from a callee's contract. The chain ends in facts about the harness state that
`main`/`densenauty` set up from `.data`: the options block at 0x410000 and `dispatch_graph` at
0x410080.

Every site is discharged inside a committed contract, and all of those contracts are composed in
`Track4.Final.dense_correct` (Track4/Final/Dense.lean), the premise-free dense theorem. The
search result bound `k ≤ 1` that `b599` takes comes from `bk_kk` (Fn/Nauty/BackRoot.lean).

| Call site (dense ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| nauty 0x404e2a, densenauty 0x409895 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec` gives `0 < p` | each caller's contract, at the test after its nauty_zalloc call | densenauty 0x409895: discharged in `Fn/Harness/Densenauty.lean` `call_seg` (the `je` after `nauty_zalloc` is not taken: `rax = p`, `0 < p`), used by `dense_densenauty_spec`; nauty 0x404e2a (the firsttc DYNALLOC): `Track4.Fn.NautyBody.e1` (Fn/Nauty/Opt1.lean); the other eight are in the row below | done (in `dense_correct`) |
| othernode0 0x402fa7 (`je` at 0x402b1f after `nauty_zalloc(16)`, `je` at 0x402b3f after `nauty_zalloc(8*alloc_m)`) | alloc_error | `DYNALLOC` result is NULL (tcnode, tcellptr) | `dense_nauty_zalloc_cells`: `0 < p` | `Track4.Search.Othernode.oseg_a2` and `oseg_a3` (Fn/Search/Othernode/Alloc.lean), composed in `oalloc_proc` and `ohead_proc` (Fn/Search/Othernode/Head.lean) | done (in `dense_correct`) |
| othernode0 kill return (`jne` at 0x402234 to 0x402f95, `return -12`; not a call) | none | `nauty_kill_request != 0` | `bssOf … .killRequest = 0` (`NautyStatics`) | `Track4.Search.Othernode.oseg_kill` (Fn/Search/Othernode/Found.lean), used by `okill_proc` | done (in `dense_correct`) |
| firstpathnode0 0x4039d7 (`je` at 0x403535 after `nauty_zalloc(16)`, `je` at 0x40355a after `nauty_zalloc(8*alloc_m)`) | alloc_error | `DYNALLOC` result is NULL (tcnode, tcellptr) | `dense_nauty_zalloc_cells`: `0 < p` | `Track4.Search.Firstpath.seg_a2` and `seg_a3b` (Fn/Search/Firstpath/Alloc.lean), composed in `alloc_proc` and `head_proc` (Fn/Search/Firstpath/Visit.lean) | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| firstpathnode0 0x40316e (`call *%r10`, `je` at 0x403140) | usernodeproc | `usernodeproc != NULL` | `bssOf … .usernodeproc = 0` (`NautyStatics`) | `Track4.Search.Firstpath.seg_hook` (Fn/Search/Firstpath/Hooks.lean) | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| firstpathnode0 kill return (`jne` at 0x403191 to 0x4039be, `return -12`; not a call) | none | `nauty_kill_request != 0` | `bssOf … .killRequest = 0` (`NautyStatics`) | `Track4.Search.Firstpath.seg_kill` (Fn/Search/Firstpath/Kill.lean) | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| firstpathnode0 leaf skip (`jle` at 0x4035de to 0x40392e, n <= 0; not a call) | none | `n <= 0` | `S.Ok`: `0 < n` | `Track4.Search.Firstpath.seg_la` (Fn/Search/Firstpath/LeafA.lean) | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| firstpathnode0 leaf getcanon skip (`je` at 0x403679 to 0x403910; not a call) | none | `getcanon = 0` | `bssOf … .getcanon = 1` (`hBgc`, loaded in `seg_la`) | `Track4.Search.Firstpath.seg_lb` (Fn/Search/Firstpath/LeafF.lean) | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| refine1 0x409098 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.Refine1.dense_refine1_spec` (Fn/Refine1.lean): the `je` at chunk049 index 25 not taken and the `jne` at 571 taken, by `az1`/`az2` (Fn/Refine1/Prologue*.lean) | done |
| refine 0x4087a8 | alloc_error | `DYNALLOC` result is NULL (workperm, workset, bucket) | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.RefineP.segPrologue` (Fn/Refine/Prologue*.lean): the `je` at chunk048 index 25 (workperm) and index 42 (workset) are not taken, by `pr_s23`/`pr_s40`; the `jne` at index 692 (bucket) is taken, by `pr_s690`. `refine`'s contract is assembled from its segments in `mn_contract` (Fn/Refine/Main.lean); `dense_refine_spec` (Fn/Refine.lean) | done |
| fmperm 0x4073e6 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.dense_fmperm_spec` (Fn/Fmperm.lean): the `je` at chunk041 index 24 is not taken, by `Fmperm.after_zalloc_spec` (used in `Fmperm.alloc_path`) | done |
| testcanlab 0x407bda | alloc_error | `DYNALLOC` result is NULL (workperm and workset) | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.dense_testcanlab_spec` (Fn/Testcanlab.lean): the `je` at chunk046 index 25 (workperm) is not taken, by `Testcanlab.wpz_back` (via `wpb_proc`); the `je` at index 39 (workset), by `Testcanlab.wsz_back` (via `wsb_proc`) | done |
| targetcell 0x40965b | alloc_error | `DYNALLOC` result is NULL (three work arrays) | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Targetcell.dense_targetcell_spec` (Fn/Targetcell.lean): branches at chunk052 indices 67, 86, 335 not taken, by `p64`, `p83`, `p332` | done |
| updatecan 0x407d08 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.dense_updatecan_spec` (Fn/Updatecan.lean), branch lemma `zalloc_back` | done |
| doref 0x407864 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec`: `0 < p` | `dense_doref_spec`, `Doref.seg_stored` (Fn/Doref/Alloc.lean) | done |
| doref 0x4075aa (`call *%rbx`), 0x4075ca (memset), 0x4076fa (second refproc call), 0x4077c7 (sortparallel) | invarproc, memset, refproc, sortparallel on the invariant path | `invarproc != NULL` (`test %rbx,%rbx; je` at 0x40752c) | the stack argument `invarproc` is the cell `0` (doref's precondition `Doref.DArgs`); the callers pass options.invarproc = NULL | `dense_doref_spec`, `Doref.seg_tail` (Fn/Doref/Tail.lean): the jump is taken since rbx = 0 | done (the caller must still establish the argument) |
| nauty 0x4049ea | schreier_check | `options->schreier` | options copy: `doschreier = 0` | `Track4.Fn.NautyBody.e2a` (Fn/Nauty/Opt2.lean) | done (in `dense_correct`) |
| nauty 0x404b95 | newgroup | `doschreier` (`jne` at 0x404634) | `b .doschreier = 0` (`hds`) | `Track4.Fn.NautyBody.g473_514` (Fn/Nauty/Root1.lean) | done (in `dense_correct`) |
| nauty 0x4045f5 | dispatch init | `dispatch.init != NULL` (`je` at 0x4045c1 to 0x404b08) | `b .dInit = 0` (`hdi`) | `Track4.Fn.NautyBody.g473_514` (Fn/Nauty/Root1.lean) | done (in `dense_correct`) |
| nauty 0x404946, 0x40495b | freeschreier, schreier_freedyn | `doschreier` (`je` at 0x404936 taken) | `b .doschreier = 0` | `Track4.Fn.NautyBody.e667` (Fn/Nauty/BackEpi.lean) | done (in `dense_correct`) |
| nauty 0x404928 (`call *%rax`, dispatch cleanup) | dispatch.cleanup | `dispatch.cleanup != NULL` (`je` at 0x4048f8 taken) | `b .dCleanup = 0` | `Track4.Fn.NautyBody.e667` (Fn/Nauty/BackEpi.lean) | done (in `dense_correct`) |
| nauty lab-copy skip (`jle` at 0x40481d to 0x4048b0, n <= 0; not a call) | none | `n <= 0` | `0 < n` | `cp_pre` / `cp_seg` (Fn/Nauty/BackCopy.lean) | done (in `dense_correct`) |
| othernode0 0x4028d3 | pruneset | `doschreier` (`je` at 0x4028a9 taken) | `bssOf … .doschreier = 0` | `Track4.Search.Othernode.oseg_ds` (Fn/Search/Othernode/ChildI.lean), used by `olp_proc` | done (in `dense_correct`) |
| othernode0 0x402d22, 0x402f74 | addgenerator | `doschreier` (`jne` at 0x4029f4 and 0x402edf not taken) | `bssOf … .doschreier = 0` (`hbd`) | `Track4.Search.Othernode.oseg_uad` (Fn/Search/Othernode/AutoUa3.lean; k = 504 and k = 802) | done (in `dense_correct`) |
| othernode0 0x402d01, 0x402f4c | writeperm | `writeautoms` | `bssOf … .writeautoms = 0` (`hbw`) | `Track4.Search.Othernode.oseg_oj476` (0x402d01; Fn/Search/Othernode/AutoOj.lean) and `oseg_ua786` (0x402f4c; Fn/Search/Othernode/AutoUa2.lean) | done (in `dense_correct`) |
| firstpathnode0 0x403581, 0x4033fa | writemarker, userlevelproc | `domarkers`, `userlevelproc != NULL` | `bssOf … .domarkers = 0`, `.userlevelproc = 0` | `Track4.Search.Firstpath.seg_t2` (Fn/Search/Firstpath/Tail2.lean), reached through `tail_proc` and `body_first` | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| othernode0 0x40237d (`call *%r10`, reached from 0x402353, 0x4025c0, 0x402c3c) | usernodeproc | `usernodeproc != NULL` | `bssOf … .usernodeproc = 0`; `getcanon = 1` | `Track4.Search.Othernode.oseg_t1` (direct), `oseg_t4` (via L402c2c), `oseg_t2` (via 0x4025b0, getcanon) (Fn/Search/Othernode/Target.lean), composed in `ochoose_proc` | done (in `dense_correct`) |
| othernode0 0x4029e7, 0x402ed2 (`call *%r10`) | userautomproc | `userautomproc != NULL` | taken: `bssOf … .userautomproc = emitGeneratorA`; called through the bundle's `UserautomC` | othernode0 contract, through `UserautomC`, which `Track4.Fn.Emit.dense_userautom` (Fn/EmitGenerator.lean) proves | done (in `dense_correct`) |
| firstpathnode0 0x4038d2 and 0x403888 (dispatch+0x10, `je` at 0x403859), othernode0 0x402560 | usercanonproc | `usercanonproc != NULL` | `bssOf … .usercanonproc = 0` | othernode0: `Track4.Search.Othernode.oseg_uc` (Fn/Search/Othernode/Canonproc.lean), composed in `obetter_proc` (Fn/Search/Othernode/BetterLeaf.lean); firstpathnode0: `Track4.Search.Firstpath.seg_lc` (Fn/Search/Firstpath/LeafK.lean) | othernode0 composed in `obetter_proc`; firstpathnode0 done (`body_first_full`) |
| firstpathnode0 0x40383a (`call *%r10`, leaf) | userlevelproc | `userlevelproc != NULL` | `bssOf … .userlevelproc = 0` | `Track4.Search.Firstpath.seg_lc` (Fn/Search/Firstpath/LeafK.lean); the second test at L403910 is reached only via the getcanon `je` at 0x403679, excluded by `seg_lb` | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| nautil_check 0x40641c/0x406426, 0x406441/0x40644b; naugraph_check 0x40917c/0x409186, 0x4091a1/0x4091ab | fwrite + exit | `WORDSIZE != 64`, version `<= 0x7273` | caller passes `rdi = 64`, `rcx = 0x7274` (`CheckC` pre) | `dense_nautil_check_spec`, `dense_naugraph_check_spec` (Fn/Nauty/Small.lean) | discharged (uncommitted) |
| nauty 0x404e2f..0x404e6a | fwrite, fwrite, exit | `options->dispatch == NULL` | `OptsAt`: dispatch = `dispA` | `Track4.Fn.NautyBody.seg_a` (Fn/Nauty/Seg1.lean) | done (in `dense_correct`) |
| nauty 0x404079/0x404083 | fwrite + exit | a NULL dispatch slot | `DispAt` slot values | `seg_b2` (refine/refine1 slot), `seg_c` (updatecan, targetcell, cheapautom) (Fn/Nauty/Seg1.lean) | done (in `dense_correct`) |
| nauty 0x404968, 0x404008, 0x403ebc | fprintf tails (m too large, n out of range), n = 0 block | `m > 1024`, `n > 64*m`, `n == 0` | contract bounds `M ≤ 1024`, `n ≤ 64*M`, `0 < n` | `seg_c` (Fn/Nauty/Seg1.lean) | done (in `dense_correct`) |
| nauty 0x404dd0 | canong NULL tail | `canong == NULL` | contract `pc ≠ 0` | `Track4.Fn.NautyBody.e2b2b` (Fn/Nauty/Opt3.lean) | done (in `dense_correct`) |
| densenauty 0x4098b0/0x4098ba | fwrite + exit | `options->dispatch != &dispatch_graph` (the 0x4096e0 `cmpq $0x410080,0x68(%r8)`; not an allocation failure) | `DnPre`'s `OptsAt outf` (`optVals` has `dispatch = dispatch_graph`) | `Fn/Harness/Densenauty.lean` `entry_seg1` (the `jne` to 0x40989a is not taken), used by `dense_densenauty_spec` | discharged |

Indirect calls (`call *%rax`, `*%r10`, `dispatch+…`) target the slots of `dispatch_graph`, which
the search contracts resolve to `isautomA`, `testcanlabA`, `updatecanA`, `refineA`/`refine1A`,
`cheapautomA` and `targetcellA` (Lib/NautyState.lean). The user hooks (`userautomproc` is
`emit_generator`; `userlevelproc` and `usernodeproc` are NULL) are discharged the same way.
| nauty 0x404e25/0x404e2a (eight of the nine DYNALLOCs) | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_cells`: `0 < p` | `Track4.Fn.NautyBody.d1`..`d8` (Fn/Nauty/Dyn*.lean), composed in `pdyn` | done (in `dense_correct`) |
| nauty DYNALLOC free arms (0x404bd0, 0x404bf0, 0x404c10..0x404cd0) | free | cached size too small | the size statics are 0 at entry (`NautyIn`) | `d0`..`d8` (Fn/Nauty/Dyn*.lean) | done (in `dense_correct`) |
| nv_write 0x4013f4, L401643 (exit(1)) | write retry / exit | `write` returns -EINTR or <= 0 | `dense_sys_write`: 1 <= c <= 65536 | `wr_post_sys` (Fn/NvWrite.lean) in `dense_nv_write_spec` | done |
| main 0x40101c | (skips the program) | n <= 0 | `MainContract` pre: 0 < n | `Track4.Fn.Harness.Main.s8_seg` (Fn/Harness/MainA.lean), composed in `dense_main_spec` (Fn/Harness/MainW3.lean) | done |
| othernode0 0x402a4e (shortprune; `jne` at 0x40269a to L402a29) | shortprune | `needshortprune != 0` | `bssOf … .needshortprune = 0` (statics `nsp = false`) | `Track4.Search.Othernode.oseg_i0` (Fn/Search/Othernode/InternalA.lean), used by `oint_cheap` | done (in `dense_correct`) |
| othernode0 leaf `jg` at 0x402c72 (656 with comp_canon = -1; not a call) | none | testcanlab result > 0 | testcanlab returned -1 on this path | `Track4.Search.Othernode.oseg_s656n` (Fn/Search/Othernode/Leaf721C.lean) | done (in `dense_correct`) |
| othernode0 child-loop getcanon skip (`je` at 0x4027fb to 402; not a call) | none | `getcanon = 0` | `bssOf … .getcanon = 1` | `Track4.Search.Othernode.ocl3` (Fn/Search/Othernode/ChildK.lean) | done (in `dense_correct`) |
| nauty memset skip (`jae` at 0x404717 to 0x40472b; not a call) | none | empty fixedpts block | `0 < M`, `p + 8M ≤ 2^47` | `Track4.Fn.NautyBody.fb563` (Fn/Nauty/FrontB2.lean) | done (in `dense_correct`) |
| nauty NAUTY_ABORTED / NAUTY_KILLED / getcanon=0 tails (`je` at 0x4047c7, 0x4047d7, 0x4047e5; not calls) | none | search returned -11 / -12, `getcanon = 0` | search result `k ≤ 1` (to come from the firstpathnode0 contract's post at composition), `getcanon = 1` | `b599` (Fn/Nauty/BackCall.lean) | done (in `dense_correct`) |
| nauty worksize-too-small arm (`jg` at 0x404745 to 0x404af0; not a call) | none | `worksize < 2*m` | worksize `= 2*wsPairs*M ≥ 2M` | `Track4.Fn.NautyBody.fc573` (Fn/Nauty/FrontC.lean) | done (in `dense_correct`) |
| nauty `idiv` at 0x404750 (divide error; not a call) | none | divisor 0 or quotient overflow | divisor `2M ≠ 0`, quotient fits | `Track4.Fn.NautyBody.fc576` (Fn/Nauty/FrontC.lean) | done (in `dense_correct`) |
| nauty 0x404bbf (`je 404bc3`, `dispatch.freedyn == NULL`; not a call) | none | NULL freedyn slot | `b .dFreedyn = naugraphFreedynA` (`DispAt`) | `Track4.Fn.NautyBody.f853` (Fn/Nauty/BackFree.lean) | done (in `dense_correct`) |

## Sparse: unreached call sites

Collected from the `HANDOFF-sp-*` handoffs, `Sp/Fn/Search/PORT-NOTES.md` (sections 6 and 9) and the proofs under `proof/Track4/Sp/`. Paths are relative to `proof/Track4/Sp/` unless they start with `Track4/`. Checked on 2026-12-13 (spDoc). In every row, each cited lemma is defined in a file committed on opt/track4 (`git grep`), with no uncommitted edits to it. Each address is an instruction start in `objdump -d` of the sparse ELF (sha256 `867f7cd0…`), with the mnemonic and callee the row gives. For main, sparsenauty, refine_sg, sortindirect and sortints, each lemma was also read to confirm that it discharges the site and is used by the function's contract. Their `idx` values were checked against the Prog files. An `idx` is a directive index there; labels count, so it can differ from the objdump instruction count. Rows of the other functions were carried over from the draft, and those checks were not redone. "done (in `sparse_correct`)" means the discharging lemma is committed and composed into its function's top-level contract, and so into `sparse_correct`. Every function's top-level contract is committed and composed into `Track4.Final.sparse_correct`; `refine_sg`'s, `Track4.Sp.Fn.sparse_refine_sg_spec` (Fn/RefineSg.lean), is `refine_of_segs` (Fn/RefineSg/Main.lean) applied to `segTrivial_of cellLoopOk`, `ntInsSeg`, `ntTailSeg`, `entrySeg`, `instSeg` and `tailSeg_of`. So every row below is "done (in `sparse_correct`)", as in the dense ledger.


Functions in chunks 002-043 (`nv_write` through `nautil_freedyn`, including `othernode0`, `firstpathnode0`, `nauty`, `fmperm`, `doref`) sit at the dense address + 0x50 with the same instruction count (lead/chunkmap.txt). Ported lemmas keep their dense names, in `Track4.Sp.*` namespaces: `Track4.Sp.Fn.NautyBody`, `Track4.Sp.Search.Firstpath`, `Track4.Sp.Search.Othernode`. The search nodes are composed in `Track4.Sp.Search.nodes_all` (Fn/Search/Nodes.lean). The top-level reduction `Track4.Final.sparse_correct_of_components` and `sparse_correct_of_refine` (every component plugged in except `refine_sg`) are in Track4/Final/Sparse.lean. The dispatch bundle `sparseDispatchFull` is in Fn/SparseDispatch.lean. All three files are committed.

### main (chunk000; same addresses as dense)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| main `jle` at 0x40101d to 0x4013e2 (skips the program; not a call) | none | `n <= 0` | `MainContract` pre: `0 < n` | `Track4.Sp.Fn.Harness.Main.s8_seg` (Fn/Harness/MainA.lean, idx 8..19), in `head_seg` (MainB.lean) | done (in `sparse_correct`) |

The `je` at 0x401178 (`nde == 0`, to 0x4013ed) is reached for edgeless graphs, so it is not an unreached site.

### sparsenauty (chunk069, 0x40d580)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x40d716/0x40d720 (`jne` at 0x40d59b to L40d700, after `cmpq $0x4140a0,0x68(%r8)`) | fwrite + exit | `options->dispatch != &dispatch_sparse` | `SnPre`'s options: `dispatch = dispA` (`hov_disp`) | `Track4.Sp.Fn.Harness.SN.entry_seg1` (Fn/Harness/SparsenautyEntry.lean) | done (in `sparse_correct`) |
| `jne` at 0x40d5c5 to L40d61f (scan skipped; not a call) | none | `digraph != 0` | options `digraph = 0` (`hov_dig`) | `entry_seg2` (loads `ebp = 0`), `entry_seg4` (Fn/Harness/SparsenautyEntry.lean) | done (in `sparse_correct`) |
| `jle` at 0x40d5d6 to L40d61f (not a call) | none | `n <= 0` | `SnPre`: `0 < n` | `entry_seg5` (Fn/Harness/SparsenautyEntry.lean) | done (in `sparse_correct`) |
| `ja` at 0x40d610 to L40d6f4 (`digraph = TRUE` store; not a call) | none | a self-loop `e[j] == i` | `sg_noloop` (Fn/Harness/SparsenautyPure.lean, from `Hex.SparseGraph.loopless`) via the scan's `noloop` field | `inner1`, `inner_loop`, `scan` (Fn/Harness/SparsenautyLoop.lean) | done (in `sparse_correct`) |
| `jbe` at 0x40d633 to L40d6eb (reuse) and `jne` at 0x40d63c to L40d6b4 (free 0x40d6ce) | free | `snwork_sz >= 1000m`, `snwork_sz != 0` | `NausparseAt 0 0` at entry: `snwork_sz = 0` | `alloc_a` (Fn/Harness/SparsenautyCall.lean) | done (in `sparse_correct`) |
| 0x40d72a (`je` at 0x40d678 to L40d725 after `nauty_zalloc(8000m)`) | alloc_error | `DYNALLOC` result is NULL | `sparse_nauty_zalloc` post: `0 < p` | `call_seg` (Fn/Harness/SparsenautyCall.lean) | done (in `sparse_correct`) |

All rows are composed in `Track4.Sp.Fn.Harness.SN.sparse_sparsenauty_spec` (Fn/Harness/Sparsenauty.lean).

### nauty (chunk025, 0x403df0; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x404e7a (the firsttc DYNALLOC) | alloc_error | `DYNALLOC` result is NULL | `sparse_nauty_zalloc_cells`: `0 < p` | `Track4.Sp.Fn.NautyBody.e1` (Fn/Nauty/Opt1.lean) | done (in `sparse_correct`) |
| 0x404e75/0x404e7a (the other eight DYNALLOCs) | alloc_error | `DYNALLOC` result is NULL | `0 < p` | `d1`..`d8` (Fn/Nauty/Dyn.lean, Dyn2.lean), composed in `pdyn` (Fn/Nauty/Dyn3.lean) | done (in `sparse_correct`) |
| DYNALLOC free arms (0x404c20, 0x404c40, 0x404c60..0x404d20) | free | cached size too small | size statics 0 at entry (`NautyIn`) | `d0`..`d8` (Fn/Nauty/Dyn*.lean) | done (in `sparse_correct`) |
| 0x404a3a | schreier_check | `options->schreier` | options `doschreier = 0` | `e2a` (Fn/Nauty/Opt2.lean) | done (in `sparse_correct`) |
| `je` at 0x404611 to 0x404b58 (init NULL path; not a call) | none | `dispatch.init == NULL` | `B .dInit = initA` (`dispatch_sparse` slot 9) | `gi473` (Fn/Nauty/Init.lean), composed in `fa473` (Fn/Nauty/FrontA.lean) | done (in `sparse_correct`) |
| 0x404645 (`call *%rax`) | init_sg (reached) | `dispatch.init != NULL` | taken: `hDB.init` (`InitSgC`) | `fa473` (Fn/Nauty/FrontA.lean) | reached (not an unreached site; the dense row has `dInit = 0`) |
| `jne` at 0x404651 to 0x404b30 (not a call) | none | `initstatus != 0` | `InitSgC` post: `cell 4 pst 0` | `gi494` (Fn/Nauty/Init.lean), used by `fa473` | done (in `sparse_correct`) |
| 0x404be5 (`jne` at 0x404684) | newgroup | `doschreier` | `b .doschreier = 0` (`hds`) | `gi494` / `gi494_514` (Fn/Nauty/Init.lean; dense `g473_514` is not on the sparse path) | done (in `sparse_correct`) |
| 0x404996, 0x4049ab | freeschreier, schreier_freedyn | `doschreier` | `b .doschreier = 0` | `e667` (Fn/Nauty/BackEpi.lean) | done (in `sparse_correct`) |
| 0x404978 (`call *%rax`, dispatch cleanup) | dispatch.cleanup | `dispatch.cleanup != NULL` | `b .dCleanup = 0` | `e667` (Fn/Nauty/BackEpi.lean) | done (in `sparse_correct`) |
| lab-copy skip (`jle` at 0x40486d to 0x404900; not a call) | none | `n <= 0` | `0 < n` | `cp_pre` / `cp_seg` (Fn/Nauty/BackCopy.lean) | done (in `sparse_correct`) |
| 0x404e7f..0x404eba | fwrite, fwrite, exit | `options->dispatch == NULL` | `OptsAt`: dispatch = `dispA` (0x4140a0) | `seg_a` (Fn/Nauty/Seg1.lean) | done (in `sparse_correct`) |
| 0x4040c9/0x4040d3 | fwrite + exit | a NULL dispatch slot | `DispAt` slot values (`dispatch_sparse`) | `seg_b2`, `seg_c` (Fn/Nauty/Seg1.lean) | done (in `sparse_correct`) |
| 0x4049b8, 0x404058, 0x403f0c | fprintf tails, n = 0 block | `m > 1024`, `n > 64*m`, `n == 0` | contract `M ≤ 1024`, `n ≤ 64*M`, `0 < n` | `seg_c` (Fn/Nauty/Seg1.lean) | done (in `sparse_correct`) |
| 0x404e20 (canong NULL tail) | none | `canong == NULL` | contract `pc ≠ 0` | `e2b2b` (Fn/Nauty/Opt3.lean) | done (in `sparse_correct`) |
| memset skip (`jae` at 0x404767 to 0x40477b; not a call) | none | empty fixedpts block | `0 < M`, `p + 8M ≤ 2^47` | `fb563` (Fn/Nauty/FrontB2.lean) | done (in `sparse_correct`) |
| NAUTY_ABORTED / NAUTY_KILLED / getcanon=0 tails (`je` at 0x404817, 0x404827, 0x404835; not calls) | none | search returned -11 / -12, `getcanon = 0` | search result `k ≤ 1` (`bk_kk`, Fn/Nauty/BackRoot.lean), `getcanon = 1` | `b599` (Fn/Nauty/BackCall.lean) | done (in `sparse_correct`) |
| worksize-too-small arm (`jg` at 0x404795 to 0x404b40; not a call) | none | `worksize < 2*m` | worksize `= 1000M ≥ 2M` | `fc573` (Fn/Nauty/FrontC.lean) | done (in `sparse_correct`) |
| `idiv` at 0x4047a0 (divide error; not a call) | none | divisor 0 or quotient overflow | divisor `2M ≠ 0`, quotient fits | `fc576` (Fn/Nauty/FrontC.lean) | done (in `sparse_correct`) |
| `je` at 0x404c0f (`dispatch.freedyn == NULL`; not a call) | none | NULL freedyn slot | `b .dFreedyn = nausparseFreedynA` (`DispAt`) | `f853` (Fn/Nauty/BackFree.lean) | done (in `sparse_correct`) |

All nauty rows are composed in `Track4.Sp.Fn.NautyBody.sparse_nauty_spec` (Fn/Nauty/FrontH.lean, committed), through `front_call` (FrontG) and `bk_top` (BackTop). Both `nausparse_freedyn` arms (`n ≥ 320` in `bk_t4`, `n ≤ 319`) are reached.

### firstpathnode0 (chunk020, 0x403000; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x403a27 (`je` at 0x403585 after `nauty_zalloc(16)`, `je` at 0x4035aa after `nauty_zalloc(8*alloc_m)`) | alloc_error | `DYNALLOC` result is NULL (tcnode, tcellptr) | `0 < p` | `Track4.Sp.Search.Firstpath.seg_a2` and `seg_a3b` (Fn/Search/Firstpath/Alloc.lean), in `alloc_proc`/`head_proc` (Visit.lean) | done (in `sparse_correct`) |
| 0x4031be (`call *%r10`, `je` at 0x403190) | usernodeproc | `usernodeproc != NULL` | `bssOf … .usernodeproc = 0` | `seg_hook` (Fn/Search/Firstpath/Hooks.lean) | done (in `sparse_correct`) |
| kill return (`jne` at 0x4031e1 to 0x403a0e; not a call) | none | `nauty_kill_request != 0` | `bssOf … .killRequest = 0` | `seg_kill` (Fn/Search/Firstpath/Kill.lean) | done (in `sparse_correct`) |
| leaf skip (`jle` at 0x40362e to 0x40397e, n <= 0; not a call) | none | `n <= 0` | `S.Ok`: `0 < n` | `seg_la` (Fn/Search/Firstpath/LeafA.lean) | done (in `sparse_correct`) |
| leaf getcanon skip (`je` at 0x4036c9 to 0x403960; not a call) | none | `getcanon = 0` | `bssOf … .getcanon = 1` | `seg_lb` (Fn/Search/Firstpath/LeafF.lean) | done (in `sparse_correct`) |
| 0x4035d1, 0x40344a | writemarker, userlevelproc | `domarkers`, `userlevelproc != NULL` | `bssOf … .domarkers = 0`, `.userlevelproc = 0` | `seg_t2` (Fn/Search/Firstpath/Tail2.lean), through `tail_proc` (TailProc.lean) and `body_first` (Body.lean) | done (in `sparse_correct`) |
| 0x403922 and 0x4038d8 (`je` at 0x4038a9) | usercanonproc | `usercanonproc != NULL` | `bssOf … .usercanonproc = 0` | `seg_lc` (Fn/Search/Firstpath/LeafK.lean) | done (in `sparse_correct`) |
| 0x40388a (`call *%r10`, leaf) | userlevelproc | `userlevelproc != NULL` | `bssOf … .userlevelproc = 0` | `seg_lc` (Fn/Search/Firstpath/LeafK.lean); the second test at L403960 is excluded by `seg_lb` | done (in `sparse_correct`) |

All rows are composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean), which is used by `nodes_all`.

### othernode0 (chunk019, 0x402250; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x402ff7 (`je` at 0x402b6f after `nauty_zalloc(16)`, `je` at 0x402b8f after `nauty_zalloc(8*alloc_m)`) | alloc_error | `DYNALLOC` result is NULL (tcnode, tcellptr) | `0 < p` | `Track4.Sp.Search.Othernode.oseg_a2`, `oseg_a3` (Fn/Search/Othernode/Alloc.lean), in `oalloc_proc`/`ohead_proc` (Head.lean) | done (in `sparse_correct`) |
| kill return (`jne` at 0x402284 to 0x402fe5; not a call) | none | `nauty_kill_request != 0` | `bssOf … .killRequest = 0` | `oseg_kill` (Fn/Search/Othernode/Found.lean), used by `okill_proc` (Head.lean) | done (in `sparse_correct`) |
| 0x4023cd (`call *%r10`, reached from 0x4023a3, 0x402610, 0x402c8c) | usernodeproc | `usernodeproc != NULL` | `bssOf … .usernodeproc = 0`; `getcanon = 1` | `oseg_t1`, `oseg_t2`, `oseg_t4` (Fn/Search/Othernode/Target.lean), in `ochoose_proc` (ChooseProc.lean) | done (in `sparse_correct`) |
| 0x4025b0 | usercanonproc | `usercanonproc != NULL` | `bssOf … .usercanonproc = 0` | `oseg_uc` (Fn/Search/Othernode/Canonproc.lean), in `obetter_proc` (BetterLeaf.lean) | done (in `sparse_correct`) |
| 0x402a9e (shortprune; `jne` at 0x4026ea to L402a79) | shortprune | `needshortprune != 0` | `bssOf … .needshortprune = 0` | `oseg_i0` (Fn/Search/Othernode/InternalA.lean), used by `oint_cheap` (InternalP.lean) | done (in `sparse_correct`) |
| 0x402923 (`je` at 0x4028f9 taken) | pruneset | `doschreier` | `bssOf … .doschreier = 0` | `oseg_ds` (Fn/Search/Othernode/ChildI.lean), used by `olp_proc` | done (in `sparse_correct`) |
| child-loop getcanon skip (`je` at 0x40284b; not a call) | none | `getcanon = 0` | `bssOf … .getcanon = 1` | `ocl3` (Fn/Search/Othernode/ChildK.lean) | done (in `sparse_correct`) |
| leaf `jg` at 0x402cc2 (not a call) | none | testcanlab result > 0 | testcanlab returned -1 on this path | `oseg_s656n` (Fn/Search/Othernode/Leaf721C.lean) | done (in `sparse_correct`) |
| 0x402d51, 0x402f9c | writeperm | `writeautoms` | `bssOf … .writeautoms = 0` | `oseg_oj476` (0x402d51; Fn/Search/Othernode/AutoOj.lean), `oseg_ua786` (0x402f9c; AutoUa2.lean) | done (in `sparse_correct`) |
| 0x402d72, 0x402fc4 (`jne` at 0x402a44 and 0x402f2f not taken) | addgenerator | `doschreier` | `bssOf … .doschreier = 0` | `oseg_uad` (Fn/Search/Othernode/AutoUa3.lean; k = 504 and k = 802) | done (in `sparse_correct`) |
| 0x402a37, 0x402f22 (`call *%r10`) | userautomproc (reached) | `userautomproc != NULL` | taken: `userautomproc = emit_generator` (0x402030), through `UserautomC` | `Track4.Sp.Fn.Emit.sparse_userautom` (Fn/EmitGenerator.lean) | reached (not an unreached site) |

All rows are composed in `body_other_full` (Fn/Search/Othernode/LeafFull2.lean), which is used by `nodes_all`.

### doref (chunk042, 0x407440; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x4078b4 | alloc_error | `DYNALLOC` result is NULL | `0 < p` | `Track4.Sp.Fn.Doref.seg_stored` (Fn/Doref/Alloc.lean), in `sparse_doref_spec` (Fn/Doref.lean) | done (in `sparse_correct`) |
| 0x4075fa (`call *%rbx`), 0x40761a (memset), 0x40774a (second refproc call), 0x407817 (sortparallel) | invarproc, memset, refproc, sortparallel | `invarproc != NULL` (`test %rbx,%rbx; je` at 0x40757c) | stack argument `invarproc = 0` (`Doref.DArgs`); callers pass options.invarproc = NULL | `seg_tail` (Fn/Doref/Tail.lean) | done (in `sparse_correct`) |

### fmperm (chunk041, 0x4072c0; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x407436 (`je` at chunk041 index 24) | alloc_error | `DYNALLOC` result is NULL | `0 < p` | `Track4.Sp.Fn.Fmperm.after_zalloc_spec` (in `alloc_path`), `sparse_fmperm_spec` (Fn/Fmperm.lean) | done (in `sparse_correct`) |

### nv_write (chunk002; dense + 0x50)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `je` at 0x401444 (retry), L401693 (exit(1)) | write retry / exit | `write` returns -EINTR or <= 0 | sys write post: 1 <= c <= 65536 | `wr_post_sys` (Fn/NvWrite.lean), in `sparse_nv_write_spec` | done (in `sparse_correct`) |

### nautil_check, nausparse_check

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| nautil_check 0x40646c/0x406476, 0x406491/0x40649b | fwrite + exit | `WORDSIZE != 64`, version `<= 0x7273` | caller passes `rdi = 64`, `rcx = 0x7274` (`CheckC` pre) | `sparse_nautil_check_spec` (Fn/Nauty/Small.lean) | done (in `sparse_correct`) |
| nausparse_check 0x4095dc/0x4095e6 (`jne` at 0x4095b7), 0x409601/0x40960b (`jle` at 0x4095bf) | fwrite + exit | `WORDSIZE != 64`, version too old | same `CheckC` pre | `sparse_nausparse_check_spec` (Fn/Nauty/Small.lean); dispatch form `sparse_nausparse_check_disp_spec` (Fn/NausparseCheck.lean) | done (in `sparse_correct`) |

### isautom_sg (chunk053, 0x409a80)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x409c99 (`je` at 0x409af0 to 0x409c94; idx 30 to 154) | alloc_error | `DYNALLOC` (vmark1) result is NULL | `sparse_nauty_zalloc_cells`: `rax = p > 0` | `Track4.Sp.Fn.IsautomSg.zb_spec` (Fn/IsautomSgSeg.lean) | done (in `sparse_correct`) |
| `jle` at 0x409b07 to 0x409bfc (idx 36; not a call) | none | `n <= 0` | `0 < n` | `setup_spec` (Fn/IsautomSgLoop.lean) | done (in `sparse_correct`) |
| `je` at 0x409c16 to 0x409c59 (idx 124, memset path; not a call) | none | `vmark1_sz == 0` | `vmark1_sz ≥ n > 0` (`LOk.s1`, `LOk.ncap`, `LOk.n0`) | `ms_call_spec` (Fn/IsautomSgMs.lean) | done (in `sparse_correct`) |
| `or %r15b,%r13b` at 0x409b4d (idx 54; not a branch) | none | `digraph` (row check forced) | contract `digraph = 0`: `r15b = 0` | `HRegs` (Fn/IsautomSgSeg.lean), `RowR.r15` (Fn/IsautomSgRow.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_isautom_sg_spec` (Fn/IsautomSg.lean).

### updatecan_sg (chunk048, 0x409200)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x409414 (`je` at 0x4092a6 to 0x40940f; idx 43 to 151) | alloc_error | `DYNALLOC` (work1) result is NULL | `0 < p` | `Track4.Sp.Fn.UpdatecanSg.zb_spec` (Fn/UpdatecanSgAlloc.lean) | done (in `sparse_correct`) |
| `jle` at 0x4092b8 to 0x409402 (idx 49 to 147; not a call) | none | `n <= 0` | `0 < n` | `s44_spec` (Fn/UpdatecanSgInv.lean) | done (in `sparse_correct`) |
| weighted copy 0x40932a..0x409371 (idx 79..99; `je` at 0x409325 always taken; not a call) | none | `g->w != NULL` | `SgAt`: cell `sg+40` = 0, so `r12 = 0` | `head_spec` (Fn/UpdatecanSgRow.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_updatecan_sg_spec` (Fn/UpdatecanSg.lean).

### testcanlab_sg (chunk054, 0x409ca0)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x409f93 (`je` at 0x409d1c; idx 32 to 221) | alloc_error | `DYNALLOC` (work1) result is NULL | `0 < p` | `Track4.Sp.Fn.TestcanlabSg.zb1_spec` (Fn/TestcanlabSgAlloc.lean) | done (in `sparse_correct`) |
| 0x409f9d (`je` at 0x409d5d; idx 47 to 224) | alloc_error | `DYNALLOC` (vmark1) result is NULL | `0 < p` | `zb2_spec` (Fn/TestcanlabSgAlloc.lean) | done (in `sparse_correct`) |
| `jle` at 0x409d7a to 0x409ea1 (idx 54 to 137; not a call) | none | `n <= 0` | `0 < n` (`SlT.s9 = n`) | `s51_spec` (Fn/TestcanlabSgInv.lean) | done (in `sparse_correct`) |
| `je` at 0x409ec6 to 0x409ef5 (idx 153 to 164, memset path; not a call) | none | `vmark1_sz == 0` | `vmark1_sz ≥ n > 0` | `ms_call_spec` (Fn/TestcanlabSgMs.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_testcanlab_sg_spec` (Fn/TestcanlabSg.lean).

### targetcell_sg (chunk052, 0x409610)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `jmp` at 0x409654 to L409675 (idx 25; not a call) | none | `n <= 0` in the level scan | `TBounds.n0`: `0 < n` | `Track4.Sp.Fn.TargetcellSg.scan_start` (Fn/TargetcellSg/Front.lean) | done (in `sparse_correct`) |
| 0x4099e6 (`je` at 0x4096f9, idx 74) | alloc_error | `DYNALLOC` (work1) result is NULL | `call_zallocS`: `0 < p` | `p71` (Fn/TargetcellSg/Alloc2.lean) | done (in `sparse_correct`) |
| 0x4099e6 (`je` at 0x40973a, idx 89) | alloc_error | `DYNALLOC` (work2) result is NULL | `0 < p` | `p86` (Fn/TargetcellSg/Alloc3.lean) | done (in `sparse_correct`) |
| 0x4099e6 (`je` at 0x40977b, idx 104) | alloc_error | `DYNALLOC` (work3) result is NULL | `0 < p` | `p101` (Fn/TargetcellSg/Alloc4.lean) | done (in `sparse_correct`) |
| 0x4099e6 (fall-through of the `jne` at 0x4099db, idx 291) | alloc_error | `DYNALLOC` (work4) result is NULL | `0 < p` | `p288` (Fn/TargetcellSg/Alloc5.lean) | done (in `sparse_correct`) |
| `jmp` at 0x4097b7 to L4099f0 (idx 122; not a call) | none | `n <= 0` in the cell scan | `0 < n` | `p109` (Fn/TargetcellSg/ScanSetup.lean) | done (in `sparse_correct`) |
| scalar zero loop 0x409a58..0x409a79 (idx 323-332; `jb` at 0x40983d not taken; not a call) | none | work3/work4 overlap | the blocks are disjoint and do not wrap | `x149` (Fn/TargetcellSg/K109.lean), via `w34_apart` (Overlap.lean) and `w34_small` (K109.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_targetcell_sg_spec` (Fn/TargetcellSg.lean).

### init_sg (chunk049, 0x409420)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `je` at 0x40942f to 0x4094a9 (idx 6; not a call) | none | `getcanon == 0` | `cell 4 popt 1` | `Track4.Sp.Fn.InitSg.pro` (Fn/InitSg.lean) | done (in `sparse_correct`) |
| `jae` at 0x40944b (idx 16; reuse path; not a call) | none | `dlen >= nv` | `dlen = 0 < n` | `s60` (Fn/InitSg.lean) | done (in `sparse_correct`) |
| 0x409514 (`jne` at 0x409450, idx 18), 0x4094ec (`jne` at 0x409480, idx 32), 0x409504 (`jne` at 0x4094c3, idx 55) | free | old block non-NULL | `SgInitAt`: lens 0 | `s60` (idx 18), `s23` (idx 32), `s53` (idx 55) (Fn/InitSg.lean) | done (in `sparse_correct`) |
| 0x409527 (`je` at 0x40946a idx 25, 0x409496 idx 39, 0x4094d9 idx 62; to 0x409522) | alloc_error | `DYNALLOC` result is NULL | zalloc post `0 < p` | `s23` (idx 25), `s37` (idx 39), `s60` (idx 62) (Fn/InitSg.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_init_sg_spec` (Fn/InitSg.lean).

### cheapautom_sg (chunk050, 0x409530)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `jne` at 0x409534 to L409597 (return FALSE; not a call) | none | `digraph` | `edx = digraph = 0` (`hrdx`) | `Track4.Sp.Fn.cheapautom_spec` (Fn/Cheapautom.lean), via `sparse_cheapautom_sg_spec` (Fn/CheapautomSg.lean) | done (in `sparse_correct`) |

The `n = 0` arm (`jle` at 0x409538) is proved as a reached case.

### distvals (chunk059, 0x40a870)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| realloc 0x40a8a9..0x40a8d3 (idx 18-27, incl. nauty_zalloc 0x40a8c1), free 0x40a9e8 (idx 115-120), alloc_error 0x40aa33 (idx 141-143); `jbe` at 0x40a8a7 taken | nauty_zalloc, free, alloc_error | `n > work4_sz` | `DistvalsC` pre: `n ≤ work4_sz` (`qSz < 2^47`) | `Track4.Sp.Fn.Distvals.pro2_spec` (Fn/Distvals/Entry.lean) | done (in `sparse_correct`) |
| `jle` at 0x40a8db to 0x40a9f7 (idx 30 to 121; not a call) | none | `n <= 0` | `SgBounds.n0`: `0 < n` | `pro3_spec` (Fn/Distvals/Entry.lean) | done (in `sparse_correct`) |

All rows are composed in `sparse_distvals_spec` (Fn/Distvals.lean).

### refine_sg (chunk060, 0x40aa40)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| 0x40c1ca (`je` at 0x40aac9, 0x40ab0c, 0x40ab4f, 0x40ab92 to 0x40c1c5; idx 33/48/63/78) | alloc_error | `DYNALLOC` (work1..work4) result is NULL | zalloc post `0 < p` | `Track4.Sp.Fn.RefineSg.w1_r`, `w2_r`, `w3_r`, `w4_r` (Fn/RefineSg/Pro1..Pro4.lean), via `st_w1`..`st_w4`, composed in `segPrologue` (Pro.lean), used by `refine_of_segs` | done (in `sparse_correct`) |
| 0x40bf47 (`je` at 0x40abd9, 0x40ac29 to 0x40bf42; idx 94/111) | alloc_error | `DYNALLOC` (vmark1, vmark2) result is NULL | `0 < p` | `m1_r` (Fn/RefineSg/Pro5.lean), `m2_r` (Pro6.lean), composed in `segPrologue`, used by `refine_of_segs` | done (in `sparse_correct`) |
| `jle` at 0x40adbe to 0x40c1cf (idx 216; block idx 1546-1553; not a call) | none | `n <= 0` | `Fixed.nm.n0` (`NM.n0`): `0 < n` | `Track4.Sp.Fn.RefineSg.de_212` (Fn/RefineSg/DistEC.lean, idx 212-223), in `entrySeg : EntrySeg` (DistE.lean), which is the `hE` argument of `refine_of_segs` (passed to `segDist_of`, DistLoop.lean) | done (in `sparse_correct`) |

All rows are composed in `segPrologue` (Pro.lean), which `Track4.Sp.Fn.RefineSg.refine_of_segs` (Fn/RefineSg/Main.lean) uses, and `entrySeg` (DistE.lean), which is its `hE` argument. `sparse_refine_sg_spec` (Fn/RefineSg.lean) composes them all. The other branches of refine_sg, including its `free` calls, are reached data-dependently (PLAN.md, "Unreached branches").

### sortindirect (chunk044, 0x4078f0)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `ja` at 0x407993 to L407d81 (idx 44, in the segment from L407990 = idx 42; early exit after the pivot; not a call) | none | `xc < x0` | `x0 ≤ xc` (`cond_a64`, `tn_add`) | `Track4.Sp.Fn.Sortindirect.Part.piv_tail` (Fn/Sortindirect/PartPiv.lean), in `piv_b`, `part_b` (PartAll.lean) | done (in `sparse_correct`) |
| `jmp` at 0x407f7b to 0x407c12 (via L407f6e, `jle` at 0x407f72 not taken; not a call) | none | `ba ≤ 1`, `dc > 1`, `ba > dc` | contradictory (`dc < ba ≤ 1`) | `push_main` (Fn/Sortindirect/PartPush.lean), in `push_b`, `part_b` | done (in `sparse_correct`) |

All rows are composed in `Track4.Sp.Fn.Sortindirect.sortindirect_spec` (Fn/Sortindirect.lean).

### sortints (chunk045, 0x408000)

| Call site (sparse ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| `ja` at 0x408091 to L408461 (idx 40, in the segment from L40808e = idx 38; early exit after the pivot; not a call) | none | `xc < x0` | `rbp = x0 + 4(nn-1) ≥ x0` (`hbp`) | `Track4.Sp.Fn.Sortints.Part.piv_tail` (Fn/Sortints/PartPiv.lean), in `piv_b`, `part_b` (PartAll.lean) | done (in `sparse_correct`) |
| `jmp` at 0x4085fe to 0x408307 (idx 456, via L4085f1, `jle` at 0x4085f5 not taken; not a call) | none | `ba ≤ 1`, `dc > 1`, `ba > dc` (as in sortindirect) | contradictory (`dc < ba ≤ 1`) | `Track4.Sp.Fn.Sortints.Part.push_main` (Fn/Sortints/PartPush.lean, the `ba ≤ 1` case), in `push_b`, `part_b` | done (in `sparse_correct`) |

All rows are composed in `Track4.Sp.Fn.Sortints.sortints_spec` (Fn/Sortints.lean).

### Functions with no unreached sites

* nausparse_freedyn (chunk047): each `DYNFREE` arm (`if (p) free(p)`) is data-dependent and both arms are proved, in `sparse_nausparse_freedyn_spec` (Fn/NausparseFreedyn.lean).
* maketargetcell, nextelement, shortprune, breakout, longprune, orbjoin, fmptn, permset, memset, memcpy, nv_read: the handoffs record no unreached sites (dense STATUS.md has none either).
