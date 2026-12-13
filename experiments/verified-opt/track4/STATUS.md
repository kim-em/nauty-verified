# Track 4 status

## Unreached call sites: where each is discharged

The end-to-end theorem has no premise of the form "f is not called". Each call to a function
without a contract sits behind a guard, and the contract of the function that contains the call
covers that branch. It does so by proving, from the contract's precondition, that the branch
is not taken. Those preconditions hold values the caller has established, such as an options
field or a result from a callee's contract. The chain ends in facts about the harness state that
`main`/`densenauty` set up from `.data`: the options block at 0x410000 and `dispatch_graph` at
0x410080.

Status is `pending` until the caller's contract is committed. After that it names the lemma or
branch that discharges the site.

| Call site (dense ELF) | Callee | Guard in the C source | Established by | Discharged in | Status |
|---|---|---|---|---|---|
| nauty 0x404e2a, densenauty 0x409895 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec` gives `0 < p` | each caller's contract, at the test after its nauty_zalloc call | densenauty 0x409895: discharged in `Fn/Harness/Densenauty.lean` `call_seg` (the `je` after `nauty_zalloc` is not taken: `rax = p`, `0 < p`), used by `dense_densenauty_spec`; nauty 0x404e2a: pending |
| othernode0 0x402fa7 (`je` at 0x402b1f after `nauty_zalloc(16)`, `je` at 0x402b3f after `nauty_zalloc(8*alloc_m)`) | alloc_error | `DYNALLOC` result is NULL (tcnode, tcellptr) | `dense_nauty_zalloc_cells`: `0 < p` | `Track4.Search.Othernode.oseg_a2` and `oseg_a3` (Fn/Search/Othernode/Alloc.lean), composed in `oalloc_proc` and `ohead_proc` (Fn/Search/Othernode/Head.lean) | segment proved; othernode0 contract pending |
| othernode0 kill return (`jne` at 0x402234 to 0x402f95, `return -12`; not a call) | none | `nauty_kill_request != 0` | `bssOf … .killRequest = 0` (`NautyStatics`) | `Track4.Search.Othernode.oseg_kill` (Fn/Search/Othernode/Found.lean), used by `okill_proc` | segment proved; othernode0 contract pending |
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
| nauty 0x4049ea | schreier_check | `options->schreier` | `options.schreier = FALSE` | nauty contract | pending |
| nauty 0x404b95 | newgroup | `doschreier` (`jne` at 0x404634) | `b .doschreier = 0` (`hds`) | `Track4.Fn.NautyBody.g473_514` (Fn/Nauty/Root1.lean) | segment proved; nauty contract pending |
| nauty 0x4045f5 | dispatch init | `dispatch.init != NULL` (`je` at 0x4045c1 to 0x404b08) | `b .dInit = 0` (`hdi`) | `Track4.Fn.NautyBody.g473_514` (Fn/Nauty/Root1.lean) | segment proved; nauty contract pending |
| nauty 0x404946, 0x40495b | freeschreier, schreier_freedyn | `doschreier` | as above | nauty contract | pending |
| othernode0 0x4028d3 | pruneset | `doschreier` (a static copied from the option) | nauty statics `doschreier = 0` (search precondition) | othernode0 contract | pending |
| othernode0 0x402d22, 0x402f74 | addgenerator | `doschreier` | as above | othernode0 contract | pending |
| othernode0 0x402d01, 0x402f4c | writeperm | `writeautoms` | `options.writeautoms = FALSE` → static | othernode0 contract | pending |
| firstpathnode0 0x403581, 0x4033fa | writemarker, userlevelproc | `domarkers`, `userlevelproc != NULL` | `bssOf … .domarkers = 0`, `.userlevelproc = 0` | `Track4.Search.Firstpath.seg_t2` (Fn/Search/Firstpath/Tail2.lean), reached through `tail_proc` and `body_first` | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| othernode0 0x40237d (`call *%r10`, reached from 0x402353, 0x4025c0, 0x402c3c) | usernodeproc | `usernodeproc != NULL` | `bssOf … .usernodeproc = 0`; `getcanon = 1` | `Track4.Search.Othernode.oseg_t1` (direct), `oseg_t4` (via L402c2c), `oseg_t2` (via 0x4025b0, getcanon) (Fn/Search/Othernode/Target.lean), composed in `ochoose_proc` | segment proved; othernode0 contract pending |
| othernode0 0x4029e7, 0x402ed2 (`call *%r10`) | userautomproc | `userautomproc != NULL` | taken: `bssOf … .userautomproc = emitGeneratorA`; called through the bundle's `UserautomC` | othernode0 contract, through `UserautomC`, which `Track4.Fn.Emit.dense_userautom` (Fn/EmitGenerator.lean) proves | hook contract done; othernode0 contract pending |
| firstpathnode0 0x4038d2 and 0x403888 (dispatch+0x10, `je` at 0x403859), othernode0 0x402560 | usercanonproc | `usercanonproc != NULL` | `bssOf … .usercanonproc = 0` | othernode0: `Track4.Search.Othernode.oseg_uc` (Fn/Search/Othernode/Canonproc.lean), composed in `obetter_proc` (Fn/Search/Othernode/BetterLeaf.lean); firstpathnode0: `Track4.Search.Firstpath.seg_lc` (Fn/Search/Firstpath/LeafK.lean) | othernode0 composed in `obetter_proc`; firstpathnode0 done (`body_first_full`) |
| firstpathnode0 0x40383a (`call *%r10`, leaf) | userlevelproc | `userlevelproc != NULL` | `bssOf … .userlevelproc = 0` | `Track4.Search.Firstpath.seg_lc` (Fn/Search/Firstpath/LeafK.lean); the second test at L403910 is reached only via the getcanon `je` at 0x403679, excluded by `seg_lb` | done: composed in `body_first_full` (Fn/Search/Firstpath/LeafM.lean) |
| nautil_check 0x40641c/0x406426, 0x406441/0x40644b; naugraph_check 0x40917c/0x409186, 0x4091a1/0x4091ab | fwrite + exit | `WORDSIZE != 64`, version `<= 0x7273` | caller passes `rdi = 64`, `rcx = 0x7274` (`CheckC` pre) | `dense_nautil_check_spec`, `dense_naugraph_check_spec` (Fn/Nauty/Small.lean) | discharged (uncommitted) |
| nauty 0x404e2f..0x404e6a | fwrite, fwrite, exit | `options->dispatch == NULL` | `OptsAt`: dispatch = `dispA` | `Track4.Fn.NautyBody.seg_a` (Fn/Nauty/Seg1.lean) | segment proved; nauty contract pending |
| nauty 0x404079/0x404083 | fwrite + exit | a NULL dispatch slot | `DispAt` slot values | `seg_b2` (refine/refine1 slot), `seg_c` (updatecan, targetcell, cheapautom) (Fn/Nauty/Seg1.lean) | segment proved; nauty contract pending |
| nauty 0x404968, 0x404008, 0x403ebc | fprintf tails (m too large, n out of range), n = 0 block | `m > 1024`, `n > 64*m`, `n == 0` | contract bounds `M ≤ 1024`, `n ≤ 64*M`, `0 < n` | `seg_c` (Fn/Nauty/Seg1.lean) | segment proved; nauty contract pending |
| nauty 0x404dd0 | canong NULL tail | `canong == NULL` | contract `pc ≠ 0` | nauty contract | pending |
| densenauty 0x4098b0/0x4098ba | fwrite + exit | `options->dispatch != &dispatch_graph` (the 0x4096e0 `cmpq $0x410080,0x68(%r8)`; not an allocation failure) | `DnPre`'s `OptsAt outf` (`optVals` has `dispatch = dispatch_graph`) | `Fn/Harness/Densenauty.lean` `entry_seg1` (the `jne` to 0x40989a is not taken), used by `dense_densenauty_spec` | discharged |

Indirect calls (`call *%rax`, `*%r10`, `dispatch+…`) target the slots of `dispatch_graph`, which
the search contracts resolve to `isautomA`, `testcanlabA`, `updatecanA`, `refineA`/`refine1A`,
`cheapautomA` and `targetcellA` (Lib/NautyState.lean). The user hooks (`userautomproc` is
`emit_generator`; `userlevelproc` and `usernodeproc` are NULL) are discharged the same way.
| nauty 0x404e25/0x404e2a (eight of the nine DYNALLOCs) | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_cells`: `0 < p` | `Track4.Fn.NautyBody.d1`..`d8` (Fn/Nauty/Dyn*.lean), composed in `pdyn` | segment proved; nauty contract pending |
| nauty DYNALLOC free arms (0x404bd0, 0x404bf0, 0x404c10..0x404cd0) | free | cached size too small | the size statics are 0 at entry (`NautyIn`) | `d0`..`d8` (Fn/Nauty/Dyn*.lean) | segment proved; nauty contract pending |
| nv_write 0x4013f4, L401643 (exit(1)) | write retry / exit | `write` returns -EINTR or <= 0 | `dense_sys_write`: 1 <= c <= 65536 | `wr_post_sys` (Fn/NvWrite.lean) in `dense_nv_write_spec` | done |
| main 0x40101c | (skips the program) | n <= 0 | `MainContract` pre: 0 < n | `Track4.Fn.Harness.Main.s8_seg` (Fn/Harness/MainA.lean), composed in `dense_main_spec` (Fn/Harness/MainW3.lean) | done |
