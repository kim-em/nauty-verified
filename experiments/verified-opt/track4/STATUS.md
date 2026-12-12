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
| refine 0x4087a8, refine1 0x409098, targetcell 0x40965b, fmperm 0x4073e6, testcanlab 0x407bda, doref 0x407864, firstpathnode0 0x4039d7, othernode0 0x402fa7, nauty 0x404e2a, densenauty 0x409895 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec` gives `0 < p` | each caller's contract, at the test after its nauty_zalloc call | pending |
| updatecan 0x407d08 | alloc_error | `DYNALLOC` result is NULL | `dense_nauty_zalloc_spec`: `0 < p` | `Track4.Fn.dense_updatecan_spec` (Fn/Updatecan.lean), branch lemma `zalloc_back` | done |
| doref 0x4077c7 | sortparallel | `invarproc != NULL` and the invariant pass ran | `options.invarproc = NULL` (options block); passed to doref as an argument | doref contract | pending |
| doref 0x40751e, 0x4076fa (`*0xc8(%rsp)`) | invarproc | `invarproc != NULL` | as above | doref contract | pending |
| nauty 0x4049ea | schreier_check | `options->schreier` | `options.schreier = FALSE` | nauty contract | pending |
| nauty 0x404b95 | newgroup | `doschreier` | as above | nauty contract | pending |
| nauty 0x404946, 0x40495b | freeschreier, schreier_freedyn | `doschreier` | as above | nauty contract | pending |
| othernode0 0x4028d3 | pruneset | `doschreier` (a static copied from the option) | nauty statics `doschreier = 0` (search precondition) | othernode0 contract | pending |
| othernode0 0x402d22, 0x402f74 | addgenerator | `doschreier` | as above | othernode0 contract | pending |
| othernode0 0x402d01, 0x402f4c | writeperm | `writeautoms` | `options.writeautoms = FALSE` → static | othernode0 contract | pending |
| firstpathnode0 0x403581 | writemarker | `domarkers` | `options.writemarkers = FALSE` → static | firstpathnode0 contract | pending |
| firstpathnode0 0x4038d2, othernode0 0x402560 | usercanonproc | `usercanonproc != NULL` | options field is NULL | search contracts | pending |
| nauty 0x404079/0x404083, 0x404e45..0x404e6a; densenauty 0x4098b0/0x4098ba | fwrite + exit | bad options, or allocation failure | options valid; zalloc contract | nauty / densenauty contracts | pending |

Indirect calls (`call *%rax`, `*%r10`, `dispatch+…`) target the slots of `dispatch_graph`, which
the search contracts resolve to `isautomA`, `testcanlabA`, `updatecanA`, `refineA`/`refine1A`,
`cheapautomA` and `targetcellA` (Lib/NautyState.lean). The user hooks (`userautomproc` is
`emit_generator`; `userlevelproc` and `usernodeproc` are NULL) are discharged the same way.
