# Porting Fn/Search/** and Fn/Nauty/** to the sparse image (notes from spModel)

Input for the agents porting the search and `nauty()` with `gen/port_sparse.py`. The sparse model
layer is in place and builds (no sorry, axioms clean):

| module | what |
|---|---|
| `Sp/Lib/NautyState.lean` | `Search n := Sparse.State n` (dense name kept); `SLoc` with `gl cl : SgLoc` (no `gw`, no `canongLt`); `ArraysAt S ctx st` (`ctx : Hex.SparseGraph n`) with `SgAt S.g S.gl ctx` and `CanonAt S.canong S.cl ctx st.canong.toRows st.samerows` (= `CanonSgAt` + `neighbors.size = ctx.neighbors.size`) in the dense positions; `bssOf`: `.dInit = initA` (init_sg), `S.refineFn = refineA` (refine_sg in both slots); `SInv.canongSize : st.canong.offsets.size = n + 1`; `arrs` reads `st.canong.toRows`; `PartOk`/`PartAt`(`.intro`/`.elim`) are the dense constants (exported); `export`s of SparseDispatch's `SgLoc SgAt CanonSgAt sparseNodeOk hexNodeS refineSgD …` |
| `Sp/Lib/NautyStateSpec.lean` | `hexNode first ctx = hexNodeS first (.ofGraph ctx)` (Generic.node at Sparse.policy); `firstpathnode0Spec`; `exitValue nodeFuel ActiveOk ArgInt` re-exported from dense (same constants as SparseDispatch) |
| `Sp/Lib/Link.lean` | `Track4.Sp.Hx.{refine,targetcell,maketargetcell,isautom,testcanlab,updatecan,visit,chooseTarget,classify}`: the dense definitions' text over the sparse procedures (`Hx.classify = Sparse.classify` by `rfl`); `Same`; `visit_numcells/visit_code/visit_same`, `target_eq/target_same`, `child_same`, `recover_same`, `afterSweep_same`, the `*_inv` (Scratch.Bounded) lemmas; `SInv.same`, `ArraysAt_same`, **`NautyStatics_same`**; `sparseNodeOk_init` (root) |
| `Sp/Lib/Dispatch.lean` | `DispatchBundle UA dR dR1` extends `SparseDispatchBundle UA` with `dR = dR1 = refineSgD` (`hDB.isautom`, … are the sparse contracts); `dispatchDepth = refineSgD`; `entry_*` (all `rfl`); `refineFn_contract`; `Heap_eq : Sp.Heap = HeapS` (`rfl`) |
| `Sp/Lib/Refine.lean` | shim, NOT a port: re-exports dense `StackArgs SetAt RefinePre initSt` and SparseDispatch's `RefineMemS SRefinePre RefineSgC` into `Track4.Sp.RefineC` |
| `Sp/Fn/Search/Spec.lean` | `nodeSpec dR G …` with `G : Hex.GraphIso.Sparse.Colored n k`, `ctxOf G = G.graph`, `sparseNodeOk G`, `hexNode`; `Tabs` = nauty/nautil/**nausparse** `bit[]` (0x411620, 0x411880, 0x411aa0, `sparse_sparseBit_inRom` proved) + mask; `UserautomC` at 0x402030; `NodesAt`, `nodes_spec` verbatim |
| `Sp/Fn/Doref/Frame.lean`, `Sp/Fn/Search/Firstpath/Frame.lean` | mechanical ports, build (validation of the layer + script) |

These four model modules plus `Lib/Refine` and `Fn/Search/Spec` are `HAND_MAINTAINED` in the script
(never written, even with `--force`).

## What the script now does for the model (MODEL_FIXES, on by default, `--no-model` to disable)

* `Hex.GraphIso.Nauty.Ctx` -> `Hex.SparseGraph`; `Hex.GraphIso.Colored` -> `Hex.GraphIso.Sparse.Colored`.
* `Search` dropped from `open Hex.GraphIso.Nauty (...)`; a wholesale `open ... Hex.GraphIso.Nauty ...`
  line becomes `open Hex.GraphIso.Nauty hiding Search` (else `Search` is ambiguous).
* `Hex.GraphIso.Nauty.<op>` -> `Track4.Sp.Hx.<op>` for op in visit, chooseTarget, classify, refine,
  maketargetcell, targetcell, isautom, testcanlab, updatecan. Lemma names `Hex.GraphIso.Nauty.<op>_foo`
  are NOT renamed (they are dense facts; re-prove or take them from Link.lean).
* `denseNodeOk` -> `sparseNodeOk` (dense-name rule; resolves to SparseDispatch's via the export).
* Fixed: `open Track4.Dense (…)` no longer lists last components of dotted helper names
  (`Between.nodup` gave a bogus `open Track4.Dense (nodup)`).

## Port order / imports

* `--deps` follows the dense `Lib/Dispatch` imports (Fn/Isautom, Testcanlab, Updatecan, Cheapautom,
  Lib/Refine, Lib/Target). Do NOT port Fn/Isautom/Testcanlab/Updatecan/Cheapautom: the sparse
  callees are the bundle's. A ported file importing `Track4.Sp.Fn.{Isautom,Cheapautom,…}` (dense
  Othernode/AutoProcL imports Fn.Isautom, Firstpath/LoopEntry Fn.Cheapautom) must import
  `Track4.Sp.Lib.Dispatch` instead.
* `Lib/Target.lean`: do not port mechanically (it would duplicate `TBounds`, `TArgs` as new constants
  that `TargetcellSgC` does not use). Make a shim like `Sp/Lib/Refine.lean` for what maketargetcell
  needs (`TBounds` dense, `TArgsS`), with the generalised maketargetcell contract (design §1.4).
* Doref: `Sp/Fn/Doref/Frame.lean` ports as is; Doref's contract must be generalised over the refine
  callee (design §1.4) and instantiated with `RefineSgC` (`RefineMemS` takes `lab ptn active numcells`,
  not an `initSt`; graph `SgAt sg L G`; frame `NausparseAt snSz sn`, `HeapS`).

## Hand fixes, by kind

1. **Graph/store memory** (`mem` column): `GraphAt S.g S.M S.gw ctx.g` -> `SgAt S.g S.gl ctx`;
   `CanongAt S.canong S.M st.canong st.samerows` -> `CanonAt S.canong S.cl ctx st.canong.toRows st.samerows`
   (open with `.1`/`.2`: the pure `neighbors.size` fact and `CanonSgAt`); `S.canongLt` -> `CanonSgAt`'s
   `SgBounds`; `st.canong.size = n` (`SInv.canongSize`) -> `offsets.size = n + 1`; `naugraphBit`/`bitTbl`
   -> `sparseBit` (Tabs' third conjunct); `rowsOf G`/`ctxOf G` -> `G.graph`.
2. **Leaf calls** (`leaf` column): `Fn.dense_{isautom,testcanlab,updatecan,cheapautom}_spec` +
   `Dispatch.entry_*` -> `hDB.{isautom,testcanlab,updatecan,cheapautom}` (entries are `rfl`). Frames
   differ: isautom_sg/testcanlab_sg/updatecan_sg need `NausparseAt S.capD (ptr S.ws)` (from `WorkAt`) and
   `HeapS` (= `Heap`, `Heap_eq`) in their frame, and pre facts `LabOk`, `NM`, perm bounds;
   updatecan_sg needs `Fits G Rw lab sr` and `Rw.neighbors.size = G.neighbors.size` (CanonAt), and
   testcanlab_sg needs `CanonSgAt … n` (all rows, i.e. after updatecan). Budgets: isautom 96 -> 152,
   testcanlab 144 -> 184, updatecan 128 -> 152, maketargetcell 312 -> 112 + 152, doref 176 + 912;
   all still under `nodeK 912 = 1936`. `refineFn_contract` (Docall) is in Sp/Lib/Dispatch with the
   sparse contract (`hD.refine1` gone; one slot). RefineSgC needs `SRefinePre` (lab a permutation,
   `ActiveOk`'s starts and card) and `RomInv … sparseBit 512` (Tabs).
3. **Pure model** (`pure` column; `*Pure.lean`, SInv.lean, Sweep.lean, Emit.lean, FrontP, PtnPure):
   the node post is `hexNode` = `Generic.node` at `Sparse.policy`, not dense `node`. Use Sweep.lean's
   policy-generic `…G` lemmas (`firstChildG`, `sweep_true_someG`, `node_true_succG`, …) at
   `Sparse.policy`; drop the dense ones. Invariants: `NodeOk/SweepOkOff/SweepOkFirst` ->
   `SparseNodeOk/SparseSweepOff/SparseSweepFirst` and their lemmas in `NautyVerified.Spec.SparseNodeOk`
   (`sparse_sweepOff_start/child/next`, `sparse_sweepFirst_*`, `sparse_gcaSw_sweepOff`,
   `sparse_store_sweepOff`) and `Spec.SparseInfRun` (`twG`, `sparseInitialC`, `sparseNodeOk_root`).
   The segment proofs compute `Hx.visit`/`Hx.chooseTarget`/`Hx.classify` states; relate them to the
   policy's with Link.lean (`visit_same` needs `Scratch.Bounded` (sparseNodeOk's 3rd conjunct, kept by
   the `*_inv` lemmas) and `SparseVisitOk`; `target_same` needs `SparseTargetOk` incl.
   `Scratch.Valid` after the visit; copy Clight `sparse_visitOk`/`targetOk` from
   `NautyVerified/Proofs/Search/Node/SparseOk.lean`, `SparseLaws.lean` (CompCert modules: copy)),
   then rewrite the post with `NautyStatics_same`. SInv.lean: `SRest`/`SInv.of` are κ-generic except
   `canongSize`; `SInv.root/broken/visitSt` need the sparse `PartOk` facts (`SparseNodeOk₀`, `twG`).
   With wholesale `open Hex.GraphIso.Nauty`, unqualified `visit`/`classify`/`chooseTarget`/`refine`
   are the dense ones: qualify as `Hx.…`.
4. **nauty()** (Fn/Nauty, BackTop/Front*/Seg1): the init_sg call is reached (new segment, `InitSgC`,
   `hDB.init`); check/freedyn/final updatecan are bundle fields; NodesAt at level 1 from
   `sparseNodeOk_init`; `SgInitAt` for canong.

## Files with dense-model names (grep of Fn/Search, Fn/Nauty; columns as above, `open` = wholesale
`open Hex.GraphIso.Nauty` lines the script now hides `Search` from). Files not listed (176 of 242)
have none: expect only script-level issues.

```
Search/Sweep.lean                               927 mem=  0 leaf= 0 pure= 54 open=5
Search/Othernode/Leaf721P.lean                  313 mem= 49 leaf= 6 pure=  0 open=0
Search/SInv.lean                                643 mem= 11 leaf= 0 pure= 26 open=1
Nauty/BackTop.lean                              497 mem= 32 leaf= 2 pure=  0 open=0
Nauty/FrontP.lean                                75 mem=  1 leaf= 0 pure= 28 open=1
Nauty/FrontF.lean                               221 mem= 11 leaf= 0 pure= 10 open=0
Search/Othernode/AutoProcC.lean                 226 mem= 17 leaf= 0 pure=  0 open=0
Search/Othernode/AutoProcM.lean                 151 mem= 16 leaf= 0 pure=  0 open=0
Search/Firstpath/ChooseCall.lean                271 mem= 10 leaf= 2 pure=  0 open=0
Search/Othernode/AutoProcL.lean                 123 mem=  9 leaf= 3 pure=  0 open=0
Search/Othernode/LeafAutoD.lean                 106 mem= 12 leaf= 0 pure=  0 open=0
Search/Othernode/AutoProcE.lean                 152 mem= 10 leaf= 0 pure=  0 open=1
Search/Spec.lean                                274 mem=  7 leaf= 0 pure=  4 open=0
Nauty/FrontD.lean                               279 mem=  5 leaf= 0 pure=  5 open=0
Search/Firstpath/Docall.lean                    121 mem=  4 leaf= 6 pure=  0 open=0
Search/Firstpath/LoopPure.lean                   64 mem=  0 leaf= 0 pure=  9 open=1
Search/Othernode/AutoProcK.lean                 182 mem= 10 leaf= 0 pure=  0 open=0
Search/Othernode/AutoProcG.lean                 194 mem=  9 leaf= 0 pure=  0 open=0
Nauty/Seg1.lean                                 774 mem=  0 leaf= 8 pure=  0 open=0
Search/Firstpath/BodyPure.lean                  179 mem=  0 leaf= 0 pure=  8 open=0
Search/Othernode/InternalP.lean                 201 mem=  6 leaf= 2 pure=  0 open=0
Search/Firstpath/ChildPure.lean                  84 mem=  1 leaf= 0 pure=  4 open=2
Search/Othernode/Better.lean                    112 mem=  7 leaf= 0 pure=  0 open=0
Search/Othernode/ChildN.lean                    339 mem=  0 leaf= 0 pure=  7 open=0
Nauty/FrontG.lean                               138 mem=  3 leaf= 0 pure=  3 open=0
Search/Firstpath/Focus.lean                     136 mem=  6 leaf= 0 pure=  0 open=0
Search/Firstpath/Loop.lean                      204 mem=  0 leaf= 0 pure=  6 open=0
Search/Firstpath/LoopEntry.lean                 140 mem=  3 leaf= 3 pure=  0 open=0
Search/Othernode/AutoProcA.lean                 155 mem=  6 leaf= 0 pure=  0 open=0
Search/Othernode/BodyOtherPure.lean             200 mem=  0 leaf= 0 pure=  6 open=0
Search/Othernode/ChildP.lean                     48 mem=  1 leaf= 0 pure=  4 open=1
Nauty/PtnPure.lean                              157 mem=  0 leaf= 0 pure=  4 open=1
Search/Firstpath/BkCall.lean                    223 mem=  3 leaf= 0 pure=  2 open=0
Search/Firstpath/RefView.lean                   131 mem=  4 leaf= 1 pure=  0 open=0
Search/Othernode/BodyOther.lean                 333 mem=  0 leaf= 0 pure=  5 open=0
Search/Othernode/ChildB.lean                    179 mem=  0 leaf= 0 pure=  5 open=0
Search/Othernode/CmpLib.lean                    167 mem=  5 leaf= 0 pure=  0 open=0
Search/Firstpath/ChooseView.lean                121 mem=  4 leaf= 0 pure=  0 open=0
Search/Othernode/AutoProcI.lean                  97 mem=  4 leaf= 0 pure=  0 open=0
Search/Othernode/AutoProcJ.lean                 182 mem=  4 leaf= 0 pure=  0 open=0
Search/Othernode/Fmproc.lean                    358 mem=  4 leaf= 0 pure=  0 open=0
Search/Firstpath/Adv.lean                       314 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/Fx.lean                        497 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/LeafPure.lean                  147 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/LeafView.lean                  247 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/Loop1.lean                     105 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/Loop2.lean                     287 mem=  0 leaf= 0 pure=  3 open=0
Search/Firstpath/Orb.lean                       167 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/RecLoop.lean                   405 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/SpView.lean                    134 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/Vertex.lean                    202 mem=  0 leaf= 0 pure=  3 open=0
Search/Othernode/ChildH.lean                    149 mem=  3 leaf= 0 pure=  0 open=0
Search/Othernode/ChildM.lean                    338 mem=  3 leaf= 0 pure=  0 open=0
Search/Firstpath/Body.lean                      221 mem=  0 leaf= 0 pure=  2 open=0
Search/Firstpath/Call.lean                      306 mem=  0 leaf= 0 pure=  2 open=0
Search/Othernode/AutoProcF.lean                 136 mem=  2 leaf= 0 pure=  0 open=0
Search/Othernode/ChildD.lean                    197 mem=  0 leaf= 0 pure=  2 open=0
Search/Othernode/LeafAutoF.lean                 379 mem=  2 leaf= 0 pure=  0 open=0
Nauty/ActPure.lean                              122 mem=  0 leaf= 0 pure=  0 open=1
Nauty/Proc.lean                                 139 mem=  1 leaf= 0 pure=  0 open=0
Search/Emit.lean                                684 mem=  0 leaf= 0 pure=  0 open=1
Search/Firstpath/ChoosePure.lean                 36 mem=  0 leaf= 0 pure=  0 open=1
Search/Firstpath/RetPure.lean                    78 mem=  0 leaf= 0 pure=  0 open=1
Search/Firstpath/Run.lean                        55 mem=  1 leaf= 0 pure=  0 open=0
Search/Firstpath/ShortPure.lean                  24 mem=  0 leaf= 0 pure=  0 open=1
Search/Othernode/Entry.lean                     222 mem=  1 leaf= 0 pure=  0 open=0
```
