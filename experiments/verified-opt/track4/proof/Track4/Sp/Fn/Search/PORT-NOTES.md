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

## 5. The search's sparse pure layer (spSearchA)

Built (no sorry, axioms ⊆ propext/Classical.choice/Quot.sound), all `HAND_MAINTAINED` except
RetPure/RefView/ChooseView (script + `HAND_FIXES`):

| file | what |
|---|---|
| `Sp/Fn/Search/SInv.lean` | dense SInv.lean over `Sparse.State`: `SRest` (`canongSize : offsets.size = n + 1`), all generic `SRest.*` steps, `codes_set`, `cmpFirst/cmpCanon`, `brokenSt`, `visitSt` (with `Hx.refine`), `visit_code_lt` (`Sparse.refineWith_code_lt`); **`PartFacts`** (κ-generic copy of the dense structure; model fix `NautyVerified.Spec.SearchInf.PartFacts` → `Track4.Sp.NautyState.PartFacts`), `PartFacts.congr`, `sparse_partFacts`, `sparseNodeOk₀_partFacts`, `sparse_visit_part`; `SInv.broken` (from `Sparse.Ready`, no `ctx/tcLevel` args), `SInv.brokenSt` (SparseSweepOff₀), `SInv.brokenStFirst` (SparseSweepFirst₀); `SInv.visitSt hn0 hn hs (h : sparseNodeOk G first level nc st)` : `SInv (visitSt G.graph …) ∧ PartFacts n level (Sparse.visit …).1 (visitSt …)`; `PartFacts.target_lt` (Hx.maketargetcell; extra `hperm : lab.toList.Perm (range n)`). NOT here: `SRest.classify/classifyCanon` (see below), `SInv.root`. |
| `Sp/Fn/Search/Sweep.lean` (ns `Track4SpSweep`) | §1 verbatim Clight `Node/SparseOk.lean` (`sparse_sweepOff_next`, `sparse_sweepFirst_next`, `sparse_recover_sweepOff₀`, …). §2: `childP/recoverP/afterSweepP` (the policy's ops), `*_same`, **`NautyStatics_childP/recoverP/afterSweepP`** (HexGraphIso's op ↔ the policy's in memory); `firstChild` (dense text at the policy; `firstChild_eq : = Track4Sweep.firstChildG (.ofGraph ctx) …` by rfl), `sweep_true_none/some` (`Generic.sweep true (Sparse.Graph.ofGraph ctx)`), `node_true_succ` (Sparse.visit/chooseTarget, `afterSweepP`); `SweepOkFirst` = SparseSweepFirst₀ ∧ rows ∧ store ∧ `Scratch.Bounded` (flattened so the dense `⟨⟨t, st₂, e, hlevel, …⟩, -⟩` patterns work; `.toSparse`, `.bounded`); `nodeOk_sweepFirst hn0 hn (h : sparseNodeOk …)` (policy's start state), `sparseNodeOk_child hn0 h` (on `childP`), `sweepOkFirst_next hn0 hn h ctx (hctx : ctx = G.graph) fuel hdone` (tcLevel 100, `nautyInf`), `SweepOkFirst.orb_tv1/pos/ge_tv1`, `sweepOkFirst_tc`, `SInv.brokenFirst` (dense shape, ctx/tcLevel unused), `nodeOk_bounds (h : SparseNodeOk …)`, `child_true_eq` (Hex child), `activeOk_childP`, `node_short_autos` (sparse), `sparse_sweep_tc/args`; `export Track4Sweep (shortprune_last)`. |
| `Sp/Fn/Search/Emit.lean` (ns `Track4SpEmit`) | Clight Emitted.lean's Sparse section (`sparseSteps`), `sweepEmFirst` (dense text, `childP`, sparse `firstChild`), `EmLawFirst` (policy ops), `sweepEmFirstG_sparse`, `emWords_eq` (rfl), `emLawFirst`. Generic laws are the dense file's `Track4Emit.*G`. |
| `Firstpath/{LoopPure,ChildPure}.lean` | shims (content in Sweep.lean). `ShortPure` is generic (imported unchanged). |
| `Firstpath/RetPure.lean` | script + HAND_FIXES (`node_short_autos` moved to Sweep). |
| `Firstpath/RefView.lean`, `ChooseView.lean` | script + HAND_FIXES (`SgAt S.g S.gl ctx`, `CanonAt …`, `NausparseAt`). |

Script changes: MODEL_FIXES `Track4Sweep`→`Track4SpSweep`, `Track4Emit`→`Track4SpEmit` (+ the
porter's `end Track4.SpSweep` repair), `naugraphBit`→`sparseBit`,
`sparse_naugraphBit_inRom`→`sparse_sparseBit_inRom`, the PartFacts rename.

**Tracking strategy (decided; the remaining Firstpath files must follow it).** The segments track
the `Hx` states (`st2 = visitSt` with `Hx.refine`, `st3`, `ctOf = Hx.chooseTarget …`, `st6`) up to
the child loop, exactly as dense. The loop runs on the *policy's* states (that is what
`hexNode`'s sweep computes): at the loop entry rewrite `NautyStatics … st6` to the policy's start
state `cheapCheck true level (Sparse.chooseTarget true (.ofGraph ctx) 100 level v.1
(recordFirst level v.2.1 v.2.2)).2.2.2` (v = `Sparse.visit`) with `NautyStatics_same`, from
`visit_same` (needs `Scratch.Bounded` = sparseNodeOk.2.2 and `SparseVisitOk`, built as in
`SInv.visitSt`) and `target_same` (needs `SparseTargetOk` of the recorded state: copy Clight
`sparse_targetOk_node` / `sparse_targetOk` (SparseLaws.lean l.68, l.215; they need
`sameAt_map`, `scratch_valid_sameAt`, `sparse_labPerm'`, all CompCert-free) and drop the
Clight graph witness `⟨G.graph, rfl⟩`), plus a `Same` congruence for `recordFirst`/`cheapCheck`
(record updates not touching canong/order). Numbers: `visit_numcells`, `visit_code`,
`target_eq` give ncv/code/tc/tcell/size equal. Inside the loop: the child's call takes
`childP true level tc tv s'` (rewrite the breakout result with `child_true_eq` then
`NautyStatics_childP`); after `recover` rewrite with `NautyStatics_recoverP`; after the loop
`NautyStatics_afterSweepP`. At the leaf (ncv = n) `firstterminal` of the Hx target state is
`Same` as the policy's (same congruence). In the ported statements replace
`Hex.GraphIso.Nauty.child true …` (Call, RetProc, Vertex's `vEm`, Child) by `Track4SpSweep.childP`,
`Hex.GraphIso.Nauty.recover nautyInf …` (After, Vertex `fc_child`) by `recoverP`,
`Hex.GraphIso.Nauty.sweep true ctx` (Loop `swR`) by `Generic.sweep true (Sparse.Graph.ofGraph ctx)`,
`afterSweep` by `afterSweepP`; BodyPure's `hexNode_true_eq/hexNode_int/emWords_int/pf_st3/
sinv_st2` must be rewritten (hand) against `node_true_succ`/`emLawFirst` above.

**Blocked on other agents.** `Firstpath/Area.lean` needs `Fn.sparseDoref` (the doref entry, from
the ported Doref contract) and `Docall/Refproc` the generalised doref contract (§1.4); every other
Firstpath file imports Docall transitively. `ChooseCall` needs the maketargetcell contract
(Lib/Target shim). `Cheap` imports `Fn.Cheapautom` (use `Track4.Sp.Lib.Dispatch`'s bundle),
`Loop2` imports `Fn.Refine.Pick`, `LeafView` imports `Fn.Refine1.PlaceQuad`: check which generic
helpers they use and import the dense modules directly if image-free.

**For the Othernode agent.** Shared: everything above. Still to write (pattern as the first-path
ones): `SweepOkOff` (= `SparseSweepOff₀ ∧ Store ∧ GcaSw ∧ Bounded`; `sparse_sweepOff_next` is in
Sweep §1, `sparse_sweepOff_start/child` in `Spec.SparseSweepOk`), sparse `otherChild` /
`sweep_false_some` / `node_false_succ` (from `Track4Sweep.otherChildG`/`sweep_false_someG`/
`node_false_succG`, same as the first-path ones), `sweepEm`/`EmLawOff` (`Track4Emit.emLawOffG
(sparseSteps _)` plus a `sweepEmG_sparse` like `sweepEmFirstG_sparse`), `SRest.classify` for
`Hx.classify` (needs `-1 ≤ (Sparse.testcanlab g R lab).1 ≤ 1`: prove with the mvcgen pattern of
`Sparse.testcanlab_bound`; and `Sparse.updatecan_sizes` for `canongSize`), and the classify
`Same` bridge (Hx.classify = Sparse.classify by `classify_eq`, rfl).

## 6. firstpathnode0 call sites and the loop entry (spSearchB)

Built (no sorry, axioms ⊆ propext/Classical.choice/Quot.sound): Firstpath/{Docall, Refproc,
Focus, Code, Hooks, Choose, Choose1, ChooseView, ChooseCall, Choose2, ChoosePure, ChooseProc, Kill,
HookProc, Cheap, Loop0, LoopEntry, Loop1, Loop2, Orb, Adv, Bk}; new hand-maintained
`Sp/Fn/Search/SpFacts.lean`, `Sp/Fn/Search/Bridge.lean` (both shared with othernode0).

**Script.** Hand fixes of ported search files are now *post fixes*: `gen/port_sparse_post.py`
(generated, `POST_FIXES`), literal pairs applied after MODEL_FIXES, each matching once. Workflow:
port, edit the Sp file, `port_sparse.py --mkfix Track4/Fn/X.lean` (re-records X's pairs from the
diff); `--diff` must then be empty. New MODEL_FIXES: `GraphAt S.g S.M S.gw ctx.g` → `SgAt S.g
S.gl ctx`; `CanongAt S.canong S.M x.canong y.samerows` → `CanonAt S.canong S.cl ctx
x.canong.toRows y.samerows`; `Track4.Sp.Fn.{RefineP,Refine1.Place}.` and the imports
`Fn.Refine.Pick`, `Fn.Refine1.PlaceQuad` stay dense (their helpers are image-free; do NOT port
Fn/Refine*, which `--deps` lists). Files using `NausparseAt` need
`open Track4.SparseDispatch (NausparseAt)` (post fix).

**Interface changes (callers must follow).**
* `doref_call` (Docall): extra `(hspre : SRefinePre n level st.lab st.ptn st.active nc)` after
  `hsi`; `Dispatch.refineFn_contract` (Sp/Lib/Dispatch) replaces the local one; `dR` is
  `refineSgD` (`hD.dR_eq`), budget `176 + dR` unchanged. `refproc` (Refproc): same extra `hspre`.
  At the node (Body): `⟨sp_lab_perm hsiSt.labSize hsiSt.labSurj, hnok.2.1.1, hnok.2.1.2⟩`.
* `mtc_call'`, `mtc_call` (ChooseCall): first explicit arg `hD : Dispatch.DispatchBundle UA dR dR`
  (`targetcell_sg` is the bundle's); the caller's `Reserve 312` is kept (`reserve312` splits off
  48 bytes; maketargetcell reserves `112 + targetcellSgD`); the dense `hx : ∃ x < n, level <
  ptn[x]!` is kept (→ `sp_bcount_lt`), perm from `SInv` (`sp_lab_perm`). Othernode's ChooseProc
  (`mtc_call'` twice) must pass `hD`.
* `choose_proc` (ChooseProc), `loop_entry` (LoopEntry): first explicit arg `hD` (cheapautom via
  `hD.cheapautom`, entry `Dispatch.entry_cheapautom`). `mtc_bounds` uses `sparse_targetcell_lt`.
* Loop2: `vP ctx level nc st` (= `Sparse.visit`), `ctP` (`Sparse.chooseTarget true … 100 level
  (vP).1 (recordFirst level (vP).2.1 (vP).2.2)`), `st6P` (`cheapCheck true level (ctP).2.2.2`);
  `sweep_start G hn0 hnl (h : sparseNodeOk G true level nc st) (hnc : (vP G.graph …).1 ≠ n)` gives
  `SweepOkFirst … (st6P …)`; **`loop_bridge G hn0 hnl h`**: `ncvOf = (vP).1`, `ctOf.1/.2.1/.2.2.1
  = ctP…`, `Same (st6 …) (st6P …)`, `Same (firstterminal level ctOf.2.2.2) (firstterminal level
  ctP.2.2.2)`.
* Bridge.lean (ns `Track4.Sp.NautyState`): `Same.recordFirst/cheapCheck/firstterminal`,
  `hxTarget_congr` (Hx.chooseTarget ignores the store), `sp_targetOk`, `sp_targetOk_record`
  (Clight `sparse_targetOk[_node]`, `first = true`), `sp_visitOk`, **`first_bridge`**. Othernode:
  add `Same.compareCodes` (the `split <;> split` proof failed; unfold `compareCodes` with
  `Id.run` and split each `if`) and a `compareCodes` variant of `sp_targetOk_record`.
* SpFacts.lean: `sp_lab_perm` (size + surjective ⇒ `Perm (range n)`), `sp_bcount_lt`.

**Not yet built (hand edits written, untested): BodyPure, Loop (`swR` is now
`Generic.sweep true (Sparse.Graph.ofGraph ctx)`), and the rest of the chain (BkCall … LeafM,
script-ported only).** BodyPure (hand, written): `pf_st3 hn0 hnl (h : sparseNodeOk …)`,
`sinv_st2 hn0 hnl hs h` (no `h1`/`ctx` args; ctx is `G.graph`), `hexNode_true_eq` at
`Generic.node`, `nodeSw`/`hexNode_int`/`emWords_int` over `vP/ctP/st6P` (+`afterSweepP`).
Remaining plan for the loop region: in `Call`'s statements and Vertex's `vEm` replace
`Hex.GraphIso.Nauty.child true` by `Track4SpSweep.childP true` and in the proofs rewrite the
breakout memory with `NautyStatics_childP` (the child's `hN` call takes `childP`); After/Vertex
`fc_child`: `recover` → `recoverP` (`NautyStatics_recoverP`); Tail: `afterSweep` → `afterSweepP`
(`NautyStatics_afterSweepP`). Body `int_proc` (add `hD`): `loop_bridge`, `sweep_start`, run
`loop_entry hD`/`nx0_proc`/`l1_proc` with `hne' := e3 ▸ hne`, then turn l1_proc's `AtHead …
(ncvOf) (ctOf).1 … (st6)` into `AtHead … (vP).1 (ctP).1 … (st6P)` (rewrite e1–e4, `unfold AtHead`,
`NautyStatics_same hsame`) and call `loop_proc` with the policy's values. Leaf (LeafPure/LeafM):
`hexNode_leaf` from `node_true_succ` (`if v.1 = n then (.unwind (level-1) false, firstterminal
level ct.2.2.2)`), memory `firstterminal level (ctOf).2.2.2` → policy's via `loop_bridge`'s last
conjunct and `NautyStatics_same`.

**Unreached call sites of firstpathnode0 (dense STATUS.md rows), sparse discharging lemmas.**
Names are the dense ones under `Track4.Sp.Search.Firstpath` (the files are script ports):
alloc_error (`je` after both `nauty_zalloc`s): `seg_a2`/Alloc.lean (built, spSearchA);
usernodeproc (Hooks): `seg_hook` (built); kill return: `seg_kill` (Kill.lean, built); writemarker
/ userlevelproc after the loop: `seg_t2` (Tail2.lean, built, spSearchA); leaf `n <= 0`:
`seg_la` (LeafA, ported, not built); leaf getcanon skip: `seg_lb` (LeafF, ported, not built);
leaf userlevelproc / usercanonproc (0x40383a, 0x403888, 0x4038d2 in dense): `seg_lc` (LeafK,
ported, not built). The sparse addresses are the porter's (see each file's `c20aNNN` lemmas).

## 7. firstpathnode0 complete (spSearchC)

Built (no sorry; `body_first_full`, `body_first`, `int_proc`, `leaf_obl`, `Same.compareCodes`,
`sp_targetOk_compare`: axioms propext/Classical.choice/Quot.sound): Firstpath/{Loop, BodyPure,
Tail1, TailProc, LeafView, LeafAddr, LeafLib, LeafA..LeafM, LeafPure, Body}; new hand-maintained
`Sp/Fn/Search/Bridge2.lean`, `Sp/Fn/Search/PruneAvx.lean` (not ports; the script never writes
them). All hand edits are recorded as POST_FIXES (`--diff` empty for every Firstpath file).

* **`use_sp_prune_avx`** (PruneAvx.lean): the sparse `use_prune_avx`. The sparse chain registers
  `Track4.Fn.{load,store}Avx_sep` (dense KStep, via `Fn.Refine1.PlaceQuad`) *and*
  `Track4.Sp.Fn.{load,store}Avx_sep` next to `Track4.Sp.Fn.Prune.*`; the command erases both
  KStep pairs. Distinct token so it coexists with the dense one. LeafB imports it; Leaf B..J use
  it (post fixes). **Fn/Nauty ports** using `use_prune_avx` (Seg1, Root1, Front*, Back*, Opt*,
  Dyn*, Orb*, Act, Ptn) need the same: import `Track4.Sp.Fn.Search.PruneAvx`, `use_sp_prune_avx`.
* Loop: `sweepOkFirst_next … (ctxOf G) rfl …`. TailProc unchanged (dense `afterSweep` in
  `tail_proc`'s statement); Body converts with `Track4SpSweep.NautyStatics_afterSweepP` at the
  tail's `hret`.
* LeafPure: `hexNode_leaf`/`emWords_leaf` take `hnc : (vP ctx level nc st).1 = n` and give
  `firstterminal level (ctP …).2.2.2` (policy's); `canonAt_zero` (CanonAt at `samerows = 0`,
  `baseRows R 0 = 0`) replaces `canongAt_zero`.
* LeafM `leaf_obl`: `loop_bridge`'s `e1` (ncvOf = vP.1) and last conjunct turn the memory's
  `firstterminal (ctOf …)` into the policy's via `NautyStatics_same`.
* Body: `int_proc` takes `hDB` (after `dR`); restates `loop_bridge`'s conjuncts at `ctxOf G` by
  type ascription (then `rw [← e1, ← e2, ← e3, ← e4]` on `AtHead` works), `simp only
  [← NautyStatics_same hsame]` under AtHead's binders; `loop_proc` at `vP/ctP/st6P`.
  `body_first`: `sinv_st2 hn0 hnl hsiSt hnok`, `pf_st3 hn0 hnl hnok`, refproc's `hspre`,
  `choose_proc hDB`.
* **For othernode0** (Bridge2.lean, ns `Track4.Sp.NautyState`): `compareCodes_with` (commutes
  with `{s with canong := c, order := o}`), `compareCodes_canong`, `Same.compareCodes`,
  `sp_targetOk_compare (h : SparseNodeOk₀ G false level nc st)` : `SparseTargetOk level v.1
  (compareCodes level v.2.1 v.2.2)` (v = `Sparse.visit (.ofGraph G.graph) level nc st`; from
  `(hni.visit_ready hn0 hlevel).compare _`.ready).
* Unreached leaf sites (section 6 list): `seg_la` (LeafA), `seg_lb` (LeafF), `seg_lc` (LeafK) now
  built.

## 6. `othernode0` (spOtherA)

**Pure layer (hand-maintained, build, no sorry):**

| file | what |
|---|---|
| `Sp/Fn/Search/SweepOff.lean` (ns `Track4SpSweep`) | `otherChild` (dense text at the policy: `childP false`, `recoverP`; `otherChild_eq` is `rfl` against `Track4Sweep.otherChildG (.ofGraph ctx)`), `sweep_false_none/some`, `node_false_succ` (`Sparse.visit`, `compareCodes`, `Sparse.chooseTarget`, `Sparse.classify`, `leafExit`, `cheapCheck`, `afterSweepP false`); **`SweepOkOff G level nc tc cell cursor st`** := `SparseSweepOff₀ ∧ Sparse.Store G.graph st ∧ GcaSw level st ∧ Scratch.Bounded` (`.1` is the renamed-run part as dense `SweepOkOff.1`; `.toSparse`, `.bounded`, `.gca`, `.pos`); `nodeOk_sweepOff hn0 hn (h : sparseNodeOk G false …) tcLevel : lx.1 = .done → SweepOkOff … (cheapCheck false level lx.2)` (the policy's states); `sweepOkOff_tc`; `sparseNodeOk_childOff hn0 h : sparseNodeOk G false (level+1) (nc+1) (childP false level tc tv st)`; `sweepOkOff_next hn0 hn h ctx (hctx : ctx = G.graph) fuel hdone` (tcLevel 100, `nautyInf`). |
| `Sp/Fn/Search/EmitOff.lean` (ns `Track4SpEmit`) | `procExit`/`procWords` (dense text, `Hx.classify`), `sweepEm` (`childP false`, sparse `otherChild`), `EmLawOff` (policy ops), `sweepEmG_sparse`, `EmLawOff.ofG`, **`emLawOff ctx : EmLawOff (Track4.Sp.Search.emWords ctx) ctx`** (from `Track4Emit.emLawOffG (sparseSteps _)`). |
| `Sp/Fn/Search/Othernode/ClassifyPure.lean` (ns `Track4.Sp.NautyState`) | `sparse_testcanlab_range` (`-1 ≤ c ≤ 1`, prefix `≤ n`; mvcgen as `Sparse.testcanlab_bound`), `sparse_update_offsets` (`Sparse.updatecan_sizes`), **`SRest.classify`** for `Track4.Sp.Hx.classify` (same statement as dense: `SRest (Hx.classify …).2 ∧ ∀ sr, … = .better sr → sr ≤ n`). |
| `Sp/Fn/Search/Othernode/ChildP.lean` | hand-maintained wrappers: `sweepOkOff_tc'` (on `SparseSweepOff₀`, so dense `sweepOkOff_tc' h.1` call sites work), `sparseNodeOk_childOff` (at `childP false`), `child_false_eq` (HexGraphIso's `child false`, rfl). |

**Tracking (as section 5).** Segments track HexGraphIso/`Hx` states; the child call is made on the
policy's `Track4SpSweep.childP false level tc tv st` (ChildD: `hN false (childP …)`, memory
rewritten with `← NautyStatics_childP`); after `recover` the process lemmas (ChildM `orec_proc`
and later) carry `recoverP` (rewrite `← NautyStatics_recoverP` on the memory the clamps give);
ChildN's `oswR` is `Generic.sweep false (Sparse.Graph.ofGraph ctx)`; `ocR` is the sparse
`otherChild`. Statements: `NautyVerified.Spec.SearchInf.SweepOkOff` → `Track4SpSweep.SweepOkOff`,
`SweepOkOff₀` → `SparseSweepOff₀` (ChildB `SweepOkOff₀.pos'` proved by `sparse_sweep_args`).

**Script.** `HAND_FIXES` (spOtherA block after `_MTC_FIXES`): 14 Othernode modules where the
porter keeps `open Track4.Search.Firstpath (Env Outer …)` (Alloc, AutoFirst3, ChildG, ChildK,
ChooseT, ChooseU, Compare, CompareProc, Fmseg, Head, InternalP, LeafAutoG, Refcall, Target) get
`open Track4.Sp.Search.Firstpath (`. Hand edits of ported Othernode files are recorded with
spSearchB's `--mkfix` (gen/port_sparse_post.py).

**Othernode-specific hand fixes so far:** `Refproc` (`orefproc` takes `hspre : SRefinePre n level
st.lab st.ptn st.active nc`, passed to the sparse `doref_call`); `ChooseProc` (`open Track4.Sp.Hx
(chooseTarget maketargetcell)`; `omtc_bounds` via `sparse_targetcell_lt` + `sp_lab_perm`, any
hint); `ChildB`, `ChildD`, `ChildM`, `ChildN`, `RetC` (child/recover/sweep/SweepOkOff as above).

**Unreached call sites of `othernode0` (dense STATUS rows; sparse othernode0 = dense + 0x50,
same instruction count, chunk019 index-for-index).** Each dense discharging lemma has the same
name in `Track4.Sp.Search.Othernode` (mechanical port; the guards read the same `bssOf` fields):

| dense site → sparse site | guard | sparse lemma |
|---|---|---|
| alloc_error 0x402fa7 → 0x402ff7 (`je` 0x402b6f, 0x402b8f) | zalloc NULL | `oseg_a2`, `oseg_a3` (Sp/…/Othernode/Alloc.lean, built), `oalloc_proc`/`ohead_proc` (Head.lean, built) |
| kill return 0x402234 → 0x402284 | `killRequest = 0` | `oseg_kill` (Found.lean, built) |
| usernodeproc 0x40237d → 0x4023cd | `usernodeproc = 0`, getcanon | `oseg_t1`, `oseg_t2`, `oseg_t4` (Target.lean; building) |
| usercanonproc 0x402560 → 0x4025b0 | `usercanonproc = 0` | `oseg_uc` (Canonproc.lean; not yet built) |
| shortprune 0x402a4e → 0x402a9e | `needshortprune = 0` | `oseg_i0` (InternalA.lean; building) |
| pruneset 0x4028d3 → 0x402923 | `doschreier = 0` | `oseg_ds` (ChildI.lean; not yet built) |
| getcanon skip `je` 0x4027fb → 0x40284b | `getcanon = 1` | `ocl3` (ChildK.lean; not yet built) |
| leaf `jg` 0x402c72 → 0x402cc2 | testcanlab = -1 | `oseg_s656n` (Leaf721C.lean; not yet built) |
| writeperm 0x402d01, 0x402f4c → 0x402d51, 0x402f9c | `writeautoms = 0` | `oseg_oj476` (AutoOj), `oseg_ua786` (AutoUa2); not yet built |
| addgenerator 0x402d22, 0x402f74 → 0x402d72, 0x402fc4 | `doschreier = 0` | `oseg_uad` k=504/802 (AutoUa3); not yet built |
| userautomproc 0x4029e7, 0x402ed2 → 0x402a37, 0x402f22 (reached) | — | `UserautomC` at 0x402030 (`Sp/Fn/Search/Spec.lean` `Tabs`/bundle) |

## 8. `othernode0` body (spOtherB)

Built (lake, no sorry; `body_other_at`/`body_other_of` axioms propext/Classical.choice/Quot.sound):
Othernode/{ChildN, BodyOtherPure, BodyOther, Better, Fmseg, Fmproc, Autos, AutoFirst, AutoFirst2..4,
AutoFirstR, AutoOj, AutoOjP, AutoOjT, AutoUa, AutoUa2, AutoUa3, AutoProcT, LeafAutoA, LeafAutoB,
LeafAutoB1..3, Canonproc, PruneProc, Rip4}. All hand edits are POST_FIXES (`--diff` empty).

* **Switch point.** The segments up to `ochoose_proc` track `Hx` states (`ncvOf`, `ocmpOf`,
  `octOf`). BodyOtherPure's `other_bridge hn0 hnl (h : sparseNodeOk G false …)` gives `ncvOf = ovP.1`,
  `octOf.1/.2.1/.2.2.1 = octP`'s and `Same octOf.2.2.2 octP.2.2.2` (`ovP`/`ocmpP`/`octP`/`oclP` = the
  policy's `Sparse.visit`/`compareCodes`/`Sparse.chooseTarget false`/`Sparse.classify`). BodyOther's
  `ochosen_congr` turns `OChosen … (ncvOf) code (octOf)` into `OChosen … (ovP).1 code (octP)`
  (`NautyStatics_same`); `OLeafFirst`/`OLeafSecond` are then applied at `ct := octP`, `nc := ovP.1`.
  Since they quantify over `ct` and `Hx.classify = Sparse.classify` (rfl), the leaf files keep their
  statements and no `classify`/`leafExit` `Same` bridge is needed.
* BodyOtherPure (policy versions of dense NodeProc/NodeExit/NodeBound facts): `oproc_leafI` (LeafI ∧
  Sent at `octP`), `ogca_ct`, `oclassify_internal`/`oclassify_int`, `onode_hDone` (`ovP.1 < n ∧
  0 ≤ octP.1`), `onodeOk_unwind_lt` (`Generic.bound_node`), `opf_cmp`, `osinv_st2`, `ohexNode_leaf/int/
  none`, `oemWords_leaf/int`, `oafterSweepP_false` (rfl). `oint_path` takes `hDB` (for `oint_cheap`).
* Better: `canonAt_mono` (CanonRowsI monotone in `sr`) replaces `canongAt_mono`.
* **Unreached sites now built:** `oseg_uc` (Canonproc), `oseg_oj476` (AutoOj), `oseg_ua786` (AutoUa2),
  `oseg_uad` (AutoUa3), `ocl3` (ChildK). `oseg_s656n` (Leaf721C) not yet built.
* **Missing:** `Track4.Sp.Fn.EmitGenerator` (AutoUaP imports it; `port_sparse.py
  Track4/Fn/EmitGenerator.lean` ports it cleanly, `Emit.sparse_userautom : Search.UserautomC`).
  Until it exists AutoUaP, AutoProcD..H/J/K, LeafFull, LeafFullA, LeafFull2 cannot build, and lake
  never reached the other leaf files (Leaf721*, LeafEq, LeafCanon, LeafDispatch, LeafAutoC..G,
  AutoProcA..C/I/L/M, Better{Copy,Entry,Leaf,Loop,Pure,Seg,Stats,Tail}).

## 9. `othernode0` leaf side complete (spOtherC)

Built (lake, no sorry; `body_other_full`, `oleaf_first_full`, `oleaf_full2`, `o721_proc`,
`oseg_s656n`, `ostore_fits`: axioms propext/Classical.choice/Quot.sound): Othernode/{BetterCopy,
BetterLoop, BetterTail, BetterEntry, BetterLeaf, LeafCanon, LeafDispatch, LeafAutoC..G, AutoFirst5,
AutoUaP, AutoProcA..M, Leaf721A/B/C/P/L, LeafEq, LeafFull, LeafFullA, LeafFull2}, new
hand-maintained **Othernode/LeafSpec.lean**. All hand edits are POST_FIXES (`--diff` empty).

* **Final spec:** `Track4.Sp.Search.Othernode.body_other_full dR hdR hDB G S : ∀ level, level ≤ n →
  NodesAt dR G S (level + 1) → ∀ st nc chain O R ra, nodeSpec dR G false S st level nc chain O R ra`
  (end of LeafFull2; `body_other_at` at `oleaf_first_full`, `oleaf_full2`).
* **Statement changes (BodyOther):** `OLeafFirst UA dR` / `OLeafSecond UA dR` now take
  `Dispatch.DispatchBundle UA dR dR` first (the leaf calls `isautom_sg`, `updatecan_sg`,
  `testcanlab_sg` through `hDB`), ask `328 ≤ E.D` (was 288: `testcanlabSgD = 184`), and an extra
  `Fits ctx ct.2.2.2.canong.toRows ct.2.2.2.canonlab ct.2.2.2.samerows` after the `canonlab`
  hypotheses. `body_other_of` supplies it by `ostore_fits (ostore_octP hn0 _ hnok 100)`
  (`Sparse.Store` at `octP`, from `sparseNodeOk`'s `Store` via `sparse_store_sweepOff`).
* **LeafSpec** (ns `Track4.Sp.Search.Othernode`): `ocanonTestS`, `oclassifyCanon` (dense
  `canonTestS`/`classifyCanon` text over `Hx.updatecan`/`Hx.testcanlab`), `oclassify_eq` (dense
  `classify_eq` shape for `Hx.classify`, via `Sparse.classify_eq` and `oclassifyCanon_eq :
  oclassifyCanon = Sparse.canonVerdict`), `ocanonTestS_sr`, `oclassifyCanon_cases`,
  `otestcanlab_range`, `ostore_fits` (Clight `sparse_store_fits` against `SparseDispatch.Fits`),
  `ostore_octP`.
* **Budgets:** Leaf721A's `oseg_w0` reserves 152 (`hED : 296 ≤ E.D`), Leaf721B's `oseg_w1` 184
  (`328 ≤ E.D`), AutoProcL's `oiso_call` 152 (`296 ≤ E.D`); `o721_proc`/`o721_leaf`/`oleaf_full`/
  `ocanon115` take `hDB` and `328 ≤ E.D`. `oiso_call`'s frame is now `OSW … ⋆ (Heap ⋆ X)`
  (isautom_sg needs `HeapS`; `rw [← Dispatch.Heap_eq]` to return to `Heap`).
* `OKeep S ctx st chain` (LeafAutoD) takes `ctx` (it holds `CanonAt … ctx …`); AutoProcL's
  `OKeepN`/`okeep_eq` split off `NausparseAt` for the isautom frame.
* BetterCopy's AVX quad loop: `import Track4.Sp.Fn.Search.PruneAvx`, `Track4.Sp.Fn.Shortprune`
  (Prune's kspecs) and `use_sp_prune_avx` in its second section.
* AutoProcE: the porter split `open NautyVerified.Spec … Hex.GraphIso.Nauty in` into two lines;
  the second needs `hiding Search in` too (script issue, post fix).
* Unreached site `oseg_s656n` (Leaf721C) built; all othernode0 sites of section 6 are now built.
