import Track4.Sp.Lib.NautyStateRegion
import Track4.Sp.Lib.Nauty
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Search.Search
import HexGraphIso.Nauty.Invariant.OrbitComplete

/-!
# nauty's state in the sparse image

The memory representation predicates the contracts of `refine`, `refine1`, `doref`,
`targetcell`, `testcanlab`, `updatecan`, `firstpathnode0`, `othernode0`, `nauty` and
`densenauty` are stated with. They restate the Clight development's
(`NautyVerified/Proofs/Search/State.lean`: `SLoc`, `SearchAt`; `Refine/State.lean`;
`Graph/Rows.lean`) over Kraken memory in separation logic, with the same abstraction to
HexGraphIso's `Search n` (`st`), so the pure lemmas of `NautyVerified/Spec` apply unchanged.

Every array is a `CellsAt k a vs n`: `int` arrays `k = 4` (`arrInt`), `short` arrays `k = 2`,
setword arrays `k = 8` (`words`: the `BitVec.toInt` of each word; set membership is
`SetRep`, most significant bit first), pointers `k = 8` (the address as a natural number,
`ptr`).

* `GraphAt g M gw rows`: the graph, `n` rows of `M` setwords (`gw`); row `v` represents
  `rows[v]`.
* `PartAt lab ptn n level labv ptnv`: the `lab`/`ptn` arrays and the facts making them a
  partition nest whose finest level is closed at `level` (the `targetcell` precondition).
* The file-scope variables are three `Region`s of cells at fixed addresses (`nautyR` for
  `nauty.c`, `nautilR`, `nausparseR`; the enumerations `NautyF`, `NautilF`, `NausparseF` list each
  static with its offset and width), and a `statsblk` is the region `statsR sb`.
* `NautyStatics S ctx st pre nsp chain`: memory holds HexGraphIso's search state `st` for the
  graph `ctx`, mirroring `SearchAt` field by field: nauty.c's statics (`bssOf`, from `S`, `st`,
  `nsp` and the head of the target-cell list), the caller's `statsblk` (`statsOf`), the arrays
  (`ArraysAt`), nausparse.c's and nautil.c's work arrays (`WorkAt`) and the target-cell list
  (`TcChainAt`), with `SInv st` and the size facts `S.Ok n`.

Rows of the gcc binary's layout that the Clight development did not have, or has differently:
see the report in `NautyStateSpec.lean`'s header.
-/

namespace Track4.Sp.NautyState

open Std Std.ExtHashMap
open Kraken.Stack (Owned)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet Search)

/-! ## Values of cells -/

/-- A pointer as the value of an 8-byte cell. -/
abbrev ptr (p : BitVec 64) : Int := (p.toNat : Int)

/-- A signed `int` array holding `o`. -/
def intsZ (o : Array Int) : Nat → Int := fun i => o[i]!

/-! ## Function addresses (the sparse image's symbol table) -/

abbrev isautomA : Int := 0x409a80
abbrev testcanlabA : Int := 0x409ca0
abbrev updatecanA : Int := 0x409200
abbrev refineA : Int := 0x40aa40
abbrev refine1A : Int := 0x40aa40
abbrev cheapautomA : Int := 0x409530
abbrev targetcellA : Int := 0x409610
abbrev nausparseFreedynA : Int := 0x4090e0
abbrev nausparseCheckA : Int := 0x4095b0
abbrev emitGeneratorA : Int := 0x402030

/-! ## The regions of statics -/

/-- The file-scope variables of `nauty.c` in the sparse image's `.bss`, from `0x4341a0` (`0x1fc` bytes), in address order (`nm`; every one is read through RIP-relative operands in `nauty`, `firstpathnode0` and `othernode0`). -/
inductive NautyF where
  /-- `gens` (schreier.c group, unused: doschreier = 0), 8 bytes at offset 0x000. -/
  | gens
  /-- `gp` (schreier.c group, unused), 8 bytes at offset 0x008. -/
  | gp
  /-- `fmptr`: the next free `(fix, mcr)` pair of the workspace, 8 bytes at offset 0x010. -/
  | fmptr
  /-- `worktop`: the end of the workspace, 8 bytes at offset 0x018. -/
  | worktop
  /-- `workspace`, 8 bytes at offset 0x020. -/
  | workspace
  /-- `alloc_m`: the size of every target cell, 4 bytes at offset 0x028. -/
  | allocM
  /-- padding, 4 bytes at offset 0x02c. -/
  | pad0
  /-- `tcnode0.next`: the head of the target-cell list, 8 bytes at offset 0x030. -/
  | tc0next
  /-- `tcnode0.tcellptr` (unused), 8 bytes at offset 0x038. -/
  | tc0cell
  /-- `active_sz`, 8 bytes at offset 0x040. -/
  | activeSz
  /-- `active`, 8 bytes at offset 0x048. -/
  | active
  /-- `firsttc_sz`, 8 bytes at offset 0x050. -/
  | firsttcSz
  /-- `firsttc`, 8 bytes at offset 0x058. -/
  | firsttc
  /-- `canoncode_sz`, 8 bytes at offset 0x060. -/
  | canoncodeSz
  /-- `canoncode`, 8 bytes at offset 0x068. -/
  | canoncode
  /-- `firstcode_sz`, 8 bytes at offset 0x070. -/
  | firstcodeSz
  /-- `firstcode`, 8 bytes at offset 0x078. -/
  | firstcode
  /-- `canonlab_sz`, 8 bytes at offset 0x080. -/
  | canonlabSz
  /-- `canonlab`, 8 bytes at offset 0x088. -/
  | canonlab
  /-- `firstlab_sz`, 8 bytes at offset 0x090. -/
  | firstlabSz
  /-- `firstlab`, 8 bytes at offset 0x098. -/
  | firstlab
  /-- `fixedpts_sz`, 8 bytes at offset 0x0a0. -/
  | fixedptsSz
  /-- `fixedpts`, 8 bytes at offset 0x0a8. -/
  | fixedpts
  /-- `workperm_sz`, 8 bytes at offset 0x0b0. -/
  | workpermSz
  /-- `workperm`, 8 bytes at offset 0x0b8. -/
  | workperm
  /-- `defltwork_sz` (unused: densenauty supplies the workspace), 8 bytes at offset 0x0c0. -/
  | defltworkSz
  /-- `defltwork`, 8 bytes at offset 0x0c8. -/
  | defltwork
  /-- `needshortprune`, 4 bytes at offset 0x0d0. -/
  | needshortprune
  /-- `cosetindex`, 4 bytes at offset 0x0d4. -/
  | cosetindex
  /-- `stabvertex`, 4 bytes at offset 0x0d8. -/
  | stabvertex
  /-- `canonlevel`, 4 bytes at offset 0x0dc. -/
  | canonlevel
  /-- `samerows`, 4 bytes at offset 0x0e0. -/
  | samerows
  /-- `comp_canon`, 4 bytes at offset 0x0e4. -/
  | compCanon
  /-- `eqlev_canon`, 4 bytes at offset 0x0e8. -/
  | eqlevCanon
  /-- `eqlev_first`, 4 bytes at offset 0x0ec. -/
  | eqlevFirst
  /-- `allsamelevel`, 4 bytes at offset 0x0f0. -/
  | allsamelevel
  /-- `noncheaplevel`, 4 bytes at offset 0x0f4. -/
  | noncheaplevel
  /-- `gca_canon`, 4 bytes at offset 0x0f8. -/
  | gcaCanon
  /-- `gca_first`, 4 bytes at offset 0x0fc. -/
  | gcaFirst
  /-- `invarsuclevel`, 4 bytes at offset 0x100. -/
  | invarsuclevel
  /-- padding, 4 bytes at offset 0x104. -/
  | pad1
  /-- `invsuccesses`, 8 bytes at offset 0x108. -/
  | invsuccesses
  /-- `invapplics`, 8 bytes at offset 0x110. -/
  | invapplics
  /-- `stats`, 8 bytes at offset 0x118. -/
  | stats
  /-- `orbits`, 8 bytes at offset 0x120. -/
  | orbits
  /-- `canong`, 8 bytes at offset 0x128. -/
  | canong
  /-- `g`, 8 bytes at offset 0x130. -/
  | g
  /-- `n`, 4 bytes at offset 0x138. -/
  | n
  /-- `m`, 4 bytes at offset 0x13c. -/
  | m
  /-- `dispatch.isautom`, 8 bytes at offset 0x140. -/
  | dIsautom
  /-- `dispatch.testcanlab`, 8 bytes at offset 0x148. -/
  | dTestcanlab
  /-- `dispatch.updatecan`, 8 bytes at offset 0x150. -/
  | dUpdatecan
  /-- `dispatch.refine`, 8 bytes at offset 0x158. -/
  | dRefine
  /-- `dispatch.refine1`, 8 bytes at offset 0x160. -/
  | dRefine1
  /-- `dispatch.cheapautom`, 8 bytes at offset 0x168. -/
  | dCheapautom
  /-- `dispatch.targetcell`, 8 bytes at offset 0x170. -/
  | dTargetcell
  /-- `dispatch.freedyn`, 8 bytes at offset 0x178. -/
  | dFreedyn
  /-- `dispatch.check`, 8 bytes at offset 0x180. -/
  | dCheck
  /-- `dispatch.init`, 8 bytes at offset 0x188. -/
  | dInit
  /-- `dispatch.cleanup`, 8 bytes at offset 0x190. -/
  | dCleanup
  /-- `outfile`, 8 bytes at offset 0x198. -/
  | outfile
  /-- `invarproc`, 8 bytes at offset 0x1a0. -/
  | invarproc
  /-- `usercanonproc`, 8 bytes at offset 0x1a8. -/
  | usercanonproc
  /-- `userlevelproc`, 8 bytes at offset 0x1b0. -/
  | userlevelproc
  /-- `userautomproc`, 8 bytes at offset 0x1b8. -/
  | userautomproc
  /-- `usernodeproc`, 8 bytes at offset 0x1c0. -/
  | usernodeproc
  /-- `invararg`, 4 bytes at offset 0x1c8. -/
  | invararg
  /-- `maxinvarlevel`, 4 bytes at offset 0x1cc. -/
  | maxinvarlevel
  /-- `mininvarlevel`, 4 bytes at offset 0x1d0. -/
  | mininvarlevel
  /-- `tc_level`, 4 bytes at offset 0x1d4. -/
  | tcLevel
  /-- `linelength`, 4 bytes at offset 0x1d8. -/
  | linelength
  /-- `doschreier`, 4 bytes at offset 0x1dc. -/
  | doschreier
  /-- `cartesian`, 4 bytes at offset 0x1e0. -/
  | cartesian
  /-- `domarkers`, 4 bytes at offset 0x1e4. -/
  | domarkers
  /-- `writeautoms`, 4 bytes at offset 0x1e8. -/
  | writeautoms
  /-- `digraph`, 4 bytes at offset 0x1ec. -/
  | digraph
  /-- `getcanon`, 4 bytes at offset 0x1f0. -/
  | getcanon
  /-- padding, 4 bytes at offset 0x1f4. -/
  | pad2
  /-- `nauty_kill_request` (`volatile`; nothing stores to it), 4 bytes at offset 0x1f8. -/
  | killRequest
  deriving DecidableEq, Repr

namespace NautyF

/-- The field's offset from the start of the region. -/
def off : NautyF → Nat
  | .gens => 0x000
  | .gp => 0x008
  | .fmptr => 0x010
  | .worktop => 0x018
  | .workspace => 0x020
  | .allocM => 0x028
  | .pad0 => 0x02c
  | .tc0next => 0x030
  | .tc0cell => 0x038
  | .activeSz => 0x040
  | .active => 0x048
  | .firsttcSz => 0x050
  | .firsttc => 0x058
  | .canoncodeSz => 0x060
  | .canoncode => 0x068
  | .firstcodeSz => 0x070
  | .firstcode => 0x078
  | .canonlabSz => 0x080
  | .canonlab => 0x088
  | .firstlabSz => 0x090
  | .firstlab => 0x098
  | .fixedptsSz => 0x0a0
  | .fixedpts => 0x0a8
  | .workpermSz => 0x0b0
  | .workperm => 0x0b8
  | .defltworkSz => 0x0c0
  | .defltwork => 0x0c8
  | .needshortprune => 0x0d0
  | .cosetindex => 0x0d4
  | .stabvertex => 0x0d8
  | .canonlevel => 0x0dc
  | .samerows => 0x0e0
  | .compCanon => 0x0e4
  | .eqlevCanon => 0x0e8
  | .eqlevFirst => 0x0ec
  | .allsamelevel => 0x0f0
  | .noncheaplevel => 0x0f4
  | .gcaCanon => 0x0f8
  | .gcaFirst => 0x0fc
  | .invarsuclevel => 0x100
  | .pad1 => 0x104
  | .invsuccesses => 0x108
  | .invapplics => 0x110
  | .stats => 0x118
  | .orbits => 0x120
  | .canong => 0x128
  | .g => 0x130
  | .n => 0x138
  | .m => 0x13c
  | .dIsautom => 0x140
  | .dTestcanlab => 0x148
  | .dUpdatecan => 0x150
  | .dRefine => 0x158
  | .dRefine1 => 0x160
  | .dCheapautom => 0x168
  | .dTargetcell => 0x170
  | .dFreedyn => 0x178
  | .dCheck => 0x180
  | .dInit => 0x188
  | .dCleanup => 0x190
  | .outfile => 0x198
  | .invarproc => 0x1a0
  | .usercanonproc => 0x1a8
  | .userlevelproc => 0x1b0
  | .userautomproc => 0x1b8
  | .usernodeproc => 0x1c0
  | .invararg => 0x1c8
  | .maxinvarlevel => 0x1cc
  | .mininvarlevel => 0x1d0
  | .tcLevel => 0x1d4
  | .linelength => 0x1d8
  | .doschreier => 0x1dc
  | .cartesian => 0x1e0
  | .domarkers => 0x1e4
  | .writeautoms => 0x1e8
  | .digraph => 0x1ec
  | .getcanon => 0x1f0
  | .pad2 => 0x1f4
  | .killRequest => 0x1f8

/-- The field's width in bytes. -/
def width : NautyF → Nat
  | .gens => 8
  | .gp => 8
  | .fmptr => 8
  | .worktop => 8
  | .workspace => 8
  | .allocM => 4
  | .pad0 => 4
  | .tc0next => 8
  | .tc0cell => 8
  | .activeSz => 8
  | .active => 8
  | .firsttcSz => 8
  | .firsttc => 8
  | .canoncodeSz => 8
  | .canoncode => 8
  | .firstcodeSz => 8
  | .firstcode => 8
  | .canonlabSz => 8
  | .canonlab => 8
  | .firstlabSz => 8
  | .firstlab => 8
  | .fixedptsSz => 8
  | .fixedpts => 8
  | .workpermSz => 8
  | .workperm => 8
  | .defltworkSz => 8
  | .defltwork => 8
  | .needshortprune => 4
  | .cosetindex => 4
  | .stabvertex => 4
  | .canonlevel => 4
  | .samerows => 4
  | .compCanon => 4
  | .eqlevCanon => 4
  | .eqlevFirst => 4
  | .allsamelevel => 4
  | .noncheaplevel => 4
  | .gcaCanon => 4
  | .gcaFirst => 4
  | .invarsuclevel => 4
  | .pad1 => 4
  | .invsuccesses => 8
  | .invapplics => 8
  | .stats => 8
  | .orbits => 8
  | .canong => 8
  | .g => 8
  | .n => 4
  | .m => 4
  | .dIsautom => 8
  | .dTestcanlab => 8
  | .dUpdatecan => 8
  | .dRefine => 8
  | .dRefine1 => 8
  | .dCheapautom => 8
  | .dTargetcell => 8
  | .dFreedyn => 8
  | .dCheck => 8
  | .dInit => 8
  | .dCleanup => 8
  | .outfile => 8
  | .invarproc => 8
  | .usercanonproc => 8
  | .userlevelproc => 8
  | .userautomproc => 8
  | .usernodeproc => 8
  | .invararg => 4
  | .maxinvarlevel => 4
  | .mininvarlevel => 4
  | .tcLevel => 4
  | .linelength => 4
  | .doschreier => 4
  | .cartesian => 4
  | .domarkers => 4
  | .writeautoms => 4
  | .digraph => 4
  | .getcanon => 4
  | .pad2 => 4
  | .killRequest => 4

/-- The fields in address order. -/
def all : List NautyF :=
  [.gens, .gp, .fmptr, .worktop, .workspace, .allocM, .pad0, .tc0next, .tc0cell, .activeSz,
   .active, .firsttcSz, .firsttc, .canoncodeSz, .canoncode, .firstcodeSz, .firstcode,
   .canonlabSz, .canonlab, .firstlabSz, .firstlab, .fixedptsSz, .fixedpts, .workpermSz,
   .workperm, .defltworkSz, .defltwork, .needshortprune, .cosetindex, .stabvertex, .canonlevel,
   .samerows, .compCanon, .eqlevCanon, .eqlevFirst, .allsamelevel, .noncheaplevel, .gcaCanon,
   .gcaFirst, .invarsuclevel, .pad1, .invsuccesses, .invapplics, .stats, .orbits, .canong, .g,
   .n, .m, .dIsautom, .dTestcanlab, .dUpdatecan, .dRefine, .dRefine1, .dCheapautom, .dTargetcell,
   .dFreedyn, .dCheck, .dInit, .dCleanup, .outfile, .invarproc, .usercanonproc, .userlevelproc,
   .userautomproc, .usernodeproc, .invararg, .maxinvarlevel, .mininvarlevel, .tcLevel,
   .linelength, .doschreier, .cartesian, .domarkers, .writeautoms, .digraph, .getcanon, .pad2,
   .killRequest]

theorem mem_all (f : NautyF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end NautyF

/-- `nautil.c`'s `labelorg` and its `DYNALLSTAT(int,workperm,workperm_sz)` pair, from `0x43439c` (`0x14` bytes). -/
inductive NautilF where
  /-- `labelorg`, 4 bytes at offset 0x0. -/
  | labelorg
  /-- `workperm_sz`, 8 bytes at offset 0x4. -/
  | workpermSz
  /-- `workperm`, 8 bytes at offset 0xc. -/
  | workperm
  deriving DecidableEq, Repr

namespace NautilF

/-- The field's offset from the start of the region. -/
def off : NautilF → Nat
  | .labelorg => 0x0
  | .workpermSz => 0x4
  | .workperm => 0xc

/-- The field's width in bytes. -/
def width : NautilF → Nat
  | .labelorg => 4
  | .workpermSz => 8
  | .workperm => 8

/-- The fields in address order. -/
def all : List NautilF :=
  [.labelorg, .workpermSz, .workperm]

theorem mem_all (f : NautilF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end NautilF

/-- `nausparse.c`'s `DYNALLSTAT` pairs, from `0x4343b0` (`0x70` bytes), in address order
(`nm`): `snwork` (`sparsenauty`'s workspace, a set array), the `int` arrays `work4`..`work1`
and the `short` arrays `vmark2`, `vmark1`. (`vmark1_val`, `vmark2_val` are in `.data`, not here.) -/
inductive NausparseF where
  /-- `snwork_sz`, 8 bytes at offset 0x00. -/
  | snworkSz
  /-- `snwork`, 8 bytes at offset 0x08. -/
  | snwork
  /-- `work4_sz`, 8 bytes at offset 0x10. -/
  | work4Sz
  /-- `work4`, 8 bytes at offset 0x18. -/
  | work4
  /-- `work3_sz`, 8 bytes at offset 0x20. -/
  | work3Sz
  /-- `work3`, 8 bytes at offset 0x28. -/
  | work3
  /-- `work2_sz`, 8 bytes at offset 0x30. -/
  | work2Sz
  /-- `work2`, 8 bytes at offset 0x38. -/
  | work2
  /-- `work1_sz`, 8 bytes at offset 0x40. -/
  | work1Sz
  /-- `work1`, 8 bytes at offset 0x48. -/
  | work1
  /-- `vmark2_sz`, 8 bytes at offset 0x50. -/
  | vmark2Sz
  /-- `vmark2`, 8 bytes at offset 0x58. -/
  | vmark2
  /-- `vmark1_sz`, 8 bytes at offset 0x60. -/
  | vmark1Sz
  /-- `vmark1`, 8 bytes at offset 0x68. -/
  | vmark1
  deriving DecidableEq, Repr

namespace NausparseF

/-- The field's offset from the start of the region. -/
def off : NausparseF → Nat
  | .snworkSz => 0x00
  | .snwork => 0x08
  | .work4Sz => 0x10
  | .work4 => 0x18
  | .work3Sz => 0x20
  | .work3 => 0x28
  | .work2Sz => 0x30
  | .work2 => 0x38
  | .work1Sz => 0x40
  | .work1 => 0x48
  | .vmark2Sz => 0x50
  | .vmark2 => 0x58
  | .vmark1Sz => 0x60
  | .vmark1 => 0x68

/-- The field's width in bytes. -/
def width : NausparseF → Nat := fun _ => 8

/-- The fields in address order. -/
def all : List NausparseF :=
  [.snworkSz, .snwork, .work4Sz, .work4, .work3Sz, .work3, .work2Sz, .work2, .work1Sz, .work1, .vmark2Sz, .vmark2, .vmark1Sz, .vmark1]

theorem mem_all (f : NausparseF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end NausparseF

/-- The members of a `statsblk` (88 bytes, x86-64 layout). -/
inductive StatsF where
  /-- `grpsize1` (a `double`), 8 bytes at offset 0. -/
  | grpsize1
  /-- `grpsize2`, 4 bytes at offset 8. -/
  | grpsize2
  /-- `numorbits`, 4 bytes at offset 12. -/
  | numorbits
  /-- `numgenerators`, 4 bytes at offset 16. -/
  | numgenerators
  /-- `errstatus`, 4 bytes at offset 20. -/
  | errstatus
  /-- `numnodes`, 8 bytes at offset 24. -/
  | numnodes
  /-- `numbadleaves`, 8 bytes at offset 32. -/
  | numbadleaves
  /-- `maxlevel`, 4 bytes at offset 40. -/
  | maxlevel
  /-- padding, 4 bytes at offset 44. -/
  | pad0
  /-- `tctotal`, 8 bytes at offset 48. -/
  | tctotal
  /-- `canupdates`, 8 bytes at offset 56. -/
  | canupdates
  /-- `invapplics`, 8 bytes at offset 64. -/
  | invapplics
  /-- `invsuccesses`, 8 bytes at offset 72. -/
  | invsuccesses
  /-- `invarsuclevel`, 4 bytes at offset 80. -/
  | invarsuclevel
  /-- padding, 4 bytes at offset 84. -/
  | pad1
  deriving DecidableEq, Repr

namespace StatsF

/-- The field's offset from the start of the region. -/
def off : StatsF → Nat
  | .grpsize1 => 0
  | .grpsize2 => 8
  | .numorbits => 12
  | .numgenerators => 16
  | .errstatus => 20
  | .numnodes => 24
  | .numbadleaves => 32
  | .maxlevel => 40
  | .pad0 => 44
  | .tctotal => 48
  | .canupdates => 56
  | .invapplics => 64
  | .invsuccesses => 72
  | .invarsuclevel => 80
  | .pad1 => 84

/-- The field's width in bytes. -/
def width : StatsF → Nat
  | .grpsize1 => 8
  | .grpsize2 => 4
  | .numorbits => 4
  | .numgenerators => 4
  | .errstatus => 4
  | .numnodes => 8
  | .numbadleaves => 8
  | .maxlevel => 4
  | .pad0 => 4
  | .tctotal => 8
  | .canupdates => 8
  | .invapplics => 8
  | .invsuccesses => 8
  | .invarsuclevel => 4
  | .pad1 => 4

/-- The fields in address order. -/
def all : List StatsF :=
  [.grpsize1, .grpsize2, .numorbits, .numgenerators, .errstatus, .numnodes, .numbadleaves,
   .maxlevel, .pad0, .tctotal, .canupdates, .invapplics, .invsuccesses, .invarsuclevel, .pad1]

theorem mem_all (f : StatsF) : f ∈ all := by cases f <;> decide

theorem nodup_all : all.Nodup := by decide

end StatsF

/-- `nauty.c`'s statics from `0x4341a0`. -/
abbrev nautyBase : BitVec 64 := 0x4341a0#64
/-- `nautil.c`'s statics from `0x43439c`. -/
abbrev nautilBase : BitVec 64 := 0x43439c#64
/-- `nausparse.c`'s statics from `0x4343b0`. -/
abbrev nausparseBase : BitVec 64 := 0x4343b0#64

/-- `nauty.c`'s statics. -/
def nautyR : Region NautyF where
  all := NautyF.all
  width := NautyF.width
  addr f := nautyBase + BitVec.ofNat 64 f.off
  nodup := NautyF.nodup_all
  complete := NautyF.mem_all

/-- `nautil.c`'s statics. -/
def nautilR : Region NautilF where
  all := NautilF.all
  width := NautilF.width
  addr f := nautilBase + BitVec.ofNat 64 f.off
  nodup := NautilF.nodup_all
  complete := NautilF.mem_all

/-- `nausparse.c`'s statics. -/
def nausparseR : Region NausparseF where
  all := NausparseF.all
  width := NausparseF.width
  addr f := nausparseBase + BitVec.ofNat 64 f.off
  nodup := NausparseF.nodup_all
  complete := NausparseF.mem_all

/-- A `statsblk` at `sb`. -/
def statsR (sb : BitVec 64) : Region StatsF where
  all := StatsF.all
  width := StatsF.width
  addr f := sb + BitVec.ofNat 64 f.off
  nodup := StatsF.nodup_all
  complete := StatsF.mem_all

theorem nautyR_size : nautyR.size = 0x1fc := by decide
theorem nautilR_size : nautilR.size = 0x14 := by decide
theorem nausparseR_size : nausparseR.size = 0x70 := by decide
theorem statsR_size (sb : BitVec 64) : (statsR sb).size = 88 :=
  show (StatsF.all.map StatsF.width).sum = 88 by decide

theorem nautyR_tiles : nautyR.tiles nautyR.all nautyBase = true := by decide
theorem nautilR_tiles : nautilR.tiles nautilR.all nautilBase = true := by decide
theorem nausparseR_tiles : nausparseR.tiles nausparseR.all nausparseBase = true := by decide

/-! ### The zeroed `.bss` at entry -/

/-- `nauty.c`'s statics, zero at entry. -/
theorem nauty_zero : Zeros 0x1fc nautyBase = nautyR.At (fun _ => 0) := by
  have h := nautyR.zeros nautyR_tiles (by rw [nautyR_size]; decide)
  rwa [nautyR_size] at h

/-- `nautil.c`'s statics, zero at entry. -/
theorem nautil_zero : Zeros 0x14 nautilBase = nautilR.At (fun _ => 0) := by
  have h := nautilR.zeros nautilR_tiles (by rw [nautilR_size]; decide)
  rwa [nautilR_size] at h

/-- `nausparse.c`'s statics, zero at entry. -/
theorem nausparse_zero : Zeros 0x70 nausparseBase = nausparseR.At (fun _ => 0) := by
  have h := nausparseR.zeros nausparseR_tiles (by rw [nausparseR_size]; decide)
  rwa [nausparseR_size] at h

theorem zeros_split (i j : Nat) (a : BitVec 64) (h : i + j ≤ 2 ^ 64) :
    Zeros (i + j) a = Zeros i a ⋆ Zeros j (a + BitVec.ofNat 64 i) := by
  rw [Zeros, ← List.replicate_append_replicate, eqAt_append _ _ _ (by simp; omega),
    List.length_replicate]; rfl

/-- The `0x280` zero bytes of `.bss` from `0x4341a0` are the three regions of statics, all
fields `0`. -/
theorem statics_zero :
    Zeros 0x280 nautyBase =
      nautyR.At (fun _ => 0) ⋆ nautilR.At (fun _ => 0) ⋆ nausparseR.At (fun _ => 0) := by
  rw [show (0x280 : Nat) = 0x1fc + (0x14 + 0x70) from rfl, zeros_split _ _ _ (by decide),
    zeros_split _ _ _ (by decide), nauty_zero,
    show nautyBase + BitVec.ofNat 64 0x1fc = nautilBase from rfl, nautil_zero,
    show nautilBase + BitVec.ofNat 64 0x14 = nausparseBase from rfl, nausparse_zero, sep_assoc]

/-! ## Arrays, sets, graphs and partitions -/

/-- `n` cells of `k` bytes from `p` holding `vs`, in a block of `cap ≥ n` cells (a
`DYNALLSTAT` array of capacity `cap`; the cells past `n` are owned, contents unknown). -/
def ArrCap (k : Nat) (p : BitVec 64) (vs : Nat → Int) (n cap : Nat) : Mem 64 → Prop :=
  CellsAt k p vs n ⋆ Owned (k * (cap - n)) (cellAddr k p n)

/-- `M` setwords from `p` representing `s`, in a block of `cap` setwords. -/
def SetCap {n : Nat} (p : BitVec 64) (M cap : Nat) (s : VSet n) : Mem 64 → Prop := fun m =>
  ∃ ws : Nat → BitVec 64, SetRep ws M s ∧ ArrCap 8 p (words ws) M cap m

/-- A graph on `n` vertices at `g`: `n` rows of `M` setwords, the words `gw` (row `v` from word
`M * v`), row `v` representing `rows[v]` (Clight `GraphAt`). -/
def GraphAt {n : Nat} (g : BitVec 64) (M : Nat) (gw : Nat → BitVec 64) (rows : Array (VSet n)) :
    Mem 64 → Prop := fun m =>
  (∀ v < n, SetRep (fun w => gw (M * v + w)) M rows[v]!) ∧ CellsAt 8 g (words gw) (M * n) m

/-- `lab` and `ptn` make a partition nest on `n` vertices whose finest partition is closed at
`level`: `lab` is a permutation of `0 .. n-1`, `ptn`'s values fit an `int`, and the last
position ends a cell at `level` (the facts `targetcell`, `bestcell` and `refine` read). The
partition at level `l` has a cell end at `i` exactly when `ptn[i] ≤ l`
(HexGraphIso's `cells ptn l n`). -/
structure PartOk (n level : Nat) (lab ptn : Array Nat) : Prop where
  labSize : lab.size = n
  labSmall : ∀ j < n, lab[j]! < n
  labSurj : ∀ v < n, ∃ j < n, lab[j]! = v
  ptnSize : ptn.size = n
  ptnSmall : ∀ x < n, ptn[x]! < 2147483648
  ptnLast : ptn[n - 1]! ≤ level

/-- The `lab` and `ptn` arrays at `pl` and `pp` hold the partition nest `(lab, ptn)`, closed at
`level`. -/
def PartAt (pl pp : BitVec 64) (n level : Nat) (lab ptn : Array Nat) : Mem 64 → Prop := fun m =>
  PartOk n level lab ptn ∧ (CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n) m

/-- `canong`'s first `samerows` rows represent `rows` (Clight `CanongAt`). -/
def CanongAt {n : Nat} (c : BitVec 64) (M : Nat) (rows : Array (VSet n)) (samerows : Nat) :
    Mem 64 → Prop := fun m =>
  ∃ cw : Nat → BitVec 64, (∀ v < samerows, SetRep (fun w => cw (M * v + w)) M rows[v]!) ∧
    CellsAt 8 c (words cw) (M * n) m

/-- The automorphism workspace holds `wsPairs` pairs of `M` setwords at `ws` (in a block of
`capD` setwords); pair `i` represents the stored `(fix, mcr)` pair `autos[i]`
(Clight `AutosAt`; `fmptr` is `nauty.c`'s static, `bssOf`). -/
def AutosAt {n : Nat} (ws : BitVec 64) (M capD : Nat) (autos : Array (VSet n × VSet n)) :
    Mem 64 → Prop := fun m =>
  ∃ ww : Nat → BitVec 64, autos.size ≤ 500 ∧
    (∀ i < autos.size, SetRep (fun w => ww (2 * M * i + w)) M autos[i]!.1 ∧
      SetRep (fun w => ww (2 * M * i + M + w)) M autos[i]!.2) ∧
    ArrCap 8 ws (words ww) (2 * 500 * M) capD m

/-- A `DYNALLSTAT` block: `cap` cells of `k` bytes at the pointer `p` (both as the values of
their statics), contents unknown. With `cap = 0` it is empty, whatever `p` holds. A nonempty
block does not wrap (`0 ≤ p`, `p + k * cap ≤ 2^47`; the size cell is nonnegative, since code compares it unsigned, which `nauty_zalloc`'s contract gives for
fresh blocks): code that reuses a cached block compares `p < p + k * m`. -/
def DynBlock (k : Nat) (cap p : Int) : Mem 64 → Prop := fun m =>
  0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47)) ∧
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m

theorem DynBlock.bound {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m)
    (hc : cap.toNat ≠ 0) : 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47 :=
  h.2.1.resolve_left hc

theorem DynBlock.cap_nonneg {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) :
    0 ≤ cap := h.1

theorem DynBlock.owned {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) :
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m := h.2.2

theorem DynBlock.intro {k : Nat} {cap p : Int} {m : Mem 64} (hc : 0 ≤ cap)
    (hb : cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))
    (h : Owned (k * cap.toNat) (BitVec.ofInt 64 p) m) : DynBlock k cap p m := ⟨hc, hb, h⟩

theorem DynBlock.zero (k : Nat) (p : Int) : DynBlock k 0 p = emp := by
  funext m; simp only [DynBlock, Int.le_refl, Int.toNat_zero, true_or, true_and, Nat.mul_zero]
  have h : Owned 0 (BitVec.ofInt 64 p) = emp := by simp
  rw [h]

/-! ## The target-cell list -/

/-- A node of the target-cell list: the node's address, its target cell's address, and the
target cell's `M` words. -/
abbrev TcNode := BitVec 64 × BitVec 64 × (Nat → Int)

/-- The address of the list's first node, `NULL` for the empty list. -/
def chainHead : List TcNode → BitVec 64
  | [] => 0
  | nd :: _ => nd.1

/-- The list from `tcnode0.next` (Clight `TcChain`): node `i` (a `tcnode`: `next` at 0,
`tcellptr` at 8) owns the `M`-word target cell of level `i + 1`. -/
def TcChainAt (M : Nat) : List TcNode → Mem 64 → Prop
  | [] => emp
  | nd :: rest => cell 8 nd.1 (ptr (chainHead rest)) ⋆ cell 8 (nd.1 + 8) (ptr nd.2.1) ⋆
      CellsAt 8 nd.2.1 nd.2.2 M ⋆ TcChainAt M rest

/-- The tcnode a node at `level` receives as `tcnode_parent`: `&tcnode0` at level 1, else
node `level - 2` of the list (Clight `tcParent`). -/
def tcParent (chain : List TcNode) (level : Nat) : BitVec 64 :=
  if level ≤ 1 then nautyBase + BitVec.ofNat 64 NautyF.tc0next.off
  else ((chain[level - 2]?).map (·.1)).getD 0

/-! ## The search state -/

/-- `NAUTY_INFINITY` for 32-bit `int`s. -/
abbrev nautyInf : Nat := 2000000002

/-- The automorphism workspace holds this many `(fix, mcr)` pairs. -/
abbrev wsPairs : Nat := 500

/-- Where one `nauty()` call keeps its data (Clight `SLoc`): the caller's graph (`g`, words
`gw`), `lab`, `ptn`, `orbits`, `statsblk` and `canong`; the workspace (`sparsenauty`'s `snwork`,
`capD` setwords); nauty.c's `DYNALLSTAT` arrays (pointers and capacities); `M`. Function
pointers need no locations: they are the image's fixed code addresses. -/
structure SLoc where
  g : BitVec 64
  gw : Nat → BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  orbits : BitVec 64
  stats : BitVec 64
  canong : BitVec 64
  ws : BitVec 64
  capD : Nat
  pA : BitVec 64
  capA : Nat
  pF : BitVec 64
  capF : Nat
  pWP : BitVec 64
  capWP : Nat
  pFL : BitVec 64
  capFL : Nat
  pCL : BitVec 64
  capCL : Nat
  pFC : BitVec 64
  capFC : Nat
  pCC : BitVec 64
  capCC : Nat
  pTC : BitVec 64
  capTC : Nat
  M : Nat

/-- The size facts (Clight `SearchAt.n0`…`Mlt` and `Dyns`' capacities). -/
structure SLoc.Ok (S : SLoc) (n : Nat) : Prop where
  n0 : 0 < n
  nlt : n < 1073741824
  nM : n ≤ 64 * S.M
  M1 : 0 < S.M
  Mlt : S.M < 33554432
  capA : S.M ≤ S.capA
  capF : S.M ≤ S.capF
  capWP : n ≤ S.capWP
  capFL : n ≤ S.capFL
  capCL : n ≤ S.capCL
  capFC : n + 2 ≤ S.capFC
  capCC : n + 2 ≤ S.capCC
  capTC : n + 2 ≤ S.capTC
  capWs : 2 * wsPairs * S.M ≤ S.capD
  /-- `active` (M setwords) does not wrap: `breakout` needs it. -/
  pAlt : S.pA.toNat + 8 * S.M ≤ 2 ^ 47
  /-- The workspace does not wrap: `fmptn` needs it. -/
  wsLt : S.ws.toNat + 8 * S.capD ≤ 2 ^ 47
  /-- `canong` (`M*n` setwords) does not wrap: `updatecan` needs it. -/
  canongLt : S.canong.toNat + 8 * (S.M * n) ≤ 2 ^ 47

/-- The dispatch table's refinement procedure: `refine1` when `M = 1`. -/
def SLoc.refineFn (S : SLoc) : Int := if S.M = 1 then refine1A else refineA

/-- The values of nauty.c's statics during the search (Clight `Fixed`, `Scalars` and
`AutosAt.fmptr`): pointers, the option copies and the dispatch table as `nauty()` sets them for
the harness's options; each static `int` of the search the field of `st` it mirrors;
`needshortprune` the flag `nsp`; `tcnode0.next` the list's head `head`. The statics the search
does not read are `fr`'s (unconstrained). -/
def bssOf (S : SLoc) (n : Nat) (st : Search n) (nsp : Bool) (head : BitVec 64)
    (fr : NautyF → Int) : NautyF → Int
  | .fmptr => ptr (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * st.autos.size)))
  | .worktop => ptr (S.ws + BitVec.ofNat 64 (8 * (2 * wsPairs * S.M)))
  | .workspace => ptr S.ws
  | .allocM => S.M
  | .tc0next => ptr head
  | .activeSz => S.capA
  | .active => ptr S.pA
  | .firsttcSz => S.capTC
  | .firsttc => ptr S.pTC
  | .canoncodeSz => S.capCC
  | .canoncode => ptr S.pCC
  | .firstcodeSz => S.capFC
  | .firstcode => ptr S.pFC
  | .canonlabSz => S.capCL
  | .canonlab => ptr S.pCL
  | .firstlabSz => S.capFL
  | .firstlab => ptr S.pFL
  | .fixedptsSz => S.capF
  | .fixedpts => ptr S.pF
  | .workpermSz => S.capWP
  | .workperm => ptr S.pWP
  | .needshortprune => if nsp then 1 else 0
  | .cosetindex => st.cosetindex
  | .stabvertex => st.stabvertex
  | .canonlevel => st.canonlevel
  | .samerows => st.samerows
  | .compCanon => st.compCanon
  | .eqlevCanon => st.eqlevCanon
  | .eqlevFirst => st.eqlevFirst
  | .allsamelevel => st.allsamelevel
  | .noncheaplevel => st.noncheaplevel
  | .gcaCanon => st.gcaCanon
  | .gcaFirst => st.gcaFirst
  | .stats => ptr S.stats
  | .orbits => ptr S.orbits
  | .canong => ptr S.canong
  | .g => ptr S.g
  | .n => n
  | .m => S.M
  | .dIsautom => isautomA
  | .dTestcanlab => testcanlabA
  | .dUpdatecan => updatecanA
  | .dRefine => S.refineFn
  | .dRefine1 => refine1A
  | .dCheapautom => cheapautomA
  | .dTargetcell => targetcellA
  | .dFreedyn => nausparseFreedynA
  | .dCheck => nausparseCheckA
  | .dInit => 0
  | .dCleanup => 0
  | .invarproc => 0
  | .usercanonproc => 0
  | .userlevelproc => 0
  | .userautomproc => emitGeneratorA
  | .usernodeproc => 0
  | .tcLevel => 100
  | .doschreier => 0
  | .domarkers => 0
  | .writeautoms => 0
  | .digraph => 0
  | .getcanon => 1
  | .killRequest => 0
  | f => fr f

/-- The statics `bssOf` leaves to `fr`. -/
def NautyF.free : NautyF → Bool
  | .gens | .gp | .pad0 | .tc0cell | .defltworkSz | .defltwork | .invarsuclevel | .pad1
  | .invsuccesses | .invapplics | .outfile | .invararg | .maxinvarlevel | .mininvarlevel
  | .linelength | .cartesian | .pad2 => true
  | _ => false

/-- The `statsblk` members (Clight `Stats`): `st`'s counters, `errstatus = 0`, `maxlevel`
only once the first leaf is reached (`pre = false`); the others are `fr`'s. -/
def statsOf {n : Nat} (st : Search n) (pre : Bool) (fr : StatsF → Int) : StatsF → Int
  | .numorbits => st.numorbits
  | .numgenerators => st.numgenerators
  | .errstatus => 0
  | .numnodes => st.numnodes
  | .numbadleaves => st.numbadleaves
  | .maxlevel => if pre then fr .maxlevel else st.maxlevel
  | .tctotal => st.tctotal
  | .canupdates => st.canupdates
  | f => fr f

/-- nauty.c's statics hold `st`. -/
def BssAt (S : SLoc) (n : Nat) (st : Search n) (nsp : Bool) (head : BitVec 64) :
    Mem 64 → Prop := fun m =>
  ∃ fr, nautyR.At (bssOf S n st nsp head fr) m

/-- The caller's `statsblk` holds `st`'s counters. -/
def StatsAt {n : Nat} (sb : BitVec 64) (st : Search n) (pre : Bool) : Mem 64 → Prop := fun m =>
  ∃ fr, (statsR sb).At (statsOf st pre fr) m

/-- The arrays hold `st`'s (Clight `Arrays`). `workperm` is scratch. -/
def ArraysAt {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) : Mem 64 → Prop :=
  CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
  CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
  SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
  (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
  ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
  ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
  ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
  ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
  CanongAt S.canong S.M st.canong st.samerows ⋆
  AutosAt S.ws S.M S.capD st.autos ⋆
  GraphAt S.g S.M S.gw ctx.g

/-- nausparse.c's statics with `snwork` the pair `(snSz, sn)` (`sparsenauty`'s workspace),
and its other work arrays wherever their last allocation put them. -/
def NausparseAt (snSz sn : Int) : Mem 64 → Prop := fun m =>
  ∃ b : NausparseF → Int, b .snworkSz = snSz ∧ b .snwork = sn ∧
    (nausparseR.At b ⋆ DynBlock 4 (b .work4Sz) (b .work4) ⋆ DynBlock 4 (b .work3Sz) (b .work3) ⋆
      DynBlock 4 (b .work2Sz) (b .work2) ⋆ DynBlock 4 (b .work1Sz) (b .work1) ⋆
      DynBlock 2 (b .vmark2Sz) (b .vmark2) ⋆ DynBlock 2 (b .vmark1Sz) (b .vmark1)) m

/-- nautil.c's statics and its `workperm` array. -/
def NautilAt : Mem 64 → Prop := fun m =>
  ∃ b : NautilF → Int, (nautilR.At b ⋆ DynBlock 4 (b .workpermSz) (b .workperm)) m

/-- The work arrays of nausparse.c and nautil.c (Clight `WorkAt`), the workspace being
nausparse.c's `snwork`. -/
def WorkAt (S : SLoc) : Mem 64 → Prop := NausparseAt S.capD (ptr S.ws) ⋆ NautilAt

/-- HexGraphIso's invariants of the search state that the C needs (Clight `SInv`, verbatim). -/
structure SInv {n : Nat} (st : Search n) : Prop where
  labSize : st.lab.size = n
  labSmall : ∀ i < n, st.lab[i]! < n
  labSurj : ∀ v < n, ∃ i < n, st.lab[i]! = v
  ptnSize : st.ptn.size = n
  ptnVals : ∀ i < n, st.ptn[i]! ≤ n + 1 ∨ st.ptn[i]! = nautyInf
  ptnLast : st.ptn[n - 1]! ≤ 1
  orbitsSmall : ∀ i < n, st.orbits[i]! < n
  codesSmall : ∀ i < n + 2, st.firstcode[i]! < 32768 ∧ st.canoncode[i]! < 32768
  firsttcRange : ∀ i < n + 2, -1 ≤ st.firsttc[i]! ∧ st.firsttc[i]! < n
  workpermSmall : ∀ i < n, st.workperm[i]! < n
  samerows : st.samerows ≤ n
  orbitsSize : st.orbits.size = n
  workpermSize : st.workperm.size = n
  firstlabSize : st.firstlab.size = n
  canonlabSize : st.canonlab.size = n
  firstcodeSize : st.firstcode.size = n + 2
  canoncodeSize : st.canoncode.size = n + 2
  firsttcSize : st.firsttc.size = n + 2
  canongSize : st.canong.size = n
  scalars : st.gcaFirst < 2147483648 ∧ st.gcaCanon < 2147483648 ∧
    st.noncheaplevel < 2147483648 ∧ st.allsamelevel < 2147483648 ∧
    st.eqlevFirst < 2147483648 ∧ -1 ≤ st.eqlevCanon ∧ st.eqlevCanon < 2147483648 ∧
    -1 ≤ st.compCanon ∧ st.compCanon ≤ 1 ∧ st.canonlevel < 2147483648 ∧
    st.stabvertex < 2147483648 ∧ st.cosetindex < 2147483648
  wsCap : st.wsCap = wsPairs
  maxlevelLe : st.maxlevel ≤ n
  numorbitsLe : st.numorbits ≤ n
  orbitsDesc : Hex.GraphIso.Nauty.Orbit.Descending st.orbits n

/-- Memory holds HexGraphIso's search state `st` for the graph `ctx` (Clight `SearchAt`, with
the target-cell list `TcChain` included): nauty.c's statics, the `statsblk`, the arrays, the
work arrays and the list `chain`, with `SInv st` and the size facts. `pre`: before the first
leaf (`maxlevel` not yet meaningful); `nsp`: `needshortprune`. -/
def NautyStatics {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop := fun m =>
  SInv st ∧ S.Ok n ∧
    (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) m

/-! ## Disjointness

Separated byte blocks have no address in common; so do separated cells. -/

theorem sep_disjoint {bs cs : List UInt8} {a c : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ Eq (cs.At c) ⋆ R) {i j : Nat} (hi : i < bs.length)
    (hj : j < cs.length) : a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j := by
  obtain ⟨_, _, _, _, ⟨x, y, _, hd, hx, hy⟩, _⟩ := h
  subst hx hy
  intro he
  have h1 : a + BitVec.ofNat 64 i ∈ bs.At a := (mem_At_iff _ _ _).2 ⟨i, hi, rfl⟩
  have h2 : a + BitVec.ofNat 64 i ∈ cs.At c := (mem_At_iff _ _ _).2 ⟨j, hj, he⟩
  exact (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd (a + BitVec.ofNat 64 i))
    (ExtHashMap.mem_inter_iff.2 ⟨h1, h2⟩)

/-- Two separated cells have different addresses. -/
theorem cell_ne {k k' : Nat} {a c : BitVec 64} {v w : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ cell k a v ⋆ cell k' c w ⋆ R) (hk : 0 < k) (hk' : 0 < k') : a ≠ c := by
  have := sep_disjoint (i := 0) (j := 0) h (by rw [Int.toBytes_length]; exact hk)
    (by rw [Int.toBytes_length]; exact hk')
  simpa using this

/-! ## Graphs and partitions -/

/-- Row `v` of a graph, with a frame, as `nextelement`'s `WordsAt` reads it. -/
theorem GraphAt.row {n : Nat} {g : BitVec 64} {M : Nat} {gw : Nat → BitVec 64}
    {rows : Array (VSet n)} {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ GraphAt g M gw rows ⋆ R)
    {v : Nat} (hv : v < n) :
    SetRep (fun w => gw (M * v + w)) M rows[v]! ∧
      ∃ F, m =⋆ Fn.WordsAt (cellAddr 8 g (M * v)) (fun w => gw (M * v + w)) M ⋆ F := by
  obtain ⟨hrep, hm⟩ := sep_pure.1 h
  refine ⟨hrep v hv, ?_⟩
  obtain ⟨F, hF⟩ := CellsAt.row (M := M) g (words gw) hv
  rw [hF, sep_assoc] at hm
  exact ⟨_, by rw [wordsAt_eq]; exact hm⟩

/-- The search's `lab` and `ptn` are a partition nest closed at every level from 1. -/
theorem SInv.partOk {n : Nat} {st : Search n} (h : SInv st) (hn : n < 1073741824) {level : Nat}
    (hl : 1 ≤ level) : PartOk n level st.lab st.ptn where
  labSize := h.labSize
  labSmall := h.labSmall
  labSurj := h.labSurj
  ptnSize := h.ptnSize
  ptnSmall x hx := by rcases h.ptnVals x hx with h' | h' <;> (try simp only [nautyInf] at h') <;> omega
  ptnLast := Nat.le_trans h.ptnLast hl

/-- `PartAt` from the two arrays and `PartOk`. -/
theorem PartAt.intro {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : PartOk n level lab ptn)
    (h : m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n ⋆ R) :
    m =⋆ PartAt pl pp n level lab ptn ⋆ R :=
  sep_pure.2 ⟨hp, h⟩

theorem PartAt.elim {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ PartAt pl pp n level lab ptn ⋆ R) :
    PartOk n level lab ptn ∧ (m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n ⋆ R) :=
  sep_pure.1 h

/-! ## The statics at entry -/

theorem NautilAt.init {m : Mem 64} (h : nautilR.At (fun _ => 0) m) : NautilAt m :=
  ⟨fun _ => 0, by rw [DynBlock.zero, sep_emp]; exact h⟩

theorem NausparseAt.init {m : Mem 64} (h : nausparseR.At (fun _ => 0) m) : NausparseAt 0 0 m :=
  ⟨fun _ => 0, rfl, rfl, by simp only [DynBlock.zero, sep_emp]; exact h⟩

/-- The `.bss` statics from `0x4341a0` at entry: nauty.c's all zero, nausparse.c's with no
work arrays yet (`snwork` empty), nautil.c's. -/
theorem statics_init {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ Zeros 0x280 nautyBase ⋆ R) :
    m =⋆ nautyR.At (fun _ => 0) ⋆ (NautilAt ⋆ (NausparseAt 0 0 ⋆ R)) := by
  rw [statics_zero, sep_assoc, sep_assoc] at h
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ => NautilAt.init)
    (fun _ h => sep_mono (fun _ => NausparseAt.init) (fun _ h => h) h) h) h

/-! ## Opening and closing `NautyStatics`

`NautyStatics.open` gives nauty.c's statics as a region with the rest as a frame;
`NautyStatics.close` puts them back. A load or store of a static (`NautyStatics.load`,
`NautyStatics.store`) is one field of the region. `bssOf_congr`, `statsOf_congr` and
`ArraysAt_congr` say which fields of `st` each part reads. -/

/-- Everything `NautyStatics` holds besides nauty.c's statics. -/
def NautyRest {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain))

section
variable {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

theorem NautyStatics.sep_iff :
    (m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) ↔
      SInv st ∧ S.Ok n ∧ ∃ fr,
        m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R) := by
  unfold NautyStatics BssAt
  rw [sep_pure, sep_pure, sep_assoc, sep_ex]
  rfl

theorem NautyStatics.open (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ ∃ fr,
      m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R) :=
  NautyStatics.sep_iff.1 h

theorem NautyStatics.close (hi : SInv st) (hok : S.Ok n) {fr : NautyF → Int}
    (h : m =⋆ nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
      (NautyRest S ctx st pre chain ⋆ R)) :
    m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R :=
  NautyStatics.sep_iff.2 ⟨hi, hok, fr, h⟩

/-- A load of nauty.c's static `f`. -/
theorem NautyStatics.load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) (f : NautyF) :
    ∃ fr F, m =⋆ Eq ((Int.toBytes (nautyR.width f)
      (bssOf S n st nsp (chainHead chain) fr f)).At (nautyR.addr f)) ⋆ F :=
  let ⟨_, _, fr, h⟩ := NautyStatics.open h
  ⟨fr, _, nautyR.load h f⟩

/-- A store of `v` to nauty.c's static `f`, giving the state `st'` (and `nsp'`): the store is
`st'`'s statics (`hb`) and leaves the rest of the representation alone (`hr`). -/
theorem NautyStatics.store (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) (f : NautyF)
    (v : Int) {st' : Search n} {nsp' : Bool} (hi : SInv st')
    (hb : ∀ fr, ∃ fr', setF (bssOf S n st nsp (chainHead chain) fr) f v =
      bssOf S n st' nsp' (chainHead chain) fr')
    (hr : NautyRest S ctx st' pre chain = NautyRest S ctx st pre chain) :
    m.storeInt (nautyR.addr f) (nautyR.width f) v =⋆ NautyStatics S ctx st' pre nsp' chain ⋆ R := by
  obtain ⟨_, hok, fr, h⟩ := NautyStatics.open h
  obtain ⟨fr', hfr⟩ := hb fr
  have hs := nautyR.store h f v
  rw [hfr, ← hr] at hs
  exact NautyStatics.close hi hok hs

end

/-! ### Which fields each part reads -/

/-- The fields of `st` nauty.c's statics hold. -/
def scal {n : Nat} (st : Search n) : List Int :=
  [st.cosetindex, st.stabvertex, st.canonlevel, st.samerows, st.compCanon, st.eqlevCanon,
   st.eqlevFirst, st.allsamelevel, st.noncheaplevel, st.gcaCanon, st.gcaFirst, st.autos.size]

theorem bssOf_congr {S : SLoc} {n : Nat} {st st' : Search n} (h : scal st' = scal st) :
    bssOf S n st' = bssOf S n st := by
  simp only [scal, List.cons.injEq, Int.natCast_inj] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := h
  funext nsp head fr g
  cases g <;> simp [bssOf, *]

/-- The fields of `st` the `statsblk` holds. -/
def counters {n : Nat} (st : Search n) : List Nat :=
  [st.numorbits, st.numgenerators, st.numnodes, st.numbadleaves, st.maxlevel, st.tctotal,
   st.canupdates]

theorem statsOf_congr {n : Nat} {st st' : Search n} (h : counters st' = counters st) :
    statsOf st' = statsOf st := by
  simp only [counters, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  funext pre fr g
  cases g <;> simp [statsOf, *]

/-- The fields of `st` the arrays hold. -/
def arrs {n : Nat} (st : Search n) :=
  (st.lab, st.ptn, st.orbits, st.active, st.fixedpts, st.firstlab, st.canonlab, st.firstcode,
   st.canoncode, st.firsttc, st.canong, st.samerows, st.autos)

theorem ArraysAt_congr {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st st' : Search n}
    (h : arrs st' = arrs st) : ArraysAt S ctx st' = ArraysAt S ctx st := by
  simp only [arrs, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  simp only [ArraysAt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

theorem NautyRest_congr {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st st' : Search n}
    {pre : Bool} {chain : List TcNode} (hc : counters st' = counters st)
    (ha : arrs st' = arrs st) : NautyRest S ctx st' pre chain = NautyRest S ctx st pre chain := by
  unfold NautyRest
  rw [ArraysAt_congr ha]
  congr 1
  funext m
  simp only [StatsAt, statsOf_congr hc]

/-! ### Stores to nauty.c's statics -/

section
variable {S : SLoc} {n : Nat} {st : Search n} {nsp : Bool} {head : BitVec 64}
  {fr : NautyF → Int}

/-- A store to a static the search does not read. -/
theorem bssOf_setF_free {f : NautyF} (hf : f.free = true) (v : Int) :
    setF (bssOf S n st nsp head fr) f v = bssOf S n st nsp head (setF fr f v) := by
  funext g
  by_cases hg : g = f
  · subst hg; cases g <;> simp_all [bssOf, NautyF.free]
  · rw [setF_ne _ _ hg]; cases g <;> simp [bssOf, setF, hg]

theorem bssOf_setF_needshortprune (b : Bool) :
    setF (bssOf S n st nsp head fr) .needshortprune (if b then 1 else 0) =
      bssOf S n st b head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_tc0next (p : BitVec 64) :
    setF (bssOf S n st nsp head fr) .tc0next (ptr p) = bssOf S n st nsp p fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_cosetindex (k : Nat) :
    setF (bssOf S n st nsp head fr) .cosetindex k = bssOf S n { st with cosetindex := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_stabvertex (k : Nat) :
    setF (bssOf S n st nsp head fr) .stabvertex k = bssOf S n { st with stabvertex := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_canonlevel (k : Nat) :
    setF (bssOf S n st nsp head fr) .canonlevel k = bssOf S n { st with canonlevel := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_samerows (k : Nat) :
    setF (bssOf S n st nsp head fr) .samerows k = bssOf S n { st with samerows := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_compCanon (k : Int) :
    setF (bssOf S n st nsp head fr) .compCanon k = bssOf S n { st with compCanon := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_eqlevCanon (k : Int) :
    setF (bssOf S n st nsp head fr) .eqlevCanon k = bssOf S n { st with eqlevCanon := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_eqlevFirst (k : Nat) :
    setF (bssOf S n st nsp head fr) .eqlevFirst k = bssOf S n { st with eqlevFirst := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_allsamelevel (k : Nat) :
    setF (bssOf S n st nsp head fr) .allsamelevel k =
      bssOf S n { st with allsamelevel := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_noncheaplevel (k : Nat) :
    setF (bssOf S n st nsp head fr) .noncheaplevel k =
      bssOf S n { st with noncheaplevel := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_gcaCanon (k : Nat) :
    setF (bssOf S n st nsp head fr) .gcaCanon k = bssOf S n { st with gcaCanon := k } nsp head fr := by
  funext g; cases g <;> rfl

theorem bssOf_setF_gcaFirst (k : Nat) :
    setF (bssOf S n st nsp head fr) .gcaFirst k = bssOf S n { st with gcaFirst := k } nsp head fr := by
  funext g; cases g <;> rfl

/-- A store to `fmptr`: the workspace now holds `k` pairs. -/
theorem bssOf_setF_fmptr {st' : Search n} (k : Nat) (hk : st'.autos.size = k)
    (hs : (scal st').take 11 = (scal st).take 11) :
    setF (bssOf S n st nsp head fr) .fmptr (ptr (S.ws + BitVec.ofNat 64 (8 * (2 * S.M * k)))) =
      bssOf S n st' nsp head fr := by
  simp only [scal, List.take, List.cons.injEq, Int.natCast_inj] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := hs
  funext g; cases g <;> simp [bssOf, setF, *]

end

/-! ### The `statsblk` -/

section
variable {n : Nat} {sb : BitVec 64} {st : Search n} {pre : Bool} {R : Mem 64 → Prop}
  {m : Mem 64}

theorem StatsAt.sep_iff :
    (m =⋆ StatsAt sb st pre ⋆ R) ↔ ∃ fr, m =⋆ (statsR sb).At (statsOf st pre fr) ⋆ R :=
  sep_ex

/-- A load of member `f`. -/
theorem StatsAt.load (h : m =⋆ StatsAt sb st pre ⋆ R) (f : StatsF) :
    ∃ fr F, m =⋆ Eq ((Int.toBytes ((statsR sb).width f)
      (statsOf st pre fr f)).At ((statsR sb).addr f)) ⋆ F :=
  let ⟨fr, h⟩ := StatsAt.sep_iff.1 h
  ⟨fr, _, (statsR sb).load h f⟩

/-- A store of `v` to member `f`, giving `st'` (and `pre'`). -/
theorem StatsAt.store (h : m =⋆ StatsAt sb st pre ⋆ R) (f : StatsF) (v : Int)
    {st' : Search n} {pre' : Bool}
    (hb : ∀ fr, ∃ fr', setF (statsOf st pre fr) f v = statsOf st' pre' fr') :
    m.storeInt ((statsR sb).addr f) ((statsR sb).width f) v =⋆ StatsAt sb st' pre' ⋆ R := by
  obtain ⟨fr, h⟩ := StatsAt.sep_iff.1 h
  obtain ⟨fr', hfr⟩ := hb fr
  have hs := (statsR sb).store h f v
  rw [hfr] at hs
  exact StatsAt.sep_iff.2 ⟨fr', hs⟩

theorem statsOf_setF_numnodes (fr : StatsF → Int) (k : Nat) :
    setF (statsOf st pre fr) .numnodes k = statsOf { st with numnodes := k } pre fr := by
  funext g; cases g <;> rfl

theorem statsOf_setF_tctotal (fr : StatsF → Int) (k : Nat) :
    setF (statsOf st pre fr) .tctotal k = statsOf { st with tctotal := k } pre fr := by
  funext g; cases g <;> rfl

theorem statsOf_setF_maxlevel (fr : StatsF → Int) (k : Nat) :
    setF (statsOf st pre fr) .maxlevel k = statsOf { st with maxlevel := k } false fr := by
  funext g; cases g <;> rfl

end

end Track4.Sp.NautyState
