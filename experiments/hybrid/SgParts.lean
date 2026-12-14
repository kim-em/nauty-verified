import SgModel

/-!
# The parts of `refine_sg_pure`

The native states at the routine's phase boundaries and the part lemmas that run the
code between them. Instruction indices are those of `sgProgram` (labels count); the
source labels of `asm/refine_sg.S` are

* `0` the entry, `19` `CELLSTART` (`.Lcs` at `29`, the loop test `.Lcst` at `35`), `38` `.Lmain`,
  `95` `.Lm1ok`, `116` `.Lm2ok`, `132` the trivial hits (unrolled by two: `.Lth` `137`, `.Lth1`
  `148`), `169` `.Lnthits`, `175` `.Lnto` (nontrivial hits, unrolled by two: `.Lnti` `191`, `.Lnti1`
  `200`), `246` `.Lsort`, `251` `.Lshell` (shellsort), `289` `.Lsorted`,
* `300` `.Ltd` (trivial division), `396` `.Ltddone`, `400` `.Lntdiv`, `403` `.Lnd`
  (nontrivial division; `.Lndrun` `417`), `425` `.Lndpart`, `431` `.Lndl`, `480` `.Lndend`, `550`
  `.Lnddone`, `554` `.Lndextra`, `572` `.Lqpop` (`sortindirect`), `850` `.Lqdone`,
  `887` `.Lfr` (the extra fragments), `935` `.Lfrend`, `966` `.Lend`, `979` `.Lbm` (the bitmap
  sort, after the epilogue).

Every lemma holds for every well-formed layout of `sgProgram`. The part lemmas are
continuation-passing: from their start, every execution reaches the continuation's state.

* `part_entry` (in `SgEntry`): entry to `.Lmain` (the prologue and `CELLSTART`);
* `part_exit` (in `SgExit`): `.Lmain` with the loop condition false, the final `MASH` and the
  epilogue;
* `part_select` (in `SgSelect`): `.Lmain` to `.Lm1ok` (the splitter, `DELELEMENT`, `MASH`, `RESETMARKS1`);
* `part_hits_triv`, `part_hits_nt`: `.Lm1ok` to `.Lsort`;
* `part_sort` (in `SgSort`): `.Lsort` to `.Lsorted`, by the shellsort (`part_shell`, from `.Lshell`)
  or, for 8 or more hit cells, the bitmap sort (`BmPart`, proved as `part_bm` in `SgBm`);
* `part_tdiv` (in `SgTCell`), `part_ndiv` (in `SgNDiv`): `.Lsorted` (the `MASH` of `hitcells`) through a division back
  to `.Lmain`.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-! ## Native states -/

/-- What stays fixed from the entry to the epilogue at the phase boundaries: the struct
    pointer, `rsp`, the callee-saved registers parked in `xmm0`-`xmm5`, DF. -/
structure Base (E : Ctx) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  rsp : d.regs.rsp = E.s0.regs.rsp
  z : (d.zmms.zmm0, d.zmms.zmm1, d.zmms.zmm2, d.zmms.zmm3, d.zmms.zmm4, d.zmms.zmm5) =
    (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
      vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec)
  df : d.df = E.s0.df

/-- The main loop's table registers: `lab`, `ptn`, `cst`, `hits`, `hcl` and `level`. -/
structure Tables (E : Ctx) (d : MachineData) : Prop where
  r8 : d.regs.r8.toBitVec = E.lab
  r9 : d.regs.r9.toBitVec = E.ptn
  r10 : d.regs.r10.toBitVec = E.cst
  r11 : d.regs.r11.toBitVec = E.hits
  r12 : d.regs.r12.toBitVec = E.hcl
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 (E.P.level % 2 ^ 32).toNat

/-- At `.Lmain`: `longcode` (its low 32 bits) in `rbx`, `nactive` in `rbp`, memory
    holding `s`. -/
structure Main (E : Ctx) (s : St) (d : MachineData) : Prop extends Base E d, Tables E d where
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 (s.longcode % 2 ^ 32)
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 s.nactive
  img : E.Img s d.dmem

/-- The flag `trivsplit` as `r14`. -/
def flag (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- At `.Lm1ok`: the splitter `isplit` in `r13`, `trivsplit` in `r14`. -/
structure Sel (E : Ctx) (isplit : Nat) (triv : Bool) (s : St) (d : MachineData) : Prop
    extends Base E d, Tables E d where
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 s.longcode
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 s.nactive
  r13 : d.regs.r13.toBitVec = BitVec.ofNat 64 isplit
  r14 : d.regs.r14.toBitVec = flag triv
  img : E.Img s d.dmem

/-- At `.Lsort` and `.Lsorted`: `hitcells` in `rbp`, `trivsplit` in `r14`, `longcode` and
    `nactive` parked in `xmm8` and `xmm9`. -/
structure Srt (E : Ctx) (triv : Bool) (s : St) (hc : Nat) (d : MachineData) : Prop
    extends Base E d, Tables E d where
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 hc
  r14 : d.regs.r14.toBitVec = flag triv
  z8 : d.zmms.zmm8 = vx (BitVec.ofNat 64 s.longcode)
  z9 : d.zmms.zmm9 = vx (BitVec.ofNat 64 s.nactive)
  img : E.Img s d.dmem

/-! ## Model facts the parts share -/

/-! ## The part lemmas -/

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

end

end NautyVerified.Hybrid.SgAsm
