import SgModel

/-!
# The parts of `refine_sg_pure`

The native states at the routine's phase boundaries and the part lemmas that run the
code between them. Instruction indices are those of `sgProgram` (labels count); the
source labels of `asm/refine_sg.S` are

* `0` the entry, `19` `.Lcs` (`CELLSTART`), `37` `.Lmain`, `94` `.Lm1ok`,
* `115` `.Lm2ok`, `131` `.Lth` (trivial hits), `152` `.Lnthits`, `158` `.Lnto` (nontrivial
  hits), `202` `.Lsort` (shellsort), `242` `.Lsorted`,
* `253` `.Ltd` (trivial division), `349` `.Ltddone`, `353` `.Lntdiv`, `356` `.Lnd`
  (nontrivial division), `376` `.Lndpart`, `382` `.Lndl`, `430` `.Lndend`, `500`
  `.Lnddone`, `504` `.Lndextra`, `522` `.Lqpop` (`sortindirect`), `800` `.Lqdone`,
  `837` `.Lfr` (the extra fragments), `885` `.Lfrend`, `916` `.Lend`.

Every lemma holds for every well-formed layout of `sgProgram`. The part lemmas are
continuation-passing: from their start, every execution reaches the continuation's state.

* `part_entry`: entry to `.Lmain` (the prologue and `CELLSTART`);
* `part_exit`: `.Lmain` with the loop condition false, the final `MASH` and the epilogue;
* `part_select`: `.Lmain` to `.Lm1ok` (the splitter, `DELELEMENT`, `MASH`, `RESETMARKS1`);
* `part_hits_triv`, `part_hits_nt`: `.Lm1ok` to `.Lsort`;
* `part_shellsort`: `.Lsort` to `.Lsorted`;
* `part_tdiv`, `part_ndiv`: `.Lsorted` (the `MASH` of `hitcells`) through a division back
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

/-- The hit pass leaves at most `n` hit cells, and `hcl` holds `int`s. -/
theorem hits_bounds (P : Par) (s : St) (hW : Wf P s) (hc : Cond P s) :
    (hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2).2 ≤ P.n ∧
      ∀ i < P.n, I32 ((hitsOf P (pre P s).1 (pre P s).2.1 (pre P s).2.2).1.hcl i) := by
  sorry

/-! ## The part lemmas -/

section
variable [Kraken.WellFormedLayout sg] {E : Ctx} (h : E.Ok)
include h

/-- Instructions 0-37: park the callee-saved registers, load the table registers, and run
    `CELLSTART` if `init` is set. -/
theorem part_entry {st : St} (hA : E.s0.regs.rdi.toBitVec = E.A) (himg : E.Img st E.s0.dmem)
    (hR : Ranged E.P st) (hlc : Mem.loadInt E.s0.dmem (E.A + 120) 8 = some (st.longcode : Int))
    (hna : Mem.loadInt E.s0.dmem (E.A + 140) 4 = some (st.nactive : Int)) (hD : Dom E.P st)
    (Q : MachineState → Prop) (cont : ∀ d, Main E (initSt E.P st) d → At 37 d Q) : At 0 E.s0 Q := by
  sorry

/-- `.Lmain` with the loop condition false: `longcode = MASH(longcode, numcells)`, restore
    the callee-saved registers and return. -/
theorem part_exit {s : St} {d : MachineData} {ra : _root_.Int64} (hM : Main E s d) (hW : Wf E.P s)
    (hc : ¬ Cond E.P s)
    (hret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At 37 d (Final E ra { s with longcode := mash s.longcode s.numcells }) := by
  sorry

/-- `.Lmain` with the loop condition true, to `.Lm1ok`: the choice of the splitter,
    `DELELEMENT`, its `MASH`, `RESETMARKS1`. -/
theorem part_select {s : St} {d : MachineData} (hM : Main E s d) (hW : Wf E.P s) (hc : Cond E.P s)
    (Q : MachineState → Prop)
    (cont : ∀ d', Sel E (pre E.P s).1 (pre E.P s).2.1 (pre E.P s).2.2 d' → At 94 d' Q) : At 37 d Q := by
  sorry

/-- `.Lm1ok` to `.Lsort` for a trivial splitter: `RESETMARKS2` and the trivial hit pass. -/
theorem part_hits_triv {s : St} {d : MachineData} (hW : Wf E.P s) (hc : Cond E.P s)
    (ht : (pre E.P s).2.1 = true) (hS : Sel E (pre E.P s).1 true (pre E.P s).2.2 d)
    (Q : MachineState → Prop)
    (cont : ∀ d', Srt E true (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).1
      (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2 d' → At 202 d' Q) : At 94 d Q := by
  sorry

/-- `.Lm1ok` to `.Lsort` for a nontrivial splitter: the nontrivial hit pass. -/
theorem part_hits_nt {s : St} {d : MachineData} (hW : Wf E.P s) (hc : Cond E.P s)
    (ht : (pre E.P s).2.1 = false) (hS : Sel E (pre E.P s).1 false (pre E.P s).2.2 d)
    (Q : MachineState → Prop)
    (cont : ∀ d', Srt E false (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).1
      (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2 d' → At 202 d' Q) : At 94 d Q := by
  sorry

/-- `.Lsort` to `.Lsorted`: Knuth's shellsort of `hcl[0..hc-1]`. -/
theorem part_shellsort {triv : Bool} {s : St} {hc : Nat} {d : MachineData} (hhc : hc ≤ E.P.n)
    (hR : ∀ i < E.P.n, I32 (s.hcl i)) (hS : Srt E triv s hc d) (Q : MachineState → Prop)
    (cont : ∀ d', Srt E triv { s with hcl := shellsort s.hcl hc } hc d' → At 242 d' Q) :
    At 202 d Q := by
  sorry

/-- `.Lsorted` for a trivial splitter: the `MASH` of `hitcells` and the trivial division,
    back to `.Lmain`. -/
theorem part_tdiv {s : St} {d : MachineData} (hW : Wf E.P s) (hc : Cond E.P s)
    (ht : (pre E.P s).2.1 = true)
    (hS : Srt E true { (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).1 with
      hcl := shellsort (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).1.hcl
        (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2 }
      (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2 d)
    (Q : MachineState → Prop)
    (cont : ∀ d', Main E (divide E.P true (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2 0
      (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2
      (sorted (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).1
        (hitsOf E.P (pre E.P s).1 true (pre E.P s).2.2).2)) d' → At 37 d' Q) :
    At 242 d Q := by
  sorry

/-- `.Lsorted` for a nontrivial splitter: the `MASH` of `hitcells` and the nontrivial
    division (with `sortindirect` and the extra fragments), back to `.Lmain`. -/
theorem part_ndiv {s : St} {d : MachineData} (hW : Wf E.P s) (hc : Cond E.P s)
    (ht : (pre E.P s).2.1 = false)
    (hS : Srt E false { (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).1 with
      hcl := shellsort (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).1.hcl
        (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2 }
      (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2 d)
    (Q : MachineState → Prop)
    (cont : ∀ d', Main E (divide E.P false (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2 0
      (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2
      (sorted (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).1
        (hitsOf E.P (pre E.P s).1 false (pre E.P s).2.2).2)) d' → At 37 d' Q) :
    At 242 d Q := by
  sorry

end

end NautyVerified.Hybrid.SgAsm
