import NautyVerified.Proofs.Sparse.RefineSg.C.Base

/-!
# From the footprint premises to the model state

`Start C s s2`: what the footprint premises (`loadFields`, `locate`, `readAll`, `callRun`,
`RegionsOk`, `WrittenBytes`) give the C proof: the memory holds the decoded state `s`,
the field loads, the model's run (`init`'s `CELLSTART`, then `mainLoop` ending in `s2`), and
the certificate for any exit memory that holds `s2`'s final state. `pre_entry` takes the
premises apart (the analogue of `RefineCells.pre_entry`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (fofs toMem)

/-- `CELLSTART` when `init` is set. -/
def initSt (P : Par) (s : St) : St :=
  if P.init then { s with cst := Sparse.RefineSg.starts P s.lab s.ptn P.n 0 s.cst } else s

/-- The final state: `longcode = MASH(longcode, numcells)`. -/
def finSt (s : St) : St := { s with longcode := Sparse.RefineSg.mash s.longcode s.numcells }

/-- The struct tail's bytes for the state `s`: `numcells`, `mv1`, `mv2`, `stk`. -/
def tailBytes (s : St) : List Nat :=
  Sparse.RefineSg.sBytes 4 s.numcells ++ Sparse.RefineSg.sBytes 4 s.mv1 ++
    Sparse.RefineSg.sBytes 4 s.mv2 ++ Sparse.RefineSg.arr 4 s.stk 80

/-- What the footprint premises give the C proof. -/
structure Start (C : Ctx) (s s2 : St) : Prop where
  memOk : MemOk C C.m0 s
  dims : Dims C.P
  /-- `Inv` after `CELLSTART` (only `cst` changes). -/
  inv : Inv C.P (initSt C.P s)
  main : Sparse.RefineSg.mainLoop C.P (s.nactive + C.P.n + 1) (initSt C.P s) = some s2
  f_lab : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 0)) = some (.Vptr C.blab C.olab)
  f_ptn : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 8)) = some (.Vptr C.bptn C.optn)
  f_as : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 16)) = some (.Vptr C.bas C.oas)
  f_v : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 24)) = some (.Vptr C.bv C.ov)
  f_d : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 32)) = some (.Vptr C.bd C.od)
  f_e : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 40)) = some (.Vptr C.be C.oe)
  f_cst : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 48)) = some (.Vptr C.bcst C.ocst)
  f_aq : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 56)) = some (.Vptr C.bact C.oact)
  f_hits : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 64)) = some (.Vptr C.bhits C.ohits)
  f_hcl : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 72)) = some (.Vptr C.bhcl C.ohcl)
  f_vm1 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 80)) = some (.Vptr C.bvm1 C.ovm1)
  f_vm2 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 88)) = some (.Vptr C.bvm2 C.ovm2)
  f_vm1sz : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 96)) = some (.Vlong (lr C.P.vm1sz))
  f_vm2sz : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 104)) = some (.Vlong (lr C.P.vm2sz))
  f_longcode : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 120)) = some (.Vlong (lr s.longcode))
  f_level : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 128)) = some (.Vint (ir C.P.level))
  f_n : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 132)) = some (.Vint (ir C.P.n))
  f_nactive : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 140)) = some (.Vint (ir s.nactive))
  /-- `init` is loaded as an `int`: zero iff the flag is clear. -/
  f_init : ∃ i : Lib.Integers.int, Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 144)) = some (.Vint i) ∧
    (C.P.init = !(Lib.Integers.Int.eq i Lib.Integers.Int.zero))
  f_numcells : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 148)) = some (.Vint (ir s.numcells))
  f_mv1 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 152)) = some (.Vint (ir s.mv1))
  f_mv2 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 156)) = some (.Vint (ir s.mv2))
  cert : ∀ (g : CompCert4Lean.Common.Globalenvs.Senv.t) (m' : mem), Agrees C.m0 C.locs m' →
    MemOk C m' s2 →
    Mem.loadbytes m' C.bs (zOfInt 148) (zOfInt 12) =
      some (toMem (Sparse.RefineSg.sBytes 4 s2.numcells ++ Sparse.RefineSg.sBytes 4 s2.mv1 ++
        Sparse.RefineSg.sBytes 4 s2.mv2)) →
    Sparse.RefineSg.Cert g [.Vptr C.bs Ptrofs.zero] C.m0 (.Vlong (lr (finSt s2).longcode)) m'

/-- The footprint premises give a `Start`. -/
theorem pre_entry {args : List val} {m₀ : mem} (h : Sparse.RefineSg.Pre args m₀)
    (hB : Sparse.RefineSg.WrittenBytes args m₀) :
    ∃ C s s2, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s s2 := by
  sorry

end NautyVerified.Proofs.RefineSg
