import Track4.Fn.Isautom
import Track4.Fn.Testcanlab
import Track4.Fn.Updatecan
import Track4.Fn.Cheapautom
import Track4.Fn.T3Cheapautom.Spec
import Track4.Lib.Refine
import Track4.Lib.Target

/-!
# The dispatch bundle

`nauty()` copies `dispatch_graph` (`.data`) into nauty.c's statics (`NautyF.dIsautom` …
`NautyF.dTargetcell`, `bssOf`) and the search calls through them. A search contract takes the
*dispatch bundle*: the contracts of the procedures it calls through those slots, at the entries
the slots hold (Clight `NautyVerified.Proofs.Dispatch.DispatchRep`). For the dense image the
contracts are the dense ones, in the shape of their theorems:

* `IsautomC`, `TestcanlabC`, `UpdatecanC`, `CheapautomC`: the statements of `dense_isautom_spec`,
  `dense_testcanlab_spec`, `dense_updatecan_spec`, `dense_cheapautom_spec` over an entry;
* `refine`/`refine1`: `RefineC.RefineContract` at `refineA`/`refine1A` with their stack depths
  `dR`/`dR1` (parameters until those contracts land);
* `targetcell`: `NautyState.targetcellContractAt` at `targetcellA` (gcc's `targetcell`,
  `denseTargetcell`, is at `0x4091b0`, `entry_targetcell`);
* the user hook `userautomproc` (`emit_generator`): the parameter `UA`, a contract statement.

`DispatchBundle UA dR dR1` collects them; `denseDispatch` proves it from the committed dense
theorems and the contracts still to come (`refine`, `refine1`, `targetcell`, the hook), which
are its hypotheses. `entry_*` relate each slot's value (`bssOf`) to its contract's entry.

`freedyn`, `check` and `init` are called by `nauty()` itself, not by the search; they belong to
`nauty()`'s contract.
-/

namespace Track4.Dispatch

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)
open Track4.Dense Track4.NautyState Track4.Fn

/-! ## The contracts, over an entry -/

/-- `isautom(g, perm, digraph = 0, m, n)` (`dense_isautom_spec`). -/
def IsautomC (entry : Int64) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat) (M : Nat) (R : Mem 64 → Prop)
    (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t => SysV.Call 96 (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R))
        ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pp ∧
      t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      (∀ v < n, SetRep (fun i => gw (M * v + i)) M rows[v]!) ∧ (∀ x < n, perm[x]! < n) ∧
      n ≤ 64 * M ∧ 64 * M < 2 ^ 31 ∧
      t.rom = denseImage.romMem ∧ Absent bitTbl 512 t.dmem)
    (fun os t os' s => os' = os ∧
      SysV.Ret 96 (CellsAt 8 g (words gw) (M * n) ⋆ (CellsAt 4 pp (arrInt perm) n ⋆ R)) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        (if Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm then 1#32 else 0#32))

/-- `testcanlab(g, canong, lab, &samerows, m, n)` (`dense_testcanlab_spec`). -/
def TestcanlabC (entry : Int64) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (canong : Array (VSet n)) (c : BitVec 64) (cw : Nat → BitVec 64)
    (lab : Array Nat) (pl psr : BitVec 64) (sv : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t => SysV.Call 144 (GraphAt g M gw rows ⋆ (GraphAt c M cw canong ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (cell 4 psr sv ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
      t.regs.rcx.toBitVec = psr ∧ t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      lab.size = n ∧ (∀ j < n, lab[j]! < n) ∧ (∀ p < n, ∃ j < n, lab[j]! = p) ∧
      n < 1073741824 ∧ 0 < M ∧ M < 33554432 ∧ n ≤ 64 * M ∧
      RomInv denseImage.romMem nautilBit 512 t)
    (fun os t os' s => os' = os ∧
      SysV.Ret 144 (GraphAt g M gw rows ⋆ (GraphAt c M cw canong ⋆ (CellsAt 4 pl (arrInt lab) n ⋆
        (cell 4 psr ((Hex.GraphIso.Nauty.testcanlab ⟨rows⟩ canong lab).2 : Int) ⋆
          (NaugraphAt dnSz dn ⋆ (Heap ⋆ R)))))) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        BitVec.ofInt 32 (Hex.GraphIso.Nauty.testcanlab ⟨rows⟩ canong lab).1 ∧
      RomInv denseImage.romMem nautilBit 512 s)

/-- `updatecan(g, canong, lab, samerows, m, n)` (`dense_updatecan_spec`). -/
def UpdatecanC (entry : Int64) {n : Nat} (rows : Array (VSet n)) (g : BitVec 64)
    (gw : Nat → BitVec 64) (canong : Array (VSet n)) (c : BitVec 64) (lab : Array Nat)
    (pl : BitVec 64) (samerows M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t => SysV.Call 128 (GraphAt g M gw rows ⋆ (CanongAt c M canong samerows ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) ra t ∧
      t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = c ∧ t.regs.rdx.toBitVec = pl ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 samerows ∧
      t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      t.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      canong.size = n ∧ lab.size = n ∧ (∀ j < n, lab[j]! < n) ∧ (∀ p < n, ∃ j < n, lab[j]! = p) ∧
      samerows ≤ n ∧ n < 1073741824 ∧ 0 < M ∧ M < 33554432 ∧ n ≤ 64 * M ∧
      c.toNat + 8 * (M * n) < 2 ^ 64 ∧
      RomInv denseImage.romMem nautilBit 512 t)
    (fun os t os' s => os' = os ∧
      SysV.Ret 128 (GraphAt g M gw rows ⋆
        (CanongAt c M (Hex.GraphIso.Nauty.updatecan ⟨rows⟩ canong lab samerows) n ⋆
        (CellsAt 4 pl (arrInt lab) n ⋆ (NaugraphAt dnSz dn ⋆ (Heap ⋆ R))))) ra t s ∧
      RomInv denseImage.romMem nautilBit 512 s)

/-- `cheapautom(ptn, level, digraph = 0, n)` (`dense_cheapautom_spec`). -/
def CheapautomC (entry : Int64) (ptn : Array Nat) (level n : Nat) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) : Prop :=
  ProcSpec denseImage entry ra
    (fun _ t => SysV.Call 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t ∧ t.regs.rdi.toBitVec = p ∧
      t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
      t.regs.rdx.toBitVec.setWidth 32 = 0#32 ∧
      t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      ptn.size = n ∧ (∀ x < n, ptn[x]! < 2^31) ∧ ptn[n - 1]! ≤ level ∧
      n < 2^30 ∧ level < 2^31)
    (fun os t os' s => os' = os ∧ SysV.Ret 0 (CellsAt 4 p (arrInt ptn) n ⋆ R) ra t s ∧
      s.regs.rax.toBitVec.setWidth 32 =
        (if Hex.GraphIso.Nauty.cheapautom ptn level n then 1#32 else 0#32) ∧
      s.dmem = t.dmem)

/-! ## The bundle -/

/-- **The dispatch bundle** (dense): the contracts of the procedures the search calls through
nauty.c's dispatch slots, each at the entry its slot holds (`bssOf`: `isautomA`, …;
`targetcellContractAt` at `targetcellA`), for every argument. `refine`
and `refine1` need `dR`/`dR1` bytes of stack; `UA` is the contract of the user hook
`userautomproc` (`emit_generator`). -/
structure DispatchBundle (UA : Prop) (dR dR1 : Nat) : Prop where
  isautom : ∀ {n : Nat} (rows : Array (VSet n)) g gw pp perm M R ra,
    IsautomC (Int64.ofInt isautomA) rows g gw pp perm M R ra
  testcanlab : ∀ {n : Nat} (rows : Array (VSet n)) g gw canong c cw lab pl psr sv M dnSz dn R ra,
    TestcanlabC (Int64.ofInt testcanlabA) rows g gw canong c cw lab pl psr sv M dnSz dn R ra
  updatecan : ∀ {n : Nat} (rows : Array (VSet n)) g gw canong c lab pl samerows M dnSz dn R ra,
    UpdatecanC (Int64.ofInt updatecanA) rows g gw canong c lab pl samerows M dnSz dn R ra
  refine : ∀ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra,
    RefineC.RefineContract (Int64.ofInt refineA) dR ctx g gw M pl pp level pnc pcnt pact pcode lab
      ptn active numcells dnSz dn R ra
  refine1 : ∀ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) g gw pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra,
    RefineC.RefineContract (Int64.ofInt refine1A) dR1 ctx g gw 1 pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra
  cheapautom : ∀ ptn level n p R ra, CheapautomC (Int64.ofInt cheapautomA) ptn level n p R ra
  targetcell : ∀ {n : Nat} (rows : Array (VSet n)) g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra,
    targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel hint
      M dnSz dn R ra
  userautom : UA

/-! ## The slots' values are the contracts' entries -/

section entries
set_option maxRecDepth 100000

theorem entry_testcanlab : denseTestcanlab = Int64.ofInt testcanlabA := by
  rw [denseTestcanlab, ← chunk046_addrOf' 0 (by decide)]
  letI := chunk046_layout; decide

theorem entry_updatecan : denseUpdatecan = Int64.ofInt updatecanA := by
  rw [denseUpdatecan, ← chunk047_addrOf' 0 (by decide)]
  letI := chunk047_layout; decide

/-- gcc's `cheapautom` is at `oldCheapautomA`, the fallback of `t3_cheapautom` (the slot's value). -/
theorem entry_cheapautom : denseCheapautom = Int64.ofInt oldCheapautomA := by
  rw [denseCheapautom, ← chunk050_addrOf' 0 (by decide)]
  letI := chunk050_layout; decide

theorem entry_targetcell : denseTargetcell = Int64.ofInt 0x4091b0 := by
  rw [denseTargetcell, ← chunk052_addrOf' 0 (by decide)]
  letI := chunk052_layout; decide

end entries

/-! ## The dense instance -/

/-- **The dense dispatch bundle**, from the dense theorems of `isautom`, `testcanlab`,
`updatecan` and `cheapautom` and, as hypotheses until they land, the contracts of `refine`
(at `refineA`, `dR` bytes of stack), `refine1` (at `refine1A`), `targetcell` and the user
hook. -/
theorem denseDispatch {UA : Prop} {dR dR1 : Nat}
    (hisautom : ∀ {n : Nat} (rows : Array (VSet n)) g gw pp perm M R ra,
      IsautomC (Int64.ofInt isautomA) rows g gw pp perm M R ra)
    (hrefine : ∀ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra,
      RefineC.RefineContract (Int64.ofInt refineA) dR ctx g gw M pl pp level pnc pcnt pact pcode
        lab ptn active numcells dnSz dn R ra)
    (hrefine1 : ∀ {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) g gw pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra,
      RefineC.RefineContract (Int64.ofInt refine1A) dR1 ctx g gw 1 pl pp level pnc pcnt pact
        pcode lab ptn active numcells dnSz dn R ra)
    (htarget : ∀ {n : Nat} (rows : Array (VSet n)) g gw lab ptn labv ptnv level tcLevel hint M
      dnSz dn R ra,
      targetcellContractAt (Int64.ofInt targetcellA) rows g gw lab ptn labv ptnv level tcLevel
        hint M dnSz dn R ra)
    (hua : UA) : DispatchBundle UA dR dR1 where
  isautom := hisautom
  testcanlab rows g gw canong c cw lab pl psr sv M dnSz dn R ra := by
    rw [← entry_testcanlab]
    exact dense_testcanlab_spec rows g gw canong c cw lab pl psr sv M dnSz dn R ra
  updatecan rows g gw canong c lab pl samerows M dnSz dn R ra := by
    rw [← entry_updatecan]
    exact dense_updatecan_spec rows g gw canong c lab pl samerows M dnSz dn R ra
  refine := hrefine
  refine1 := hrefine1
  cheapautom ptn level n p R ra := Track3.Cheapautom.t3_cheapautom_spec ptn level n p R ra
  targetcell := htarget
  userautom := hua

end Track4.Dispatch
