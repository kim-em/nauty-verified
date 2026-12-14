import RcCompose

/-!
# The inner calls of `refine_core`

`call refine_cells` (instruction 232) and `call refine_trivial` (172) push the continuation
(233, 173) into the slot below `RSP` and enter the callee. Under the callee's native contract
(`CellsNative`, `TrivNative`, at their places in `rcProgram`, `RcCompose`) each call is one step
from the `call` to its continuation: `call_cells`, `call_triv`. The hypotheses are the
contract's, on the data after the push (`pushed`); the continuation gets the contract's
conclusion on the returned data.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open Kraken (WellFormedLayout Layout)
set_option linter.deprecated false
set_option maxRecDepth 100000

/-- An 8-byte store reads back as the stored word. -/
theorem load_store_self (m : DataMem) (a x : BitVec 64) :
    Mem.loadInt (Mem.storeInt m a 8 x.toInt) a 8 = some (x.toNat : Int) := by
  rw [loadInt_of_bytes _ _ _ (fun j => (Int.toBytes 8 x.toInt)[j]!)]
  · have hl : (List.range 8).map (fun j => (Int.toBytes 8 x.toInt)[j]!) = Int.toBytes 8 x.toInt := by
      apply List.ext_getElem
      · simp [Int.toBytes_length]
      · intro i h1 h2
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [hl, ofBytes_toBytes]
    simp only [Option.some.injEq]
    show x.toInt % 2 ^ 64 = x.toNat
    rw [BitVec.toInt_eq_toNat_cond]
    have := x.isLt
    split <;> omega
  · intro j hj
    rw [getElem?_storeInt _ _ _ _ _ (by decide)]
    have : (a + BitVec.ofNat 64 j - a).toNat = j := by
      rw [show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [this, if_pos hj]

/-- A load that misses an 8-byte store. -/
theorem load_store_apart (m : DataMem) (a b : BitVec 64) (v : Int) (n : Nat)
    (h : ∀ j < n, 8 ≤ (b + BitVec.ofNat 64 j - a).toNat) :
    Mem.loadInt (Mem.storeInt m a 8 v) b n = Mem.loadInt m b n := by
  apply loadInt_congr
  intro j hj
  rw [getElem?_storeInt _ _ _ _ _ (by decide), if_neg (by have := h j hj; omega)]

variable [l : WellFormedLayout rc]

/-- The data after the `call` at `k`: `RSP - 8`, and the continuation `k + 1` in the new slot. -/
def pushed (s : MachineData) (k : Nat) : MachineData :=
  { s with regs := { s.regs with rsp := .ofBitVec (s.regs.rsp.toBitVec - 8) },
           dmem := Mem.storeInt s.dmem (s.regs.rsp.toBitVec - 8) 8 (rc.toExecutable.addrOf (k + 1)).toBitVec.toInt }

theorem pushed_ret (s : MachineData) (k : Nat) :
    Mem.loadInt (pushed s k).dmem (pushed s k).regs.rsp.toBitVec 8 =
      some ((rc.toExecutable.addrOf (k + 1)).toBitVec.toNat : Int) :=
  load_store_self _ _ _

theorem pushed_rsp (s : MachineData) (k : Nat) : (pushed s k).regs.rsp + 8 = s.regs.rsp := by
  apply uint64_ext
  simp only [pushed, UInt64.toBitVec_add]
  show s.regs.rsp.toBitVec - 8 + 8 = _
  bv_omega

/-- One step of `call refine_cells` (instruction 232). -/
theorem call_cells_step (s : MachineData) (P : MachineState → Prop)
    (hslot : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (h : Eventually (step1 rc.toExecutable) P ⟨pushed s 232, rc.toExecutable.addrOf 302⟩) :
    At 232 s P := by
  unfold At
  sym =>
    kstep 1
    tactic => exact h

/-- One step of `call refine_trivial` (instruction 172). -/
theorem call_triv_step (s : MachineData) (P : MachineState → Prop)
    (hslot : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (h : Eventually (step1 rc.toExecutable) P
      ⟨pushed s 172, rc.toExecutable.addrOf (coreProgram.length + (gapCells.length + (cellsProgram.length + (gapTriv.length + 0))))⟩) :
    At 172 s P := by
  unfold At
  sym =>
    kstep 1
    tactic => exact h

/-- The entry of `refine_cells` in `rcProgram`. -/
theorem addr_cells : rc.toExecutable.addrOf 302 = cellsExe.addrOf 0 := by
  have e1 := @addrOf_append coreProgram restCore l (gapCells.length + 0) (by decide +kernel)
  have e2 := @addrOf_append gapCells (cellsProgram ++ restCells) restLayout 0 (by decide +kernel)
  have e3 := @addrOf_take cellsProgram restCells cellsRestLayout
  have h302 : coreProgram.length + (gapCells.length + 0) = 302 := by decide +kernel
  rw [h302] at e1
  exact (e1.trans e2).trans e3.symm

/-- The entry of `refine_trivial` in `rcProgram`. -/
theorem addr_triv : rc.toExecutable.addrOf
    (coreProgram.length + (gapCells.length + (cellsProgram.length + (gapTriv.length + 0)))) = trivExe.addrOf 0 := by
  have e1 := @addrOf_append coreProgram restCore l
    (gapCells.length + (cellsProgram.length + (gapTriv.length + 0))) (by decide +kernel)
  have e2 := @addrOf_append gapCells (cellsProgram ++ restCells) restLayout
    (cellsProgram.length + (gapTriv.length + 0)) (by decide +kernel)
  have e3 := @addrOf_append cellsProgram restCells cellsRestLayout (gapTriv.length + 0) (by decide +kernel)
  have e4 := @addrOf_append gapTriv trivProgram trivRestLayout 0 (by decide +kernel)
  exact ((e1.trans e2).trans e3).trans e4

/-- `call refine_cells` (instruction 232) to its continuation 233, under `CellsNative`.
    The struct and regions are as the contract requires in the data after the push. -/
theorem call_cells (s : MachineData) (P : MachineState → Prop) (sa : BitVec 64) (R : List Region)
    (level m n wlo wn : BitVec 32) (lc : BitVec 64) (lc' : Nat) (outs : List (List Nat))
    (hslot : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (hsa : s.regs.rdi.toBitVec = sa)
    (hR : R.length = 11)
    (hptr : ∀ k < 9, Mem.loadInt (pushed s 232).dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int))
    (h9 : R[9]!.1 = sa + 92)
    (h10 : R[10]!.1 = R[7]!.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2)))
    (hlv : Mem.loadInt (pushed s 232).dmem (sa + 72) 4 = some (level.toNat : Int))
    (hm : Mem.loadInt (pushed s 232).dmem (sa + 76) 4 = some (m.toNat : Int))
    (hn : Mem.loadInt (pushed s 232).dmem (sa + 80) 4 = some (n.toNat : Int))
    (hwlo : Mem.loadInt (pushed s 232).dmem (sa + 84) 4 = some (wlo.toNat : Int))
    (hwn : Mem.loadInt (pushed s 232).dmem (sa + 88) 4 = some (wn.toNat : Int))
    (hlc : Mem.loadInt (pushed s 232).dmem (sa + 104) 8 = some (lc.toNat : Int))
    (hlen : R.map (·.2.1) = lengths m.toInt.toNat n.toInt.toNat)
    (himg : Holds (pushed s 232).dmem (view R ((pushed s 232).dmem[·]?)))
    (hap : R.Pairwise Apart)
    (hfix : ∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 92 a ∧ ¬ Inside (sa + 104) 8 a)
    (hst : ∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - (s.regs.rsp.toBitVec - 8)).toNat)
    (hsz : ∀ r ∈ R, r.2.1 < 2 ^ 63)
    (hon : RefineCells.onBytes level.toInt m.toInt n.toInt wlo.toInt wn.toInt lc.toInt (R.map regionBytes) =
      some (lc', outs))
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 lc' → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      Holds d.dmem (view (written R outs) ((pushed s 232).dmem[·]?)) → At 233 d P) :
    At 232 s P := by
  apply call_cells_step s P hslot
  rw [addr_cells]
  have h1 := cells_lift (cells_native_rc ⟨pushed s 232, cellsExe.addrOf 0⟩ (rc.toExecutable.addrOf 233) sa R
    level m n wlo wn lc lc' outs rfl hsa (pushed_ret s 232) hR hptr h9 h10 hlv hm hn hwlo hwn hlc hlen himg hap
    hfix hst hsz hon)
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrax, hrsp, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hdf, himg'⟩
  simp only at hpc
  subst hpc
  exact hk d hrax (hrsp.trans (pushed_rsp s 232)) hrbx hrbp hr12 hr13 hr14 hr15 hdf himg'

/-- `call refine_trivial` (instruction 172) to its continuation 173, under `TrivNative`.
    The struct and regions are as the contract requires in the data after the push. -/
theorem call_triv (s : MachineData) (P : MachineState → Prop) (sa : BitVec 64) (R : List Region)
    (level m n split1 : BitVec 32) (lc bk : BitVec 64) (lc' : Nat) (outs : List (List Nat))
    (hslot : (Mem.loadInt s.dmem (s.regs.rsp.toBitVec - 8) 8).isSome)
    (hsa : s.regs.rdi.toBitVec = sa)
    (hR : R.length = 8)
    (hptr : ∀ k < 6, Mem.loadInt (pushed s 172).dmem (sa + BitVec.ofNat 64 (8 * k)) 8 =
      some (R[k]!.1.toNat : Int))
    (h6 : R[6]!.1 = sa + 72)
    (hbk : Mem.loadInt (pushed s 172).dmem (sa + 48) 8 = some (bk.toNat : Int))
    (h7 : R[7]!.1 = bk + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2)))
    (hlv : Mem.loadInt (pushed s 172).dmem (sa + 56) 4 = some (level.toNat : Int))
    (hm : Mem.loadInt (pushed s 172).dmem (sa + 60) 4 = some (m.toNat : Int))
    (hn : Mem.loadInt (pushed s 172).dmem (sa + 64) 4 = some (n.toNat : Int))
    (hsp : Mem.loadInt (pushed s 172).dmem (sa + 68) 4 = some (split1.toNat : Int))
    (hlc : Mem.loadInt (pushed s 172).dmem (sa + 80) 8 = some (lc.toNat : Int))
    (hlen : R.map (·.2.1) = TrivAsm.lengths m.toInt.toNat n.toInt.toNat)
    (himg : Holds (pushed s 172).dmem (view R ((pushed s 172).dmem[·]?)))
    (hap : R.Pairwise Apart)
    (hfix : ∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → ¬ Inside sa 72 a ∧ ¬ Inside (sa + 80) 8 a)
    (hst : ∀ r ∈ R, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - (s.regs.rsp.toBitVec - 8)).toNat)
    (hsz : ∀ r ∈ R, r.2.1 < 2 ^ 63)
    (hon : RefineTrivial.onBytes level.toInt m.toInt n.toInt split1.toInt lc.toInt (R.map regionBytes) =
      some (lc', outs))
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 lc' → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      Holds d.dmem (view (written R outs) ((pushed s 172).dmem[·]?)) → At 173 d P) :
    At 172 s P := by
  apply call_triv_step s P hslot
  rw [addr_triv]
  have h1 := triv_lift (triv_native_rc ⟨pushed s 172, trivExe.addrOf 0⟩ (rc.toExecutable.addrOf 173) sa R
    level m n split1 lc bk lc' outs rfl hsa (pushed_ret s 172) hR hptr h6 hbk h7 hlv hm hn hsp hlc hlen himg hap
    hfix hst hsz hon)
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc⟩ ⟨hpc, hrax, hrsp, ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩, hdf, himg'⟩
  simp only at hpc
  subst hpc
  exact hk d hrax (hrsp.trans (pushed_rsp s 172)) hrbx hrbp hr12 hr13 hr14 hr15 hdf himg'

end NautyVerified.Hybrid.RcAsm
