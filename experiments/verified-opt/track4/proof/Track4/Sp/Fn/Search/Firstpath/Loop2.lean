import Track4.Sp.Fn.Search.Firstpath.Loop1
import Track4.Sp.Fn.Search.Sweep
import Track4.Sp.Fn.Search.Bridge
import Track4.Shared.Fn.Refine.Pick

/-!
# `firstpathnode0`: into the child loop (index 126 to 147)

`seg_l1`: `tv1 = tv = eax` (stored as 4 bytes into the 8-byte slot `v08`, which held `2 * level`),
the `js` at `0x403211` not taken (the target cell is nonempty), `0x10(%rsp) = lab`,
`0x1c(%rsp) = level + 1`, `jmp L403200`.

* `toBytes_add`, `toBytes8_small`: an 8-byte cell of a value below `2 ^ 32` is its 4-byte cell
  and 4 zero bytes.
* `v08_4`: the slot `v08`, holding a value below `2 ^ 32`, seen as a 4-byte cell; storing a value
  below `2 ^ 32` there gives the frame with `v08` set.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep)
open NautyVerified.Proofs.Nextelement (NextSpec)

theorem toBytes_add (n k : Nat) (v : Int) :
    Int.toBytes (n + k) v = Int.toBytes n v ++ Int.toBytes k (v / 256 ^ n) := by
  induction n generalizing v with
  | zero => simp [Int.toBytes]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [Int.toBytes, List.cons_append, ih]
    rw [Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]

theorem toBytes8_small {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ 32) :
    Int.toBytes 8 x = Int.toBytes 4 x ++ Int.toBytes 4 0 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, toBytes_add, Int.ediv_eq_zero_of_lt h0 (by omega)]

/-- The slot `v08` (8 bytes) holding a value below `2 ^ 32`, as a 4-byte cell; a 4-byte store
of a value below `2 ^ 32` there sets it. -/
theorem v08_4 {a : BitVec 64} {b : FP → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ (frameR a).At b ⋆ F) (h0 : 0 ≤ b .v08) (h1 : b .v08 < 2 ^ 32) :
    ∃ F', (m =⋆ Eq ((Int.toBytes 4 (b .v08)).At (a + BitVec.ofNat 64 8)) ⋆ F') ∧
      ∀ (y : Int) (m' : Mem 64), 0 ≤ y → y < 2 ^ 32 →
        (m' =⋆ Eq ((Int.toBytes 4 y).At (a + BitVec.ofNat 64 8)) ⋆ F') →
        m' =⋆ (frameR a).At (setF b .v08 y) ⋆ F := by
  have e : ∀ x : Int, 0 ≤ x → x < 2 ^ 32 →
      cell 8 (a + BitVec.ofNat 64 8) x = (Eq ((Int.toBytes 4 x).At (a + BitVec.ofNat 64 8)) ⋆
        Eq ((Int.toBytes 4 0).At (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4))) := by
    intro x hx0 hx1
    rw [cell, toBytes8_small hx0 hx1, eqAt_append _ _ _ (by simp [Int.toBytes_length]),
      Int.toBytes_length]
  refine ⟨Eq ((Int.toBytes 4 0).At (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 4)) ⋆
    ((frameR a).rest b .v08 ⋆ F), ?_, ?_⟩
  · have h' := h
    rw [(frameR a).focus b .v08] at h'
    change m =⋆ (cell 8 (a + BitVec.ofNat 64 8) (b .v08) ⋆ _) ⋆ F at h'
    rw [e _ h0 h1] at h'
    exact fp_conv (by ac_rfl) h'
  · intro y m' hy0 hy1 hm'
    rw [(frameR a).focus, (frameR a).rest_update]
    change m' =⋆ (cell 8 (a + BitVec.ofNat 64 8) (setF b .v08 y .v08) ⋆ _) ⋆ F
    rw [setF_self, e _ hy0 hy1]
    exact fp_conv (by ac_rfl) hm'

theorem toInt_ofNat32 {k : Nat} (hk : k < 2 ^ 31) : (BitVec.ofNat 32 k).toInt = (k : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega

/-- `lea 0x1(%rbx),%eax` with `ebx = level`, stored as 4 bytes. -/
theorem lea1_val {level : Nat} (hl : level < 2 ^ 30) {x : UInt64}
    (hx : x.toBitVec.setWidth 32 = BitVec.ofNat 32 level) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).toNat).toNat).toInt = ((level + 1 : Nat) : Int) := by
  have e : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 1)))).toNat).toNat = BitVec.ofNat 32 (level + 1) := by
    rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 by decide,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofInt_toInt, BitVec.add_zero]
    rw [show BitVec.ofNat 64 x.toNat = x.toBitVec from
      (BitVec.ofNat_toNat 64 x.toBitVec).trans (BitVec.setWidth_eq _)]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢
    omega
  rw [e, toInt_ofNat32 (by omega)]

section L1
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Into the child loop** (index 126 to 147). -/
theorem seg_l1 (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (level tv1 : Nat) (hl : level < 2 ^ 30) (htv : tv1 < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hb8 : b .v08 = ((2 * level : Nat) : Int))
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 tv1)
    (hm : Body E b X s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 147 ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.regs.r12.toBitVec = BitVec.ofNat 64 tv1 ∧
      t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.rbx = s.regs.rbx ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      Body E (setF (setF (setF b .v08 tv1) .labS s.regs.r13.toBitVec.toInt) .lvl1
        ((level + 1 : Nat) : Int)) X t.data)
      ⟨s, chunk020.toExecutable.addrOf 126⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X) := hm
  obtain ⟨F8, h8, hst8⟩ := v08_4 hm0 (by rw [hb8]; omega) (by rw [hb8]; omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hax : BitVec.ofNat 32 s.regs.rax.toNat = BitVec.ofNat 32 tv1 := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  have hti : (BitVec.ofNat 32 tv1).toInt = (tv1 : Int) := toInt_ofNat32 htv
  simp only [hax, hti]
  generalize hA1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 : dm1 =⋆ (frameR E.a).At (setF b .v08 tv1) ⋆ (Outer E ⋆ X) := by
    rw [← hA1]
    refine hst8 _ _ (by omega) (by omega) (store_at ?_
      (Mem.storeInt_sep _ _ _ _ _ ⟨h8, Int.toBytes_length _ _⟩ _))
    first
    | (simp (config := { zetaDelta := true }) only [hrsp]; daddr)
    | (simp only [UInt64.toNat, hrsp]; daddr)
  sym =>
  kstep 2
  tactic =>
  rename_i x1 x2
  have hx1e : x1 = BitVec.ofNat 32 tv1 := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self]
    rw [← hax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_zero, UInt64.toNat]; omega
  have hx1 : x1.msb = false := by
    rw [hx1e, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    simp; omega
  simp only [hx1]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ↓reduceIte, ite_false]
  obtain ⟨Fl, hfl⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1 .labS⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at hfl (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 : dm2 =⋆ (frameR E.a).At (setF (setF b .v08 tv1) .labS s.regs.r13.toBitVec.toInt) ⋆
      (Outer E ⋆ X) := by
    rw [← hA2]
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm1 .labS _)
  obtain ⟨Fv, hfv⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, frame_load hm2 .lvl1⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfv (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA3 : Mem.storeInt dm2 _ 4 _ = dm3
  simp only [address_size] at hA3
  rw [lea1_val hl hrbx] at hA3
  have hm3 : dm3 =⋆ (frameR E.a).At (setF (setF (setF b .v08 tv1) .labS s.regs.r13.toBitVec.toInt)
      .lvl1 ((level + 1 : Nat) : Int)) ⋆ (Outer E ⋆ X) := by
    rw [← hA3]
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm2 .lvl1 _)
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, hrsp, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩
  show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = _
  rw [hax]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

end L1

/-- **The child loop's head** (`L403200`, index 147) with cursor `tv`: the statics hold the
sweep state `s'`, the node's target cell (words `tw` in the target-cell node `nd`) is `cl`, the
slots hold `tv1`, `lab`, `level + 1` and the node's `numcells`, `tc`, `tcellsize`; `ebp` is the
orbit index `idx` and `r12` the cursor. -/
def AtHead (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (pre nsp : Bool)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (s : MachineData) : Prop :=
  ∃ (b : FP → Int) (chain : List TcNode) (nd : TcNode) (tw : Nat → BitVec 64),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧ chain.take (level - 1) = chain0.take (level - 1) ∧
    Body E b (NautyStatics S ctx s' pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    Saved E b ∧
    b .nc = ncv ∧ b .tcThis = nd.1.toInt ∧ b .v08 = tv1 ∧ b .labS = E.t.regs.rdi.toBitVec.toInt ∧
    b .lvl1 = ((level + 1 : Nat) : Int) ∧ b .tc = tc ∧ b .tcsz = tcsz ∧
    SetRep tw S.M cl ∧ nd.2.2 = words tw ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧ s.regs.r15.toBitVec = nd.2.1 ∧
    s.regs.r14 = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rbp.toBitVec = BitVec.ofNat 64 idx ∧
    s.regs.r12.toBitVec = BitVec.ofNat 64 tv

/-- The loop's first cursor: `eax` after `nextelement(tcell, m, -1)` is the cell's first
element `tv1`. -/
theorem first_elem {n M : Nat} {tw : Nat → BitVec 64} {cl : VSet n} {r : BitVec 32} {tv1 : Nat}
    (hrep : SetRep tw M cl) (hnx : NextSpec tw M (-1) r.toInt) (hne : cl.nextElem none = some tv1)
    (hn : n < 2 ^ 31) : r = BitVec.ofNat 32 tv1 ∧ tv1 < n := by
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hrep) hrep.1 (pos := none) hnx
  have hlt : tv1 < n := Hex.GraphIso.Nauty.VSet.mem_lt (Hex.GraphIso.Nauty.VSet.nextElem_some hne).1
  rw [hne] at e
  have hr : r.toInt ≠ -1 := fun h => by rw [if_pos h] at e; cases e
  rw [if_neg hr] at e
  have hv : r.toInt.toNat = tv1 := (Option.some.inj e).symm
  have h0 : 0 ≤ r.toInt := by
    rcases hnx with ⟨h, -⟩ | ⟨v, hv', -⟩
    · exact absurd h hr
    · rw [hv']; omega
  refine ⟨BitVec.eq_of_toInt_eq ?_, hlt⟩
  rw [toInt_ofNat32 (by omega)]; omega

set_option maxHeartbeats 4000000 in
/-- **Into the child loop** (index 126 to 147): from `AtNx0`, the head with cursor `tv1`, the
cell's first element, index `0` and the state `st6`. -/
theorem l1_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (tv1 : Nat)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level) (hln : level ≤ n)
    (hne : (ctOf ctx level nc st).2.1.nextElem none = some tv1)
    (hA : AtNx0 E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', AtHead E S ctx pre nsp chain0 level (ncvOf ctx level nc st) (ctOf ctx level nc st).1
      tv1 (ctOf ctx level nc st).2.2.1 Z tv1 (ctOf ctx level nc st).2.1 (st6 ctx level nc st) 0 s' →
      Tabs s' →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s', (letI := chunk020_layout; chunk020.toExecutable.addrOf 147)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, nret0⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hB, hsv, hbnc, hbtc, hbv8, hbtc', hkill, htcsz, hrep,
    hnd2, htc1, htc2, hrsp, hdf, hr15, hr13, hr14, hrbx, hrbp, hr12, hnx⟩ := hA
  have hS : S.Ok n := by
    have h : s.dmem =⋆ NautyStatics S ctx (st6 ctx level nc st) pre nsp chain ⋆
        (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
      fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
    exact (NautyStatics.open h).2.1
  have hnl := hS.nlt
  obtain ⟨hax, htv⟩ := first_elem hrep hnx hne (by omega)
  refine run020 (seg_l1 E b s _ level tv1 (by omega) (by omega) hrsp hbv8
    (by rw [hrbx, hrdx]) hax hB) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc1, hrsp1, hr121, hrbp1, hrbx1, h131, h141, h151, hdf1, hm1⟩ hT1
  simp only at hpc1 hrsp1 hr121 hrbp1 hrbx1 h131 h141 h151 hdf1 hm1 hT1
  subst hpc1
  refine hk t1 ⟨_, chain, nd, tw, hnd, hok, htake, hm1,
    hsv.set _ (by decide) |>.set _ (by decide) |>.set _ (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hrep, hnd2, hrsp1, by rw [hdf1, hdf], by rw [h151]; exact hr15, by rw [h141]; exact hr14,
    by rw [hrbx1]; exact hrbx, by rw [hrbp1]; exact hrbp, hr121⟩ hT1
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbnc
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbtc
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]
  · rw [setF_ne _ _ (by decide), setF_self, hr13]
  · rw [setF_self]
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hbtc'
  · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact htcsz

/-! ## The policy's node (where the child loop runs; `first_bridge` relates the segments'
`ncvOf`/`ctOf`/`st6` to these) -/

/-- The policy's refinement of the node. -/
abbrev vP {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Nat × Nat × Search n :=
  Hex.GraphIso.Nauty.Sparse.visit (.ofGraph ctx) level nc st

/-- The policy's target choice. -/
abbrev ctP {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) :
    Int × VSet n × Nat × Search n :=
  Hex.GraphIso.Nauty.Sparse.chooseTarget true (.ofGraph ctx) 100 level (vP ctx level nc st).1
    (Hex.GraphIso.Nauty.recordFirst level (vP ctx level nc st).2.1 (vP ctx level nc st).2.2)

/-- The policy's state at the child loop. -/
abbrev st6P {n : Nat} (ctx : Hex.SparseGraph n) (level nc : Nat) (st : Search n) : Search n :=
  Hex.GraphIso.Nauty.cheapCheck true level (ctP ctx level nc st).2.2.2

/-- A first-path node off the leaf path starts its sweep at the target cell's first element
`tv1` in `SweepOkFirst` (`nodeOk_sweepFirst`: the policy's `ctP`/`st6P`). -/
theorem sweep_start {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) {level nc : Nat} {st : Search n}
    (hn0 : 0 < n) (hnl : n < 1073741824) (h : sparseNodeOk G true level nc st)
    (hnc : (vP G.graph level nc st).1 ≠ n) :
    ∃ tv1, (ctP G.graph level nc st).2.1.nextElem none = some tv1 ∧
      Track4SpSweep.SweepOkFirst G level (vP G.graph level nc st).1
        (ctP G.graph level nc st).1.toNat tv1 (ctP G.graph level nc st).2.1 (some tv1)
        (st6P G.graph level nc st) :=
  Track4SpSweep.nodeOk_sweepFirst hn0 (by unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega)
    h hnc

/-- **The loop entry**: the segments' cell count, target, cell, size are the policy's and their
state at the loop is `Same` as `st6P` (`first_bridge`, `Same.cheapCheck`). -/
theorem loop_bridge {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) {level nc : Nat}
    {st : Search n} (hn0 : 0 < n) (hnl : n < 1073741824) (h : sparseNodeOk G true level nc st) :
    ncvOf G.graph level nc st = (vP G.graph level nc st).1 ∧
      (ctOf G.graph level nc st).1 = (ctP G.graph level nc st).1 ∧
      (ctOf G.graph level nc st).2.1 = (ctP G.graph level nc st).2.1 ∧
      (ctOf G.graph level nc st).2.2.1 = (ctP G.graph level nc st).2.2.1 ∧
      Same (st6 G.graph level nc st) (st6P G.graph level nc st) ∧
      Same (Hex.GraphIso.Nauty.firstterminal level (ctOf G.graph level nc st).2.2.2)
        (Hex.GraphIso.Nauty.firstterminal level (ctP G.graph level nc st).2.2.2) := by
  obtain ⟨e1, e2, e3, e4, hs⟩ := first_bridge hn0
    (by unfold NautyVerified.Spec.SearchInf.nautyInfinity; omega) h
  exact ⟨e1, e2, e3, e4, hs.cheapCheck true level, hs.firstterminal level⟩

end Track4.Sp.Search.Firstpath
