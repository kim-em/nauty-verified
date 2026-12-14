import Track4.Sp.Fn.Search.Othernode.ChildJ

/-!
# `othernode0`: the child loop's step to the next vertex (index 402 to 320 or 219)

* `oseg_nx` (`L402823`, 402): `nextelement(tcell, m, tv)` (`rdi = r13`, `edx = r15d`), entered
  8 bytes below the frame, returning to 407.
* `oseg_nx1` (407): `r15d := eax`; the `jns` goes back to the loop head `L4026f4` (320), else the
  `jmp` to the return block `L402584` (219).
* `onx_proc`: from `OAtW` at 402 (cursor `tv`) to `OAtL` at 320 with cursor
  `cl.nextElem (some tv)`, or, when the cell has no further element, through the return block
  with `eax = level - 1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv storeInt_val rcx_n32' owned_pull)
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section N
attribute [local instance] chunk019_layout

set_option maxRecDepth 100000 in
theorem c19a404 : chunk019.toExecutable.addrOf 404 = 0x402879 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `nextelement` call** (index 402 to `nextelement`'s entry). -/
theorem oseg_nx (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 407 + 12476 ∧
      t.data.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 8 ∧
      t.data.regs.rdi = s.regs.r13 ∧
      t.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = s.regs.r15.toBitVec.setWidth 32 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧ t.data.regs.r12 = s.regs.r12 ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.df = s.df ∧
      (t.data.dmem =⋆ RetCell (chunk019.toExecutable.addrOf 407) (E.a - BitVec.ofNat 64 8) ⋆
        ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)))))
      ⟨s, chunk019.toExecutable.addrOf 402⟩ := by
  have hm0 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  rw [obody_call E 0 0 (by omega) hED'] at hm0
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := by
    rw [show (0 : Nat) + 8 = 8 from rfl, Reserve, Owned.zero, Owned.zero, emp_sep, emp_sep] at hm0
    exact fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hMl := hS.Mlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .m
  have hR : s.dmem =⋆ Owned 8 (E.a - BitVec.ofNat 64 8) ⋆ (NautyStatics S ctx st pre nsp chain ⋆
      ((oframeR E.a).At b ⋆ (Low E 0 0 ⋆ Y))) := fp_conv (by ac_rfl) hm1
  obtain ⟨bs, hl, h0⟩ := owned_pull hR
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a404]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic =>
    rename_i rr
    have hrr : rr = E.a - BitVec.ofNat 64 8 := by
      simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
    rw [hrr]; exact h0
  case h_len => exact hl
  kstep 0
  tactic =>
  rename_i ra
  have hra : ra = E.a - BitVec.ofNat 64 8 := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0']; bv_omega
  clear_value ra; subst hra
  refine .done _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fp_conv (by ac_rfl) (Mem.storeInt_sep _ _ _ _ _ ⟨h0, hl⟩ _)⟩
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .m)
      (bssOf S n st nsp (chainHead chain) fr1 .m))))) = _
    rw [show bssOf S n st nsp (chainHead chain) fr1 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
    exact rcx_n32' (by omega)
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r15.toNat)) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The new cursor** (index 407 to 219 when `nextelement` returned a negative value, else 320). -/
theorem oseg_nx1 (s : MachineData) (r : BitVec 32) (hrax : s.regs.rax.toBitVec.setWidth 32 = r) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf (if r.msb then 219 else 320) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15.toBitVec = r.setWidth 64)
      ⟨s, chunk019.toExecutable.addrOf 407⟩ := by
  have e : BitVec.ofNat 32 s.regs.rax.toNat = r := by
    rw [← hrax]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, UInt64.toNat]
  have e' : BitVec.ofNat 32 (BitVec.ofNat 64 s.regs.rax.toBitVec.toNat).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]; exact e
  sym =>
  kstep 2
  tactic =>
  rename_i x1 x2
  have hx1 : x1 = r := by
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero, e, e']
  clear_value x1; subst hx1
  cases hm : x1.msb
  · simp only [hm]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte, ite_false]
    refine .done _ ⟨by simp only [hm]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [e]
  · simp only [hm]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte, ite_true]
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨by simp only [hm], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [e]

end N

section targets
set_option maxRecDepth 100000

/-- The return address of the loop's `call nextelement` at index 406. -/
noncomputable abbrev onret1 : Int64 := (letI := chunk019_layout; chunk019.toExecutable.addrOf 407)

set_option maxHeartbeats 0 in
theorem onret1_target : onret1 + 12476 = Fn.sparseNextelement := by
  rw [Fn.sparseNextelement, ← chunk027_addrOf' 0 (by decide)]
  decide +kernel

end targets

end Track4.Sp.Search.Othernode
