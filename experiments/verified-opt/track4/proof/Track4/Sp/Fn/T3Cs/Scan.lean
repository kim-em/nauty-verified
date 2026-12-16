import Track4.Sp.Fn.RefineSg.StartA
import Track4.Sp.Fn.T3Cs.Prog

/-!
# `t3s_cs` (sparse iteration 9 filler CS), part 1: the entry and the ACTIVE scan (any layout)

`refine_sg`'s `call` at 136 (`0x40ac8f`) is retargeted to `t3s_cs` (`csProg`, at `0x40f1c0`).
`cs_enter` (0-1): `addq $8,%rsp` drops the return address the `call` pushed, then `jmp .L40f1d6`
(6).

**Frame fact (the dead word).** The dropped slot `P.r - 192` (`-8(%rsp)` after the `addq`) is in
`refine_sg`'s own frame: it is its return-address slot for the calls of the body (`Owned 8
(P.r - 192)`, the top 8 bytes of item 0 of `Body`, `nx_body_eq`), which holds a return address
during every call anyway. `body_of_nx` weakens the `RetCell` back to that `Owned 8`, so the state
is again `At` (`Body`): no ownership is added and no contract changes. The word is never read
afterwards: the only later access of the slot is the store of the next `call`'s return address.

`cs_call` (6-10) and `cs_ret` (11-18, 3-5, 111-112) are gcc's scan (`StartA.sc_call`, `sc_ret`:
132-144, 128-131) instruction for instruction at `csProg`'s indices; the only operand change is
the absolute address `0x4343e8` of `work2`'s pointer (gcc's is `rip`-relative), and gcc's
`je .L845` is `je .L40f31e; jmp 0x40bcef`.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Track4.Fn.RefineP (pr_jbe pr_toInt64 pr_toNat_ofInt pr_ofInt_i64)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The exits of one turn of the scan from 11: the head (6) with the result pushed, the empty
queue (the `jmp` at 112, to `0x40bcef`), or the CELLSTART init (19). -/
def CsScanOut (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (q : Array Nat) (last : Option Nat) (A : Nat → Int64) (m : MachineState) :
    Prop :=
  (m.pc = A 6 ∧ ∃ r : Nat, active.nextElem last = some r ∧
    ∃ V', ScanH t P lab ptn active numcells V' (q.push r) (some r) m.data) ∨
  (m.pc = A 113 + -13876 ∧ active.nextElem last = none ∧ q.size = 0 ∧
    ∃ V', Cl t P lab ptn active numcells V' m.data) ∨
  (m.pc = A 19 ∧ active.nextElem last = none ∧ 0 < q.size ∧
    ∃ V', S145 t P lab ptn active numcells V' q m.data)

/-- **The dead word**: a `RetCell` at `refine_sg`'s return-address slot is `Body`'s `Owned 8`. -/
theorem body_of_nx {P : RP} {V : BV} {ret : Int64} {m : Mem 64}
    (h : m =⋆ RetCell ret (P.r - 192#64) ⋆ (CellsAt 8 P.pact (words V.aw) P.M ⋆ NxR P V)) :
    m =⋆ Body P V := by
  rw [nx_body_eq]
  exact sep_mono (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h

section
variable [WellFormedLayout csProg]

set_option maxHeartbeats 4000000 in
/-- **Entry (0-1)**: `addq $8,%rsp` (the dead word, `body_of_nx`), `jmp` to the scan head (6). -/
theorem cs_enter (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (ret : Int64) (s : MachineData)
    (hK : NxK t P lab ptn active numcells V q last ret s)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => m.pc = csProg.toExecutable.addrOf 6 ∧
        ScanH t P lab ptn active numcells V q last m.data)
      ⟨s, csProg.toExecutable.addrOf 0⟩ := by
  have hrsp := hK.rsp
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨⟨⟨?_, hK.df, hrom⟩, hK.fr, body_of_nx hK.mem⟩, hK.sv, hK.r13, hK.rbx,
    hK.r14, hK.r15, hK.r12, hK.s10, hK.s18, hK.s08, hK.q⟩, hK.rdx⟩⟩
  simp (config := { zetaDelta := true }) only [hrsp]
  bv_omega

set_option maxHeartbeats 4000000 in
/-- The scan's call (6-10): `esi = m`, `rdi = active`, `ebp = r12d`, `call nextelement`. -/
theorem cs_call (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData)
    (hH : ScanH t P lab ptn active numcells V q last s) (hq : q.size < 2 ^ 32) :
    Eventually (step1 csProg.toExecutable)
      (fun m => m.pc = csProg.toExecutable.addrOf 11 + -39075 ∧
        NxK t P lab ptn active numcells V q last (csProg.toExecutable.addrOf 11)
          m.data)
      ⟨s, csProg.toExecutable.addrOf 6⟩ := by
  have hC := hH.c
  have hrsp := hC.at_.mach.rsp
  have hm := hC.at_.mem
  rw [nx_body_eq] at hm
  have hc := Kraken.Stack.Owned.elim hm
  have hbs := hc.choose_spec.1
  have hmc := hc.choose_spec.2
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    exact at_eq hmc (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 192#64 := by
    simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨by simp only [hrsp] <;> bv_omega, hC.at_.mach.df, hC.at_.fr,
    Mem.storeInt_sep _ 8 _ _ _ ⟨hmc, hbs⟩ _, hC.sv, hC.r13, hC.rbx, hC.r14, hC.r15, hC.r12, ?_,
    hC.s10, hC.s18, hC.s08, hC.q, hC.r13, ?_, hH.rdx⟩⟩
  · show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toBitVec.toNat) = _
    rw [hC.r12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rbx.toBitVec.toNat)) = _
    rw [BitVec.ofNat_toNat, hC.rbx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

set_option maxHeartbeats 4000000 in
/-- Back from `nextelement` (11-18, 3-5): store the result and loop (6), or leave the scan: the
empty queue through `je .L40f31e` and its `jmp 0x40bcef` (111-112), or on to 19. -/
theorem cs_ret (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (last : Option Nat) (s : MachineData)
    (hF : Fixed t P)
    (hR : ScanR t P lab ptn active numcells V q last s)
    (hk : ∀ r, active.nextElem last = some r → q.size < P.n) (hqn : q.size ≤ P.n) :
    Eventually (step1 csProg.toExecutable)
      (CsScanOut t P lab ptn active numcells q last fun j => csProg.toExecutable.addrOf j)
      ⟨s, csProg.toExecutable.addrOf 11⟩ := by
  have hC := hR.c
  have hrsp := hC.at_.mach.rsp
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have e := Track4.Fn.RefineP.pk_nextElem (Track4.Fn.RefineP.pk_hrep hC.sv.act) hC.sv.act.1 hR.rax
  have hn30 := hF.nm.nlt
  sym =>
  kstep 2
  tactic =>
  rename_i vt va
  have hvt : vt = s.regs.rax.toBitVec.setWidth 32 := by
    simp (config := { zetaDelta := true }) only [vt, BitVec.and_self, ofNat_toNat_bv,
      BitVec.ofNat_toNat, Nat.shiftRight_zero, BitVec.setWidth_eq]
  clear_value vt
  subst hvt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hsf' : sf.sf = (s.regs.rax.toBitVec.setWidth 32).msb := by rw [← hsf]
  sym =>
  kstep 1
  tactic =>
  by_cases hmsb : (s.regs.rax.toBitVec.setWidth 32).msb = true
  · simp only [hsf', hmsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hneg : (s.regs.rax.toBitVec.setWidth 32).toInt < 0 := by
      rw [BitVec.msb_eq_toInt] at hmsb; simpa using hmsb
    have hr1 : (s.regs.rax.toBitVec.setWidth 32).toInt = -1 := by
      rcases hR.rax with ⟨h1, -⟩ | ⟨v, h1, -⟩
      · exact h1
      · omega
    rw [if_pos hr1] at e
    obtain ⟨F1, hF1⟩ := fr_load hm .s24
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
      (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
    clear hX
    obtain ⟨F2, hF2⟩ := fr_load hm1 .s18
    obtain ⟨F3, hF3⟩ := fr_load hm1 .s10
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    rename_i vz vb
    have hvz : vz = BitVec.ofNat 32 q.size := by
      simp (config := { zetaDelta := true }) only [vz, BitVec.and_self, hR.rbp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    clear_value vz
    subst hvz
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hzf : sf2.zf = decide (q.size = 0) := by
      rw [← hsf2]
      show (BitVec.ofNat 32 q.size == 0#32) = _
      by_cases h0 : q.size = 0
      · simp [h0]
      · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
    have hs24 : BitVec.ofInt 32 (setF V.fr RSF.s24 (BitVec.ofNat 32 s.regs.r12.toNat).toInt
        RSF.s24) = BitVec.ofNat 32 q.size := by
      rw [setF_self, BitVec.ofInt_toInt]
      show BitVec.ofNat 32 s.regs.r12.toBitVec.toNat = _
      rw [hC.r12]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    sym =>
    kstep 1
    tactic =>
    by_cases h0 : q.size = 0
    · simp only [hzf, h0, decide_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      refine .done _ (Or.inr (Or.inl ⟨rfl, e, h0, _, ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact frOk_set hC.at_.fr (by decide) _, hm1⟩, by exact hC.sv.setfr _, ?_⟩⟩))
      simp only [setF, reduceCtorEq, ↓reduceIte]; exact hC.s08
    · simp only [hzf, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inr ⟨rfl, e, by omega, _, ⟨⟨⟨hrsp, hC.at_.mach.df,
        hC.at_.mach.rom.1, hab1⟩, by exact frOk_set hC.at_.fr (by decide) _, hm1⟩,
        by exact hC.sv.setfr _, ?_, hC.r14, hC.r15, ?_, hs24, by exact hC.q, ?_⟩⟩))
      · simp only [setF, reduceCtorEq, ↓reduceIte, RSF.width, ofInt_ofBytes_toBytes 64 8 rfl]
        exact hC.s18
      · simp only [setF, reduceCtorEq, ↓reduceIte]; exact hC.s08
      · simp only [setF, reduceCtorEq, ↓reduceIte, RSF.width, ofInt_ofBytes_toBytes 64 8 rfl]
        exact hC.s10
  · simp only [Bool.not_eq_true] at hmsb
    simp only [hsf', hmsb, Bool.not_false, ↓reduceIte]
    obtain ⟨Fw, hw⟩ := b_load hm .work2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hw ?_
      kaddr
      decide
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    have hpos : 0 ≤ (s.regs.rax.toBitVec.setWidth 32).toInt := by
      rw [BitVec.msb_eq_toInt] at hmsb; simpa using hmsb
    have hr1 : (s.regs.rax.toBitVec.setWidth 32).toInt ≠ -1 := by omega
    rw [if_neg hr1] at e
    have hqn := hk _ e
    have hq2 : q.size < P.c2 := by have := hF.c2; omega
    have hp2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width NausparseF.work2)
        (P.b NausparseF.work2))) = P.p2 := ofInt_ofBytes_toBytes 64 8 rfl _
    simp only [hp2]
    obtain ⟨F4, hF4⟩ := w2_load hm hq2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF4 ?_
      kaddr
      simp only [cellAddr, hC.r12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw2_st hm hab hq2 hX
      (by kaddr; simp only [cellAddr, hC.r12, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    sym =>
    kstep 1
    tactic =>
    rename_i vr stt
    have hvr : vr = BitVec.ofNat 64 (q.size + 1) := by
      simp (config := { zetaDelta := true }) only [vr, ofNat_toNat_bv, hC.r12, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    clear_value vr
    subst hvr
    have hv32 : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
        (BitVec.ofNat 32 s.regs.rax.toNat)).toNat).toNat = s.regs.rax.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      show s.regs.rax.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 64 % 2 ^ 32 = _
      omega
    refine .done _ (Or.inl ⟨rfl, _, e, _, ⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw2 _, hC.r13, hC.rbx, hC.r14, hC.r15, ?_,
      by exact hC.s10, by exact hC.s18, by exact hC.s08, ?_⟩, ?_⟩⟩)
    · show BitVec.ofNat 64 (q.size + 1) = _
      rw [Array.size_push]
    · intro i hi
      rw [Array.size_push] at hi
      show upd V.w2 q.size _ i = _
      rw [push_getElem! _ _ _ (by omega), hv32]
      unfold upd
      by_cases h : i = q.size
      · rw [if_pos h, if_pos h, Int.toNat_of_nonneg hpos]
      · rw [if_neg h, if_neg h, hC.q i (by omega)]
    · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)) = _
      simp only [NautyVerified.Spec.posOf, Int.toNat_of_nonneg hpos, BitVec.ofInt_toInt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      show s.regs.rax.toBitVec.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = _
      omega

end

end Track4.Sp.Fn.T3Cs
