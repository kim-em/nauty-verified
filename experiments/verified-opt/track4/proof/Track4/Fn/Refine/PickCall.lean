import Track4.Fn.Refine.Pick

/-!
# `refine`'s loop guard: the `nextelement` path (`L4086a7` to `L40871a`)

Blocks on `refineProg`: to each call's entry (the return address pushed), after each call, and
`L4086c5` (the found element's word of `active` and `bit[split1 % 64]`, then `L407e81`).
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open Track4.RefineC (StackArgs)
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

/-- At `nextelement`'s entry, called from the body to return to `ret`. -/
structure PkK (t : MachineData) (P : RP) (V : BV) (ret : Int64) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = P.r - 256#64
  df : s.df = false
  rom : s.rom = t.rom
  absent : Absent bitTbl 512 s.dmem
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ RetCell ret (P.r - 256#64) ⋆ (CellsAt 8 P.pact (words V.aw) P.M ⋆ PkR P V)
  rdi : s.regs.rdi.toBitVec = P.pact
  rsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.M
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

theorem pk_ofNat32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  rw [← UInt64.toNat_toBitVec, BitVec.ofNat_toNat]

theorem pk_nonneg {x : BitVec 32} {r : Int} (h : x.toInt = r) (h0 : 0 ≤ r) :
    x = BitVec.ofNat 32 r.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toInt_eq_toNat_cond] at h
  have := x.isLt
  simp only [BitVec.toNat_ofNat]
  split at h <;> omega

theorem pk_and63 (h : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 h &&& 63#32) = BitVec.ofNat 64 (h % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- After the call to `nextelement`, before the sign test. -/
def PKR (t : MachineData) (P : RP) (V : BV) (r : Int) (k : Nat) (A : Nat → Int64)
    (st' : MachineState) : Prop :=
  (st'.pc = A 635 ∧ 0 ≤ r ∧ At t P V st'.data ∧
    st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 r.toNat ∧
    st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) ∨
  (st'.pc = A k ∧ r < 0 ∧ At t P V st'.data ∧
    st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))

section A
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- `L4086a7`: `nextelement(active, m, hint)`, to the callee's entry. -/
theorem pk_c1 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV)
    (s : MachineData) (hint : Nat) (hF : Fixed t P ctx) (hat : At t P V s)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 hint)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf (min 632 709) + -11726 ∧
        PkK t P V (refineProg.toExecutable.addrOf (min 632 709)) st'.data ∧
        st'.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (hint : Int))
      ⟨s, refineProg.toExecutable.addrOf 627⟩ := by
  have hrsp := hat.mach.rsp
  obtain ⟨bs, F2, hbl, hbv, h2⟩ := lp_M_load hat.mem
  obtain ⟨F1, h1⟩ := pk_pact_load hat.mem
  have hm := hat.mem
  rw [pk_body_eq] at hm
  obtain ⟨bs', hbs', hmc⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact hbl
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmc ?_
    first | (simp (config := { zetaDelta := true }) only [hrsp]; bv_omega) |
      (kaddr; rw [hrsp]; laddr)
  case h_len => exact hbs'
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 256#64 := by
    first | (simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨rfl, hat.mach.df, hat.mach.rom, hat.mach.absent.store hmc hbs' _, hat.fr,
    Mem.storeInt_sep _ 8 bs' _ _ ⟨hmc, hbs'⟩ _, ?_, ?_, hr15⟩, ?_⟩
  · first | exact pk_ptr _ | (simp (config := { zetaDelta := true }) only [pk_ptr]; done)
  · first | (simp (config := { zetaDelta := true }) only [pk_sw3264, hbv, BitVec.ofInt_natCast]; done)
  · first | (simp (config := { zetaDelta := true }) only [pk_ofNat32, pk_sw3264, hr14,
        BitVec.ofInt_natCast]; done)

set_option maxHeartbeats 4000000 in
/-- `L4086ef`: `nextelement(active, m, -1)`, to the callee's entry. -/
theorem pk_c3 (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV)
    (s : MachineData) (hF : Fixed t P ctx) (hat : At t P V s)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf (min 651 709) + -11800 ∧
        PkK t P V (refineProg.toExecutable.addrOf (min 651 709)) st'.data ∧
        st'.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1))
      ⟨s, refineProg.toExecutable.addrOf 646⟩ := by
  have hrsp := hat.mach.rsp
  obtain ⟨bs, F2, hbl, hbv, h2⟩ := lp_M_load hat.mem
  obtain ⟨F1, h1⟩ := pk_pact_load hat.mem
  have hm := hat.mem
  rw [pk_body_eq] at hm
  obtain ⟨bs', hbs', hmc⟩ := Owned.elim hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact hbl
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hmc ?_
    first | (simp (config := { zetaDelta := true }) only [hrsp]; bv_omega) |
      (kaddr; rw [hrsp]; laddr)
  case h_len => exact hbs'
  kstep 0
  tactic =>
  rename_i r8
  have hr8 : r8 = P.r - 256#64 := by
    first | (simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  clear_value r8; subst hr8
  refine .done _ ⟨rfl, ⟨rfl, hat.mach.df, hat.mach.rom, hat.mach.absent.store hmc hbs' _, hat.fr,
    Mem.storeInt_sep _ 8 bs' _ _ ⟨hmc, hbs'⟩ _, ?_, ?_, hr15⟩, ?_⟩
  · first | exact pk_ptr _ | (simp (config := { zetaDelta := true }) only [pk_ptr]; done)
  · first | (simp (config := { zetaDelta := true }) only [pk_sw3264, hbv, BitVec.ofInt_natCast]; done)
  · first | rfl | decide

set_option maxHeartbeats 4000000 in
/-- Back from `nextelement` (indices 632 and 651): `mov %eax, %r14d; test; js`/`jns`: a found
element to `L4086c5`, `-1` on (to index `k`). `neg` is whether the jump is `js`. -/
theorem pk_ret (t : MachineData) (P : RP) (V : BV) (s : MachineData) (r : Int) (k : Nat)
    (hat : At t P V s)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hr : (s.regs.rax.toBitVec.setWidth 32).toInt = r) (hk : k = 646) :
    Eventually (step1 refineProg.toExecutable)
      (PKR t P V r k fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 632⟩ := by
  subst hk
  sym =>
  kstep 2
  tactic =>
  refine lp_ckpt fun s1 hs1 => ?_
  have hsf : s1.status.sf = decide (r < 0) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [pk_msb32, hr]
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = s.regs.rax.toBitVec.setWidth 32 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_ofNat32, pk_sw3264]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  have hat1 : At t P V s1 :=
    ⟨⟨by rw [e1.1]; exact hat.mach.rsp, by rw [e1.2.1]; exact hat.mach.df,
      by rw [e1.2.2.1]; exact hat.mach.rom, by rw [e1.2.2.2.1]; exact hat.mach.absent⟩,
      hat.fr, by rw [e1.2.2.2.1]; exact hat.mem⟩
  have hr15' : s1.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [e1.2.2.2.2]; exact hr15
  by_cases hneg : r < 0
  · have hsf' : s1.status.sf = true := by rw [hsf]; exact decide_eq_true hneg
    sym => kstep 1; tactic =>
    simp only [hsf', ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨rfl, hneg, hat1, hr15'⟩)
  · have hsf' : s1.status.sf = false := by rw [hsf]; exact decide_eq_false hneg
    sym => kstep 1; tactic =>
    simp only [hsf', Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, hat1, by rw [hr14]; exact pk_nonneg hr (by omega),
      hr15'⟩)

set_option maxHeartbeats 4000000 in
/-- Back from the second `nextelement` (index 651): `jns L4086c5`, or `rax = *numcells` and
`L40871a`. -/
theorem pk_ret2 (t : MachineData) (P : RP) (V : BV) (s : MachineData) (r : Int) (nc : Nat)
    (hat : At t P V s) (hnc : V.nc = (nc : Int)) (hnc' : nc < 2147483648)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hr : (s.regs.rax.toBitVec.setWidth 32).toInt = r) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => (st'.pc = refineProg.toExecutable.addrOf (min 635 709) ∧ 0 ≤ r ∧
          At t P V st'.data ∧
          st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 r.toNat ∧
          st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) ∨
        (st'.pc = refineProg.toExecutable.addrOf (min 656 709) ∧ r < 0 ∧ At t P V st'.data ∧
          st'.data.regs.rax.toBitVec = BitVec.ofNat 64 nc))
      ⟨s, refineProg.toExecutable.addrOf 651⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine lp_ckpt fun s1 hs1 => ?_
  have hsf : s1.status.sf = decide (r < 0) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [BitVec.and_self, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [pk_msb32, hr]
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = s.regs.rax.toBitVec.setWidth 32 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_ofNat32, pk_sw3264]
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  have hat1 : At t P V s1 :=
    ⟨⟨by rw [e1.1]; exact hat.mach.rsp, by rw [e1.2.1]; exact hat.mach.df,
      by rw [e1.2.2.1]; exact hat.mach.rom, by rw [e1.2.2.2.1]; exact hat.mach.absent⟩,
      hat.fr, by rw [e1.2.2.2.1]; exact hat.mem⟩
  have hr15' : s1.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1) := by
    rw [e1.2.2.2.2]; exact hr15
  by_cases hneg : r < 0
  · have hsf' : s1.status.sf = true := by rw [hsf]; exact decide_eq_true hneg
    sym => kstep 1; tactic =>
    simp only [hsf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨F1, h1⟩ := fr_load hat1.mem .sa0
    have h2 := nc_load hat1.mem
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq h1 ?_
      kaddr; rw [hat1.mach.rsp]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq h2 ?_
      kaddr; simp only [RF.width]; rw [ofInt_ofBytes_toBytes 64 8 rfl, hat1.fr.args.nc]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    refine .done _ (Or.inr ⟨rfl, hneg, ⟨⟨hat1.mach.rsp, hat1.mach.df, hat1.mach.rom,
      hat1.mach.absent⟩, hat1.fr, hat1.mem⟩, ?_⟩)
    simp (config := { zetaDelta := true }) only [Kraken.Effects.All_require_read_access,
      Kraken.Effects.All, ofInt_ofBytes_toBytes 32 4 rfl, hnc, BitVec.ofInt_natCast]
    first | exact lp_sext hnc'
  · have hsf' : s1.status.sf = false := by rw [hsf]; exact decide_eq_false hneg
    sym => kstep 1; tactic =>
    simp only [hsf', Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨rfl, by omega, hat1, by rw [hr14]; exact pk_nonneg hr (by omega),
      hr15'⟩)

set_option maxHeartbeats 10000000 in
/-- `L4086c5` up to the `bit[]` load: `active`'s word of `v` in `rcx`, its address in `rdx`,
`v % 64` in `rax`. -/
theorem pk_found (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV)
    (s : MachineData) (v : Nat) (hF : Fixed t P ctx) (hat : At t P V s) (hv : v < 64 * P.M)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf 644 ∧ At t P V st'.data ∧
        st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v ∧
        st'.data.regs.rdx.toBitVec = cellAddr 8 P.pact (v / 64) ∧
        st'.data.regs.rcx.toBitVec = V.aw (v / 64) ∧
        st'.data.regs.rax.toBitVec = BitVec.ofNat 64 (v % 64) ∧
        st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
      ⟨s, refineProg.toExecutable.addrOf 635⟩ := by
  have hrsp := hat.mach.rsp
  have hq : v / 64 < P.M := by omega
  have hv31 : v < 2147483648 := by have := hF.Mlt; omega
  obtain ⟨F2, h2⟩ := pk_pact_load hat.mem
  obtain ⟨F3, h3⟩ := aw_load hat.mem hq
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    kaddr; rw [hrsp]; laddr
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  kstep 2
  tactic =>
  refine lp_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = cellAddr 8 P.pact (v / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_ofNat32, hr14, pk_ptr, ofNat_toNat_bv,
      BitVec.setWidth_eq, ofNat_toNat_shr0, address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      ofInt_disp_zero, BitVec.add_zero, lp_sw32, lp_sw32', pk_sw3264, pk_sar6 hv31,
      lp_sext (show v / 64 < 2147483648 by omega)]
    first | exact pk_lea8 (by omega)
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (v % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_ofNat32, hr14, ofNat_toNat_bv,
      BitVec.setWidth_eq, ofNat_toNat_shr0, pk_sw3264]
    exact pk_and63 v
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = s.dmem ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r14 = s.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ h3) ?_
    kaddr; first | exact hrdx | (rw [hrdx])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  try simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, ⟨⟨by rw [e1.1]; exact hrsp, by rw [e1.2.1]; exact hat.mach.df,
      by rw [e1.2.2.1]; exact hat.mach.rom, by rw [e1.2.2.2.1]; exact hat.mach.absent⟩,
      hat.fr, by rw [e1.2.2.2.1]; exact hat.mem⟩, by rw [e1.2.2.2.2.2]; exact hr14, hrdx, ?_,
    hrax, by rw [e1.2.2.2.2.1]; exact hr15⟩
  simp (config := { zetaDelta := true }) only [words, pk_word]

end A

section R
variable [WellFormedLayout refineProg]
use_load_rom

set_option maxHeartbeats 4000000 in
/-- `mov bit(,%rax,8), %rax; jmp L407e81`. -/
theorem pk_bit (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV)
    (s : MachineData) (v : Nat) (hF : Fixed t P ctx) (hat : At t P V s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (v % 64)) :
    Eventually (step1 refineProg.toExecutable)
      (fun st' => st'.pc = refineProg.toExecutable.addrOf (min 76 709) ∧
        st'.data.regs.rax.toBitVec = bitAt (v % 64) ∧ At t P V st'.data ∧
        st'.data.regs.r14 = s.regs.r14 ∧ st'.data.regs.rdx = s.regs.rdx ∧
        st'.data.regs.rcx = s.regs.rcx ∧ st'.data.regs.r15 = s.regs.r15)
      ⟨s, refineProg.toExecutable.addrOf 644⟩ := by
  have hj : v % 64 < 64 := Nat.mod_lt _ (by decide)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax, BitVec.setWidth_eq]
    rw [lp_bit_addr hj]
    exact loadInt_none (by decide) (hat.mach.absent (8 * (v % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax, BitVec.setWidth_eq]
    rw [lp_bit_addr hj, hat.mach.rom]
    exact hF.bit _ hj
  kstep 1
  tactic =>
  try simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine .done _ ⟨rfl, ?_, ⟨⟨hat.mach.rsp, hat.mach.df, hat.mach.rom, hat.mach.absent⟩, hat.fr,
    hat.mem⟩, rfl, rfl, rfl, rfl⟩
  simp (config := { zetaDelta := true }) only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

end R

end Track4.Fn.RefineP
