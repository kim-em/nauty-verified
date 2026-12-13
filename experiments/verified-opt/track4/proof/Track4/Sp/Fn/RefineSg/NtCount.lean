import Track4.Sp.Fn.RefineSg.NtReset
import Track4.Sp.Fn.RefineSg.StartA
import Track4.Sp.Fn.RefineSg.NtCPure
import Track4.Sp.Fn.RefineSg.NtSg

/-!
# `refine_sg`'s nontrivial pass, part 1: the count phase's states and its setup (446-455)

`NC`: what holds throughout the count phase (registers `r14 = work1`, `r10 = vmark1`,
`rbx = work3`, `r13d = n`, `r9w = stamp`, slot `0x18 = work4`; the values `V` agree with the
pass's entry values `V0` but for the frame, `HITS`, `HITCELL`, `vmark1`). `OH`: the outer head
`L40b198` (456) at position `q` of the splitter cell with the count state `countTo q`.
`nc_setup`: 446-455, from `NtR` to `OH` at `q = split`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.IO (rip_addr)

/-- The count phase's invariant registers and values. -/
structure NC (t : MachineData) (P : RP) (st : RefineSt P.n) (V0 V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  vlab : V.lab = V0.lab
  vptn : V.ptn = V0.ptn
  vnc : V.nc = V0.nc
  vaw : V.aw = V0.aw
  vw1 : V.w1 = V0.w1
  vw2 : V.w2 = V0.w2
  vst1 : V.st1 = V0.st1
  vmk2 : V.mk2 = V0.mk2
  vst2 : V.st2 = V0.st2
  rep : Rep P V0 st
  regs : LoopRegs P s
  fr24 : V.fr .s24 = V0.fr .s24
  fr28 : V.fr .s28 = V0.fr .s28
  fr40 : V.fr .s40 = V0.fr .s40
  s18 : BitVec.ofInt 64 (V.fr .s18) = P.p4
  r14 : s.regs.r14.toBitVec = P.p1
  r10 : s.regs.r10.toBitVec = P.pm1
  rbx : s.regs.rbx.toBitVec = P.p3
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n
  r9 : s.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 V0.st1

/-- **The count scan's outer head `L40b198`** (456): position `q` of the splitter cell, slot
`0x10 = 4 q`, `r8` = the number of touched cells; the arrays hold `countTo q` on
`withScrX st V0.w3`. -/
structure OH (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (countTo P.g (withScrX st V0.w3) split q).2.2.size
  crel : CRel P V0.st1 V0.w3 (countTo P.g (withScrX st V0.w3) split q).1
    (countTo P.g (withScrX st V0.w3) split q).2.1 (countTo P.g (withScrX st V0.w3) split q).2.2
    V.w3 V.w4 V.mk1

/-- The count state after the first `r` neighbours of position `q`. -/
abbrev cE (P : RP) (st : RefineSt P.n) (W : Nat → Int) (split q r : Nat) : NautyVerified.Proofs.Sparse.Refine.Nontrivial.CS :=
  edgesTo P.g (withScrX st W) (countTo P.g (withScrX st W) split q) q r

/-- `CRel` of a count state. -/
abbrev CR (P : RP) (V0 V : BV) (c : NautyVerified.Proofs.Sparse.Refine.Nontrivial.CS) : Prop :=
  CRel P V0.st1 V0.w3 c.1 c.2.1 c.2.2 V.w3 V.w4 V.mk1

/-- The low 4 bytes of slot `0x08` hold `level` (spilled `r11d`). -/
def S08L (P : RP) (V : BV) : Prop :=
  Int.toBytes 4 (V.fr .s08) = Int.toBytes 4 (BitVec.ofNat 32 P.level).toInt

/-- **The neighbour loop's head `L40b1e5`** (478): the `r`-th neighbour of position `q`,
`rdx = &e[v[lab q] + r]`, `rbp = &e[v[lab q] + deg]`. -/
structure IH (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < deg P.g (withScrX st V0.w3) q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  s08 : S08L P V
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q r).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q r)
  rdx : s.regs.rdx.toBitVec = P.L.e + 4#64 * BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + r)
  rbp : s.regs.rbp.toBitVec = P.L.e + 4#64 *
    BitVec.ofNat 64 (P.G.offsets[st.lab[q]!]! + deg P.g (withScrX st V0.w3) q)

/-- **After position `q`'s neighbours, `L40b245`** (505): `r11d = level`, the arrays hold
`countTo (q + 1)`. -/
structure OT (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec =
    BitVec.ofNat 64 (countTo P.g (withScrX st V0.w3) split (q + 1)).2.2.size
  crel : CR P V0 V (countTo P.g (withScrX st V0.w3) split (q + 1))

section
variable [WellFormedLayout refineSgProg]
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000 in
/-- 446-455: `rax = work4`, slot `0x10 = rbp = 4 split`, `r8 = 0`, `r14 = work1`,
`r10 = vmark1`, slot `0x18 = work4`, `rbx = work3`, `r13d = n`. -/
theorem nc_setup (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hR : NtR t P st split V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 456 1555) ∧
        ∃ x10 x18, m.data.regs.r8.toBitVec = 0#64 ∧
          NC t P st V { V with fr := setF (setF V.fr .s10 x10) .s18 x18 } m.data ∧
          BitVec.ofInt 64 x10 = BitVec.ofNat 64 (4 * split))
      ⟨s, refineSgProg.toExecutable.addrOf 446⟩ := by
  have hm := hR.at_.mem
  have hrsp := hR.at_.mach.rsp
  have hab := hR.at_.mach.rom.2
  have r447 := hAd.ripB.r447
  have r450 := hAd.ripB.r450
  have r451 := hAd.ripB.r451
  have r453 := hAd.ripB.r453
  obtain ⟨F4, h4⟩ := b_load hm .work4
  rw [nausparse_width] at h4
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r447]
    exact at_eq h4 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  obtain ⟨F10, h10⟩ := fr_load hm .s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F1, h1⟩ := b_load hm1 .work1
  rw [nausparse_width] at h1
  obtain ⟨Fm, hm1b⟩ := b_load hm1 .vmark1
  rw [nausparse_width] at hm1b
  obtain ⟨F18, h18⟩ := fr_load hm1 .s18
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r450]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r451]
    exact at_eq hm1b rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq h18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s18 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨F3, h3⟩ := b_load hm2 .work3
  rw [nausparse_width] at h3
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r453]
    exact at_eq h3 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  have hb : ∀ f : NausparseF, BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b f))) =
      BitVec.ofInt 64 (P.b f) := fun f => ofInt_ofBytes_toBytes 64 8 rfl _
  refine .done _ ⟨rfl, _, _, ?_, ⟨⟨⟨hrsp, hR.at_.mach.df, hR.at_.mach.rom.1, hab2⟩,
    frOk_set (frOk_set hR.at_.fr (by decide) _) (by decide) _, hm2⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hR.rep,
    ⟨hR.regs.lab, hR.regs.ptn, hR.regs.level⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR.r9⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.xor_self]; rfl
  · simp only [setF_ne _ _ (show RSF.s24 ≠ RSF.s18 by decide), setF_ne _ _ (show RSF.s24 ≠ RSF.s10 by decide)]
  · simp only [setF_ne _ _ (show RSF.s28 ≠ RSF.s18 by decide), setF_ne _ _ (show RSF.s28 ≠ RSF.s10 by decide)]
  · simp only [setF_ne _ _ (show RSF.s40 ≠ RSF.s18 by decide), setF_ne _ _ (show RSF.s40 ≠ RSF.s10 by decide)]
  · simp only [setF_self, BitVec.ofInt_toInt, hb, ofNat_toNat_bv]
  · exact hb _
  · exact hb _
  · exact hb _
  · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)))) = _
    rw [hn32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · simp only [setF_ne _ _ (show RSF.s10 ≠ RSF.s18 by decide), setF_self, BitVec.ofInt_toInt, hR.rbp]

end
end Track4.Sp.Fn.RefineSg
