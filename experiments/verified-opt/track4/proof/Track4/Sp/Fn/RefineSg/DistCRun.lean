import Track4.Sp.Fn.RefineSg.DistCPure

/-!
# `CellSeg`: the first run (238-258, 249-254)

`fr_238` (238-248): `MASH(longcode, first)` into slot `0x08`, `w1 = HITS[lab[first]]`, to the
run's head (255) with `v2 = first + 1`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem rep_hash {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) (v : Nat) :
    Rep P V (s.hash v) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

/-- `MASH` into slot `0x08` keeps `DM` (of the hashed state). -/
theorem DM.sethash {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P s V m) (v : Nat) (x : Int)
    (hx : BitVec.ofInt 64 x = BitVec.ofNat 64 (mash s.longcode v)) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr .s08 x })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P (s.hash v) { V with fr := setF V.fr .s08 x } m' := by
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, pk_frOk h.at_.fr .s08 x (by decide), hmem⟩,
    rep_hash (pk_rep_fr h.rep .s08 x (by decide)) v, h.hits, ?_, ?_,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s08) = _; rw [setF_self]; exact hx
  · exact Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide)
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s18) = _; rw [setF_ne _ _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr .s08 x .s30) = _; rw [setF_ne _ _ (by decide)]; exact h.s30

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **238-248**: to the first run's head (255) with `v2 = first + 1`. -/
theorem fr_238 (t : MachineData) (P : RP) (s : RefineSt P.n) (first : Nat) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hC : C238 t P s first V m)
    (hlab : s.lab[first]! < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 255 1555) ∧
        ∃ V', R255 t P s first (first + 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 238⟩ := by
  have hD := hC.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlt := hC.lt
  have hlc := hD.lc
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 s.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hD.code
  obtain ⟨F8, hF8⟩ := fr_load hm .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF8 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h08]
  sym =>
  kstep 6
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (mash s.longcode first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hC.rdi]
    rw [BitVec.add_comm]
    exact pk_mash_bv _ _ hlc (by omega)
  have hr11 : s1.regs.r11.toBitVec = P.pl + BitVec.ofNat 64 (4 * first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.mul_one, BitVec.ofInt_toInt,
      hD.lab, hC.rax, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
    simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt]
  have hr10 : s1.regs.r10.toBitVec = P.pp - 4#64 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hC.r10]
    try bv_omega
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (first + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hC.rax]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (e1.2.2.2.1 ▸ hF8) ?_
    kaddr; rw [e1.1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st (e1.2.2.2.1 ▸ hm) (e1.2.2.2.1 ▸ hab) .s08 hX
    (by kaddr; rw [e1.1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : s1.regs.rsi.toBitVec.toInt = y at hm2
  have hy : BitVec.ofInt 64 y = BitVec.ofNat 64 (mash s.longcode first) := by
    rw [← hY, BitVec.ofInt_toInt, hrsi1]
  clear hY
  have hl3 : s.lab[first]! < P.c3 := by have := hF.c3; omega
  obtain ⟨Fl, hFl⟩ := lab_load hm2 hlt
  obtain ⟨Fw, hFw⟩ := w3_load hm2 hl3
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab first)))) =
      BitVec.ofNat 64 s.lab[first]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hlt, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hr11]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, e1.2.2.2.2.2.2.2.1, hD.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 s.lab[first]!))) =
      BitVec.ofNat 32 s.hits[s.lab[first]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.hits _ hlab, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm2 ∧ s2.rom = m.rom ∧ s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧
      s2.regs.r12 = m.regs.r12 ∧ s2.regs.r15 = m.regs.r15 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbx = m.regs.rbx ∧ s2.regs.rdx = m.regs.rdx ∧
      s2.regs.r13 = m.regs.r13 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r10 = s1.regs.r10 ∧
      s2.regs.r11 = s1.regs.r11 := by
    subst hs2; exact ⟨rfl, e1.2.2.1, e1.1, e1.2.1, e1.2.2.2.2.2.1, e1.2.2.2.2.1, e1.2.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.1, e1.2.2.2.2.2.2.2.2.2.2, rfl,
      rfl, rfl⟩
  have hsi2 : s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[s.lab[first]!]! := by
    subst hs2
    simp only [hwv, ofNat_toNat_bv, pk_sw32, Track4.Fn.RefineP.pk_sw3264]
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩ := e2
  have hm2' : s2.dmem =⋆ Body P { V with fr := setF V.fr .s08 y } := by rw [f1]; exact hm2
  have hab2' : Absent sparseBit 512 s2.dmem := by rw [f1]; exact hab2
  have hDM := hD.sethash first y hy s2 hm2' hab2' f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, ⟨hDM, ?_, ?_, ?_, hsi2, ?_, ?_, ?_, ?_⟩⟩
  · rw [f12]; exact hrax
  · rw [f9]; exact hC.rbx
  · rw [f10]; simpa using hC.rdx
  · rw [f13]; exact hr10
  · rw [f14]; exact hr11
  · rw [f11]; exact hC.r13
  · show BitVec.ofInt 32 (setF V.fr .s08 y .s28) = _; rw [setF_ne _ _ (by decide)]; exact hC.s28

end

end Track4.Sp.Fn.RefineSg
