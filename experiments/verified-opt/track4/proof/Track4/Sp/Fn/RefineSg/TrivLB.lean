import Track4.Sp.Fn.RefineSg.TrivLA
import Track4.Sp.Fn.RefineSg.PickC

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: program points, the set-up (830-835)

`TLC`: what stays fixed over the cell loop (the frame slots `0x10 = q`, `0x30`, `0x38`, `0x48`,
`r9 = HITS`, `r13w = vmark2_val`, `r14 = vmark2`, `rbp = CELLSTART`), with `Rep` of a model
state `w`. `TLH`: the loop head (836) and its bottom (954), slot `0x08` = `w.longcode`.
`tl_830`: `TF` -> `TLH 0` at 836.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open Track4.IO (rip_addr bv_ne_zero)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The cell loop's fixed part, `q` cells done (or the `q`-th in progress), model state `w`. -/
structure TLC (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V w
  regs : LoopRegs P s
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 q
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  s38 : Int.toBytes 4 (V.fr .s38) = Int.toBytes 4 (L.size : Int)
  s48 : BitVec.ofInt 64 (V.fr .s48) = P.p2
  r9 : s.regs.r9.toBitVec = P.p3
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 w.vmarks
  w4 : W4Rel V.w4 L
  hq : q < L.size

/-- **The loop head 836** (and its bottom 954): slot `0x08` = the code. -/
structure TLH (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n) (V : BV)
    (s : MachineData) : Prop where
  c : TLC t P L q w V s
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 w.longcode
  lc : w.longcode < 32768

/-- `TLC` at a state with the same memory and fixed registers. -/
theorem TLC.mv {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n} {V : BV}
    {s s' : MachineData} (h : TLC t P L q w V s) (hmem : s'.dmem = s.dmem) (hrom : s'.rom = s.rom)
    (hdf : s'.df = s.df) (hrsp : s'.regs.rsp = s.regs.rsp) (h15 : s'.regs.r15 = s.regs.r15)
    (h12 : s'.regs.r12 = s.regs.r12) (h11 : s'.regs.r11 = s.regs.r11)
    (h9 : s'.regs.r9 = s.regs.r9) (h13 : s'.regs.r13 = s.regs.r13)
    (h14 : s'.regs.r14 = s.regs.r14) (hbp : s'.regs.rbp = s.regs.rbp) : TLC t P L q w V s' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩, h.at_.fr,
      by rw [hmem]; exact h.at_.mem⟩, h.rep,
    ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn, by rw [h11]; exact h.regs.level⟩,
    h.s10, h.s30, h.s38, h.s48, by rw [h9]; exact h.r9, by rw [h13]; exact h.r13,
    by rw [h14]; exact h.r14, by rw [hbp]; exact h.rbp, h.mk2, h.w4, h.hq⟩

/-- `TLC` after stores: new values `V'`, model `w'`. -/
theorem TLC.re {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n} {V : BV}
    {s : MachineData} (h : TLC t P L q w V s) {w' : RefineSt P.n} {V' : BV} {s' : MachineData}
    (hmem : s'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 s'.dmem) (hrom : s'.rom = s.rom)
    (hdf : s'.df = s.df) (hrsp : s'.regs.rsp = s.regs.rsp) (h15 : s'.regs.r15 = s.regs.r15)
    (h12 : s'.regs.r12 = s.regs.r12) (h11 : s'.regs.r11 = s.regs.r11)
    (h9 : s'.regs.r9 = s.regs.r9) (h13 : s'.regs.r13 = s.regs.r13)
    (h14 : s'.regs.r14 = s.regs.r14) (hbp : s'.regs.rbp = s.regs.rbp)
    (hfr : FrOk t P V'.fr) (hrep : Rep P V' w')
    (h10 : V'.fr .s10 = V.fr .s10) (h30 : V'.fr .s30 = V.fr .s30) (h38 : V'.fr .s38 = V.fr .s38)
    (h48 : V'.fr .s48 = V.fr .s48) (hst2 : V'.st2 = V.st2) (hmk2 : V'.mk2 = V.mk2)
    (hvm : w'.vmarks = w.vmarks) (hw4 : V'.w4 = V.w4) : TLC t P L q w' V' s' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, hfr, hmem⟩, hrep,
    ⟨by rw [h15]; exact h.regs.lab, by rw [h12]; exact h.regs.ptn, by rw [h11]; exact h.regs.level⟩,
    by rw [h10]; exact h.s10, by rw [h30]; exact h.s30, by rw [h38]; exact h.s38,
    by rw [h48]; exact h.s48, by rw [h9]; exact h.r9, by rw [h13, hst2]; exact h.r13,
    by rw [h14]; exact h.r14, by rw [hbp]; exact h.rbp, by rw [hmk2, hst2, hvm]; exact h.mk2,
    by rw [hw4]; exact h.w4, h.hq⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **830-835**: `rax = ACTIVE`, `r9 = HITS`, slot `0x10 := 0`, slot `0x48 := ACTIVE`. -/
theorem tl_830 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (V : BV) (s : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hpos : 0 < (tT P st split).size)
    (hT : TF t P st split V (tlL P st split) s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 836 1555) ∧
        ∃ V', TLH t P (tlL P st split) 0 (tInit P st split W) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 830⟩ := by
  have hm := hT.at_.mem
  have hrsp := hT.at_.mach.rsp
  have hab := hT.at_.mach.rom.2
  have r831 := hAd.ripC.r831
  have r832 := hAd.ripC.r832
  obtain ⟨F2, hF2⟩ := b_load hm .work2
  obtain ⟨F3, hF3⟩ := b_load hm .work3
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r831]
    exact at_eq hF2 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r832]
    exact at_eq hF3 rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s10).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access,
    Kraken.Effects.All, nausparse_width, ofInt_ofBytes_toBytes 64 8 rfl]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s10 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s48).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s48 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨hrsp, hT.at_.mach.df, ⟨hT.at_.mach.rom.1, hab2⟩⟩,
    frOk_set (frOk_set hT.at_.fr (by decide) _) (by decide) _, hm2⟩,
    rep_fr (rep_fr (tInit_rep hT.rep split W) .s10 (by decide) _) .s48 (by decide) _,
    ⟨hT.regs.lab, hT.regs.ptn, hT.regs.level⟩, ?_, ?_, ?_, ?_, rfl, hT.r13, hT.r14, hT.rbp, hT.mk2, hT.w4, ?_⟩, ?_, mash_lt _ _⟩⟩
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hT.s30
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), sortCells_size]; exact hT.s38
  · dsimp only
    rw [setF_self, BitVec.ofInt_toInt, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.setWidth_eq]
  · rw [sortCells_size]; exact hpos
  · dsimp only
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hT.s08

end

end Track4.Sp.Fn.RefineSg
