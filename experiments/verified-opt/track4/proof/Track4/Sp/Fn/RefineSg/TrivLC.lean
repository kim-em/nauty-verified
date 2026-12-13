import Track4.Sp.Fn.RefineSg.TrivLB

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the cell's head (836-848)

`TLP`: the partition head (849) after `k` positions of the cell at `first` (`tlpa`). `tl_836`:
`TLH q u` -> `TLP u first 0`.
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

/-- The partition of the cell at `first` after `k` positions (stamp `1`). -/
abbrev tlpa {n : Nat} (u : RefineSt n) (first k : Nat) : Array Nat × Nat × Array Nat :=
  partAt u.vmarks 1 first u.lab k

/-- `HITS` holds the touched vertices so far. -/
def TLW3 (w3 : Nat → Int) (a : Array Nat) : Prop := ∀ i < a.size, w3 i = (a[i]! : Int)

theorem tl_w3_nil (w3 : Nat → Int) : TLW3 w3 #[] := fun i hi => absurd hi (Nat.not_lt_zero _)

theorem tl_w3_push {w3 : Nat → Int} {a : Array Nat} (h : TLW3 w3 a) (x : Nat) :
    TLW3 (upd w3 a.size x) (a.push x) := w4Rel_push h x

/-- The cell's registers and slots: slot `0x08` = the code before the cell, slot `0x28` =
`rbx` = `first`, `rdi` = `MASH(code, first)`. -/
structure TLK (P : RP) (u : RefineSt P.n) (first : Nat) (V : BV) (s : MachineData) : Prop where
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 u.longcode
  s28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 first
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash u.longcode first)
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 first

/-- **The partition head 849**: `k` positions done, `rax = 4 (first + k)`, `rcx = v2`,
`r8d` = the hits so far. -/
structure TLP (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q { u with lab := (tlpa u first k).1 } V s
  w3 : TLW3 V.w3 (tlpa u first k).2.2
  pk : TLK P u first V s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (first + k))
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (tlpa u first k).2.1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpa u first k).2.2.size
  hk : k < u.cellend[first]! + 1 - first

theorem TLK.mv {P : RP} {u : RefineSt P.n} {first : Nat} {V : BV} {s s' : MachineData}
    (h : TLK P u first V s) (hdi : s'.regs.rdi = s.regs.rdi) (hbx : s'.regs.rbx = s.regs.rbx) :
    TLK P u first V s' :=
  ⟨h.s08, h.s28, by rw [hdi]; exact h.rdi, by rw [hbx]; exact h.rbx⟩

/-- `TLK` after a store to a slot other than `0x08`, `0x28`. -/
theorem TLK.re {P : RP} {u : RefineSt P.n} {first : Nat} {V V' : BV} {s s' : MachineData}
    (h : TLK P u first V s) (h08 : V'.fr .s08 = V.fr .s08) (h28 : V'.fr .s28 = V.fr .s28)
    (hdi : s'.regs.rdi = s.regs.rdi) (hbx : s'.regs.rbx = s.regs.rbx) : TLK P u first V' s' :=
  ⟨by rw [h08]; exact h.s08, by rw [h28]; exact h.s28, by rw [hdi]; exact h.rdi,
    by rw [hbx]; exact h.rbx⟩

theorem tl_shl2 (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.ofNat 64 x <<< 2 = BitVec.ofNat 64 (4 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **836-848**: `first = HITCELL[q]`, slot `0x28 := first`, `rdi = MASH(code, first)`. -/
theorem tl_836 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (V : BV) (s : MachineData) (hF : Fixed t P) (hH : TLH t P L q u V s)
    (hCF : TLF P u L[q]!) (hqn : q < P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 849 1555) ∧
        ∃ V', TLP t P L q u L[q]! 0 V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 836⟩ := by
  have hC := hH.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hfn := hCF.fn
  have hq4 : q < P.c4 := Nat.lt_of_lt_of_le hqn hF.c4
  have e10 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) =
      BitVec.ofNat 64 q := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s10
  have e30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.p4 := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s30
  have e08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 u.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hH.s08
  have e4 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w4 q)))) =
      BitVec.ofNat 64 L[q]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.w4 q hC.hq, BitVec.ofInt_natCast]
    exact pk_sext (by omega)
  obtain ⟨F4, hF4⟩ := w4_load hm hq4
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s10).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s30).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e10, e30, e08]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF4 ?_
    kaddr; simp only [cellAddr, RP.p4, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e4]
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s28).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s28 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 2 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  have hlc := hH.lc
  have hL : L[q]! < 2 ^ 31 := by omega
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (L[q]! + 0)) := by
    subst hs1
    simp only [ofNat_toNat_bv, Nat.add_zero]
    exact tl_shl2 _ hL
  have hrbx : s1.regs.rbx.toBitVec = BitVec.ofNat 64 L[q]! := by
    subst hs1
    simp only [ofNat_toNat_bv]
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 L[q]! := by
    subst hs1
    simp only [ofNat_toNat_bv]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact pk_sext hL
  have hrdi : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash u.longcode L[q]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, tb_xor _ hlc]
    rw [te_mash2 u.longcode L[q]! _ (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq
    have := mash_lt u.longcode L[q]!
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hr8 : s1.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 0 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
    rfl
  have e1 : s1.regs.rsp = s.regs.rsp ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = s.regs.r15 ∧ s1.regs.r12 = s.regs.r12 ∧ s1.regs.r11 = s.regs.r11 ∧
      s1.regs.r9 = s.regs.r9 ∧ s1.regs.r13 = s.regs.r13 ∧ s1.regs.r14 = s.regs.r14 ∧
      s1.regs.rbp = s.regs.rbp := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e1
  rw [← e4] at hm1 hab1
  simp only [ofNat_toNat_bv] at hm1
  have hCC := hC.re (w' := { u with lab := (tlpa u L[q]! 0).1 })
    (V' := { V with fr := setF V.fr .s28 (BitVec.ofNat 64 L[q]!).toInt }) hm1 hab1 e3 e2 e1 e5 e6 e7 e8 e9
    e10 e11 (frOk_set hC.at_.fr (by decide) _)
    (tl_rep_congr (rep_fr hC.rep .s28 (by decide) _) rfl rfl rfl rfl rfl rfl)
    (setF_ne (f := RSF.s28) (g := RSF.s10) V.fr (BitVec.ofNat 64 L[q]!).toInt (by decide))
    (setF_ne (f := RSF.s28) (g := RSF.s30) V.fr (BitVec.ofNat 64 L[q]!).toInt (by decide))
    (setF_ne (f := RSF.s28) (g := RSF.s38) V.fr (BitVec.ofNat 64 L[q]!).toInt (by decide))
    (setF_ne (f := RSF.s28) (g := RSF.s48) V.fr (BitVec.ofNat 64 L[q]!).toInt (by decide)) rfl rfl rfl rfl
  refine .done _ ⟨rfl, _, ⟨hCC, tl_w3_nil _,
    ⟨by dsimp only; rw [setF_ne _ _ (by decide)]; exact hH.s08,
      by dsimp only; rw [setF_self, BitVec.ofInt_toInt], hrdi, hrbx⟩,
    hrax, hrcx, hr8, by have := hCF.fe; omega⟩⟩

end

end Track4.Sp.Fn.RefineSg
