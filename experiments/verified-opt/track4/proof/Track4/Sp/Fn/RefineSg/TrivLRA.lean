import Track4.Sp.Fn.RefineSg.TrivLG

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the reverse write-back (883-899)

`tlra u first k`: the write-back after `k` touched vertices. `TLRL k`: the loop head (892).
`tl_883s`: `TLR0` -> `TLRL 0`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The reverse write-back of the cell at `first` after `k` touched vertices. -/
abbrev tlra {n : Nat} (u : RefineSt n) (first k : Nat) : Array Nat × Array Nat × Nat :=
  revAt (tlpz u first).2.1 (tlpz u first).2.2 (tlpz u first).1 u.cellstart k

/-- The model state during the write-back. -/
abbrev tlrw {n : Nat} (u : RefineSt n) (first k : Nat) : RefineSt n :=
  { u with lab := (tlra u first k).1, cellstart := (tlra u first k).2.1 }

/-- **892**: the write-back's head, `k` touched vertices written back. -/
structure TLRL (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q (tlrw u first k) V s
  w3 : TLW3 V.w3 (tlpz u first).2.2
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64
    (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) (tlpz u first).2.2.size)
  s28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 first
  s18 : BitVec.ofInt 64 (V.fr .s18) = BitVec.ofNat 64 (tlpz u first).2.1
  s40 : BitVec.ofInt 64 (V.fr .s40) = cellAddr 4 P.pl (tlpz u first).2.1
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 first
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.2.size
  r10 : s.regs.r10.toBitVec = BitVec.ofNat 64 (4 * (tlpz u first).2.1)
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlpz u first).2.2.size - 1 - k)
  rcx : s.regs.rcx.toBitVec = cellAddr 4 P.pl ((tlpz u first).2.1 + k)
  hk : k < (tlpz u first).2.2.size

theorem tl_sxw (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  have e : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e]; exact pk_sext hx

theorem tl_lea4z (v : Nat) (hv : v < 2 ^ 60) :
    0#64 + BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = BitVec.ofNat 64 (4 * v) := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 0 = 0 from rfl]
  have e : ((v : Int) * ((4 : Nat) : Int)) = ((4 * v : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]
  simp

theorem tl_lea1 (a : BitVec 64) (v : Nat) :
    a + BitVec.ofInt 64 ((BitVec.ofNat 64 (4 * v)).toInt * ((1 : Nat) : Int)) = cellAddr 4 a v := by
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt, cellAddr]

theorem TLS.tr {a b c : MachineData} (h1 : TLS a b) (h2 : TLS b c) : TLS a c :=
  ⟨h1.rsp.trans h2.rsp, h1.df.trans h2.df, h1.rom.trans h2.rom, h1.r15.trans h2.r15,
    h1.r12.trans h2.r12, h1.r11.trans h2.r11, h1.r9.trans h2.r9, h1.r13.trans h2.r13,
    h1.r14.trans h2.r14, h1.rbp.trans h2.rbp⟩

theorem tl_pa_ge {n : Nat} (vm : Array Nat) (stamp first : Nat) (lab : Array Nat) :
    ∀ k, first ≤ (partAt vm stamp first lab k).2.1 ∧ (partAt vm stamp first lab k).2.1 ≤ first + k
  | 0 => ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | k + 1 => by
    have ih := tl_pa_ge (n := n) vm stamp first lab k
    rw [partAt_succ]
    generalize partAt vm stamp first lab k = p at ih
    unfold partStep
    split
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The whole partition's bounds, in `tlpz` form. -/
theorem tl_pz_bounds {P : RP} {u : RefineSt P.n} {first : Nat} (hCF : TLF P u first) :
    (tlpz u first).1.size = P.n ∧ (∀ i < P.n, (tlpz u first).1[i]! < P.n) ∧
      (tlpz u first).2.1 + (tlpz u first).2.2.size = u.cellend[first]! + 1 ∧
      (∀ i < (tlpz u first).2.2.size, (tlpz u first).2.2[i]! < P.n) ∧
      first ≤ (tlpz u first).2.1 := by
  have he := hCF.en
  have hf := hCF.fe
  obtain ⟨h1, h2, h3, h4⟩ := tl_pa_inv u.vmarks 1 first u.lab hCF.labs hCF.labb
    (u.cellend[first]! + 1 - first) (by omega)
  have h5 := (tl_pa_ge (n := P.n) u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).1
  exact ⟨h1, h2, by rw [h3]; omega, h4, h5⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **883-891**: `rdi = v2`, `rax = hits - 1`, `r10 = 4 v2`, slot `0x18 := v2`,
slot `0x40 := rcx := &lab[v2]`. -/
theorem tl_883s (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hR : TLR0 t P L q u first V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 892 ∧
        ∃ V', TLRL t P L q u first 0 V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 883⟩ := by
  have hC := hR.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  obtain ⟨-, -, hsum, -, -⟩ := tl_pz_bounds hCF
  have hpos := hR.pos
  have hv2n : (tlpz u first).2.1 < P.n := by have := hCF.en; omega
  have e1 : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.rdx.toNat) =
      BitVec.ofNat 64 (tlpz u first).2.1 := tc_sx _ _ hR.rdx (by omega)
  have hb1 : (tlpz u first).2.2.size - 1 < 2 ^ 31 := by have := hCF.en; omega
  have hb2 : (tlpz u first).2.1 < 2 ^ 60 := by omega
  sym =>
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (tlpz u first).2.1 := by
    subst hs1; exact e1
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 ((tlpz u first).2.2.size - 1 - 0) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, hR.rax, Nat.sub_zero]
    exact tl_sxw _ hb1
  have hr101 : s1.regs.r10.toBitVec = BitVec.ofNat 64 (4 * (tlpz u first).2.1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, e1, ofNat_toNat_bv]
    exact tl_lea4z _ hb2
  have g1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = s.dmem ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdx = s.regs.rdx ∧
      s1.regs.r8 = s.regs.r8 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5⟩ := g2
  rw [← g2] at hm hab
  rw [← g1.rsp] at hrsp
  have hl1 : s1.regs.r15.toBitVec = P.pl := by rw [g1.r15]; exact hC.regs.lab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s18).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s18 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl) rfl
  clear hX
  simp only [ofNat_toNat_bv, hdi1] at hm1
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hdi2 : s2.regs.rdi.toBitVec = cellAddr 4 P.pl (tlpz u first).2.1 := by
    subst hs2
    pk_tsimp
    rw [hl1, hr101]
    exact tl_lea1 _ _
  have f1 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r10 = s1.regs.r10 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f2, f3, f4, f5, f6, f7⟩ := f2
  rw [← f2] at hm1 hab1
  rw [← f1.rsp] at hrsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s40).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s40 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl) rfl
  clear hX
  simp only [ofNat_toNat_bv, hdi2] at hm2
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s3 hs3 => ?_
  have hcx3 : s3.regs.rcx.toBitVec = cellAddr 4 P.pl ((tlpz u first).2.1 + 0) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, hdi2, Nat.add_zero]
  have k1 : TLS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k2 : s3.dmem = dm2 ∧ s3.regs.rbx = s2.regs.rbx ∧ s3.regs.rdx = s2.regs.rdx ∧
      s3.regs.r8 = s2.regs.r8 ∧ s3.regs.rax = s2.regs.rax ∧ s3.regs.r10 = s2.regs.r10 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨k2, k3, k4, k5, k6, k7⟩ := k2
  rw [← k2] at hm2 hab2
  have e3 := k1.tr (f1.tr g1)
  refine .done _ ⟨rfl, { V with fr := setF (setF V.fr .s18 (BitVec.ofNat 64 (tlpz u first).2.1).toInt) .s40 (cellAddr 4 P.pl (tlpz u first).2.1).toInt }, ⟨?_, hR.w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hcx3, hpos⟩⟩
  · exact hC.re hm2 hab2 e3.rom e3.df e3.rsp e3.r15 e3.r12 e3.r11 e3.r9 e3.r13 e3.r14 e3.rbp
      (frOk_set (frOk_set hC.at_.fr (by decide) _) (by decide) _)
      (rep_fr (rep_fr hC.rep .s18 (by decide) _) .s40 (by decide) _)
      (by dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)])
      (by dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)])
      (by dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)])
      (by dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]) rfl rfl rfl rfl
  · dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s08
  · dsimp only; rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hR.s28
  · dsimp only; rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
  · dsimp only; rw [setF_self, BitVec.ofInt_toInt]
  · rw [k3, f3, g3]; exact hR.rbx
  · rw [k4, f4, g4]; exact hR.rdx
  · rw [k5, f5, g5]; exact hR.r8
  · rw [k7, f7]; exact hr101
  · rw [k6, f6]; exact hax1

end

end Track4.Sp.Fn.RefineSg
