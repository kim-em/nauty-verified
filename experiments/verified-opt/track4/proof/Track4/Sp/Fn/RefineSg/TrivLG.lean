import Track4.Sp.Fn.RefineSg.TrivLF

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the whole partition (849-873)

`tl_part`: from the partition head (849) to one of its two exits, 875 (`E1`) or 973 (`TLE2`).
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

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **861-864**: the same load as `tl_849`, with `jnz`. -/
theorem tl_861 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hS : TLP t P L q u first k V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 854 1555) ∧ ¬ tlhit u first k ∧
        TLV t P L q u first k V m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 865 1555) ∧ tlhit u first k ∧
        TLV t P L q u first k V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 861⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  obtain ⟨hj, hv, -, -, -, -⟩ := tl_pa_bounds hCF hS.hk
  have hlab : V.lab (first + k) = ((tlpa u first k).1[first + k]! : Int) := hC.rep.lab (first + k) hj
  have hmk := mkRel_get hC.mk2 hF.mc2 hv
  have hrsi := hS.pk
  generalize hx : (tlpa u first k).1[first + k]! = x at hlab hv hmk
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  obtain ⟨Fm, hFm⟩ := mk2_load hm (Nat.lt_of_lt_of_le hv hF.mc2)
  have el := tl_ldsx hlab (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hS.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFm ?_
    kaddr; simp only [cellAddr, hC.r14, RP.pm2, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hb16 : BitVec.ofNat 16 s.regs.r13.toNat = BitVec.ofInt 16 V.st2 := by
    show BitVec.ofNat 16 s.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.r13
  have hst2 := hC.rep.marks.st2
  have hmk2 := hC.rep.marks.mk2 _ (Nat.lt_of_lt_of_le hv hF.mc2)
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 16 2 rfl,
    hb16, tc_eq16 _ _ ⟨hmk2.1, Int.le_trans hmk2.2 hst2.2⟩ ⟨by omega, hst2.2⟩]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 x := by
    subst hs1; simp only [ofNat_toNat_bv]
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm1 : s1.dmem = s.dmem := by subst hs1; rfl
  have g1 : s1.regs.rax = s.regs.rax ∧ s1.regs.rcx = s.regs.rcx ∧ s1.regs.r8 = s.regs.r8 ∧
      s1.regs.rdi = s.regs.rdi ∧ s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := g1
  have hPV : TLV t P L q u first k V s1 :=
    ⟨⟨hC.cs hm1 e1, hS.w3, hS.pk.mv g4 g5, by rw [g1]; exact hS.rax, by rw [g2]; exact hS.rcx,
      by rw [g3]; exact hS.r8, hS.hk⟩, by rw [hrsi1, hx]⟩
  have hz : s1.status.zf = decide (V.mk2 x = V.st2) := by subst hs1; rfl
  clear hs1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : V.mk2 x = V.st2
  · simp only [decide_eq_true hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by show u.vmarks[(tlpa u first k).1[first + k]!]! = 1; rw [hx]; exact hmk.1 hh, hPV⟩)
  · simp only [decide_eq_false hh, Bool.not_false, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by show ¬ u.vmarks[(tlpa u first k).1[first + k]!]! = 1; rw [hx]; exact fun h => hh (hmk.2 h), hPV⟩)

/-- **883**: the reverse write-back's entry. `edx = v2`, `r8d` = the hits (`> 0`),
`rax = hits - 1`, slot `0x08` = the code after hashing `first` and the hits,
slot `0x28` = `rbx` = `first`. -/
structure TLR0 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q { u with lab := (tlpz u first).1 } V s
  w3 : TLW3 V.w3 (tlpz u first).2.2
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64
    (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) (tlpz u first).2.2.size)
  s28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 first
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 first
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.2.size
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlpz u first).2.2.size - 1)
  pos : 0 < (tlpz u first).2.2.size

/-- The partition's exits. -/
abbrev TLX (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n) (first : Nat)
    (m : MachineState) : Prop :=
  (m.pc = refineSgProg.toExecutable.addrOf (min 875 1555) ∧ ∃ V', E1 t P L q u first V' m.data) ∨
  (m.pc = refineSgProg.toExecutable.addrOf (min 973 1555) ∧ ∃ V', TLE2 t P L q u first V' m.data)

theorem tl_loaded (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (hF : Fixed t P) (hCF : TLF P u first) (d : Nat) :
    ∀ (k : Nat) (V : BV) (s : MachineData) (pc : Int64),
      k + d + 1 = u.cellend[first]! + 1 - first →
      ((pc = refineSgProg.toExecutable.addrOf (min 854 1555) ∧ ¬ tlhit u first k) ∨
        (pc = refineSgProg.toExecutable.addrOf (min 865 1555) ∧ tlhit u first k)) →
      TLV t P L q u first k V s →
      Eventually (step1 refineSgProg.toExecutable) (TLX t P L q u first) ⟨s, pc⟩ := by
  induction d with
  | zero =>
    intro k V s pc hd hpc hS
    rcases hpc with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · refine eventually_trans _ _ _ _ (tl_854 t P L q u first k V s hF hCF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, -, V1, hE⟩ | ⟨-, V1, hP⟩)
      · exact .done _ (Or.inl ⟨hpc, V1, hE⟩)
      · exact absurd hP.hk (by omega)
    · refine eventually_trans _ _ _ _ (tl_865 t P L q u first k V s hF hCF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, -, V1, hE⟩ | ⟨-, V1, hP⟩)
      · exact .done _ (Or.inr ⟨hpc, V1, hE⟩)
      · exact absurd hP.hk (by omega)
  | succ d ih =>
    intro k V s pc hd hpc hS
    rcases hpc with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
    · refine eventually_trans _ _ _ _ (tl_854 t P L q u first k V s hF hCF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, -, V1, hE⟩ | ⟨hpc, V1, hP⟩)
      · exact .done _ (Or.inl ⟨hpc, V1, hE⟩)
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _ (tl_861 t P L q u first (k + 1) V1 s1 hF hCF hP) ?_
        rintro ⟨s2, pc2⟩ (⟨hpc2, hh2, hS2⟩ | ⟨hpc2, hh2, hS2⟩)
        · simp only at hpc2; subst hpc2
          exact ih (k + 1) _ s2 _ (by omega) (Or.inl ⟨rfl, hh2⟩) hS2
        · simp only at hpc2; subst hpc2
          exact ih (k + 1) _ s2 _ (by omega) (Or.inr ⟨rfl, hh2⟩) hS2
    · refine eventually_trans _ _ _ _ (tl_865 t P L q u first k V s hF hCF hS hh) ?_
      rintro ⟨s1, pc1⟩ (⟨hpc, -, V1, hE⟩ | ⟨hpc, V1, hP⟩)
      · exact .done _ (Or.inr ⟨hpc, V1, hE⟩)
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _ (tl_849 t P L q u first (k + 1) V1 s1 hF hCF hP) ?_
        rintro ⟨s2, pc2⟩ (⟨hpc2, hh2, hS2⟩ | ⟨hpc2, hh2, hS2⟩)
        · simp only at hpc2; subst hpc2
          exact ih (k + 1) _ s2 _ (by omega) (Or.inl ⟨rfl, hh2⟩) hS2
        · simp only at hpc2; subst hpc2
          exact ih (k + 1) _ s2 _ (by omega) (Or.inr ⟨rfl, hh2⟩) hS2

/-- **The partition** (849): to its exits. -/
theorem tl_part (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hS : TLP t P L q u first 0 V s) :
    Eventually (step1 refineSgProg.toExecutable) (TLX t P L q u first)
      ⟨s, refineSgProg.toExecutable.addrOf (min 849 1555)⟩ := by
  have hk := hS.hk
  refine eventually_trans _ _ _ _ (tl_849 t P L q u first 0 V s hF hCF hS) ?_
  rintro ⟨s2, pc2⟩ (⟨hpc2, hh2, hS2⟩ | ⟨hpc2, hh2, hS2⟩)
  · exact tl_loaded t P L q u first hF hCF (u.cellend[first]! + 1 - first - 1) 0 _ s2 _
      (by omega) (Or.inl ⟨hpc2, hh2⟩) hS2
  · exact tl_loaded t P L q u first hF hCF (u.cellend[first]! + 1 - first - 1) 0 _ s2 _
      (by omega) (Or.inr ⟨hpc2, hh2⟩) hS2

end

end Track4.Sp.Fn.RefineSg
