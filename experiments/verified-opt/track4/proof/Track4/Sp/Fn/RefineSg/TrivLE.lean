import Track4.Sp.Fn.RefineSg.TrivLD

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: an untouched position (854-864)

`tl_854`: `lab[v2++] := lab[j]`; `ptn[j] <= level` -> 875 (`E1`), else 861 (`TLP (k+1)`).
`tl_861`: the next load (as `tl_849`).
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

/-- The whole partition of the cell at `first`. -/
abbrev tlpz {n : Nat} (u : RefineSt n) (first : Nat) : Array Nat × Nat × Array Nat :=
  tlpa u first (u.cellend[first]! + 1 - first)

/-- **875**: the partition ended on an untouched vertex; `edx = v2`, `r8d` = the hits. -/
structure E1 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q { u with lab := (tlpz u first).1 } V s
  w3 : TLW3 V.w3 (tlpz u first).2.2
  pk : TLK P u first V s
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (tlpz u first).2.2.size

/-- The cell's end test: `ptn[first + k] <= level` exactly at its last position. -/
theorem tl_end {P : RP} {u : RefineSt P.n} {first k : Nat} (hCF : TLF P u first)
    (hk : k < u.cellend[first]! + 1 - first) :
    (u.ptn[first + k]! ≤ P.level ↔ k + 1 = u.cellend[first]! + 1 - first) := by
  obtain ⟨h0, -, hin, hl⟩ := hCF.cell
  constructor
  · intro h
    by_cases hne : k + 1 = u.cellend[first]! + 1 - first
    · exact hne
    · have := hin (first + k) (by omega) (by omega)
      omega
  · intro h
    rw [show first + k = first + (u.cellend[first]! + 1 - first) - 1 by omega]
    exact hl

theorem tl_add4 (x : Nat) (hx : x < 2 ^ 60) :
    BitVec.ofNat 64 (4 * x) + 4#64 = BitVec.ofNat 64 (4 * (x + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem TLC.wlab {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n} {V : BV}
    {s : MachineData} {A B : Array Nat} (h : TLC t P L q { w with lab := A } V s) (e : B = A) :
    TLC t P L q { w with lab := B } V s := e ▸ h

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **854-860**. -/
theorem tl_854 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hS : TLV t P L q u first k V s) (hh : ¬ tlhit u first k) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 875 1555) ∧
        k + 1 = u.cellend[first]! + 1 - first ∧ ∃ V', E1 t P L q u first V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 861 ∧ ∃ V', TLP t P L q u first (k + 1) V' m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 854⟩ := by
  have hL := hS.l
  have hC := hL.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  obtain ⟨hj, hv, hsz, -, hsum, -⟩ := tl_pa_bounds hCF hL.hk
  have ep := tl_pa_succ_n hh
  have hv2 : (tlpa u first k).2.1 < P.n := by omega
  have hps : u.ptn[first + k]! < 2147483648 := hC.rep.ptnSmall _ hj
  have hpt : V.ptn (first + k) = (u.ptn[first + k]! : Int) := hC.rep.ptn _ hj
  have hrep := tl_rep_lab hC.rep hv2 hsz (tlpa u first k).1[first + k]!
  have hend := tl_end hCF hL.hk
  have hrsi := hS.rsi
  generalize hx : (tlpa u first k).1[first + k]! = x at hv hrep hrsi ep
  generalize hy : (tlpa u first k).2.1 = y at hv2 hrep ep hsum
  replace ep : tlpa u first (k + 1) = ((tlpa u first k).1.set! y x, y + 1, (tlpa u first k).2.2) := ep
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 y := by rw [hL.rcx, hy]
  obtain ⟨Fl, hFl⟩ := lab_load hm hv2
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * (first + (k + 1))) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, ofNat_toNat_u64,
      hL.rax]
    rw [BitVec.add_comm]; exact tl_add4 (first + k) (by omega)
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g1 : s1.dmem = s.dmem ∧ s1.regs.rcx = s.regs.rcx ∧ s1.regs.rsi = s.regs.rsi ∧
      s1.regs.r8 = s.regs.r8 ∧ s1.regs.rdi = s.regs.rdi ∧ s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g1
  rw [← g1] at hFl hm hab
  rw [← g2] at hrcx
  rw [← g3] at hrsi
  have hC1 := hC.cs g1 e1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC1.regs.lab, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_lab_st hm hab hv2 hX
    (by kaddr; simp only [cellAddr, hC1.regs.lab, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  have hsi32 : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hrsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [tc_st32 _ _ hsi32 (by omega)] at hm1
  obtain ⟨Fp, hFp⟩ := ptn_load hm1 hj
  simp only at hFp
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (first + k)))) =
      BitVec.ofNat 32 u.ptn[first + k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hpt, BitVec.ofInt_natCast]
  have h11 : BitVec.ofNat 32 s1.regs.r11.toNat = BitVec.ofNat 32 P.level := by
    rw [pk_lo32]; exact hC1.regs.level
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hC1.regs.ptn, hrax1, hd4, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h11]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (u.ptn[first + k]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlv]
    simp only [Int.ofNat_le]
  refine pk_ckpt fun s2 hs2 => ?_
  have hrdx : s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (y + 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32, hrcx,
      Track4.Fn.RefineP.pk_sw3264]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    rw [toInt_ofNat64 (show y < 2 ^ 63 by omega), show Int64.toInt 1 = 1 from rfl]; omega
  have e2 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.rdi = s1.regs.rdi ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f2
  rw [← f1] at hm1 hab1
  have hCs := hC1.re (V' := { V with lab := upd V.lab y (x : Int) }) hm1 hab1 e2.rom e2.df e2.rsp
    e2.r15 e2.r12 e2.r11 e2.r9 e2.r13 e2.r14 e2.rbp hC1.at_.fr hrep rfl rfl rfl rfl rfl rfl rfl rfl
  have hK := hL.pk.re (V' := { V with lab := upd V.lab y (x : Int) }) rfl rfl (f4.trans g5) (f5.trans g6)
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f6, hcnd]
  by_cases hp : u.ptn[first + k]! ≤ P.level
  · simp only [decide_eq_true hp, ↓reduceIte]
    have hk1 := hend.1 hp
    have epz : tlpz u first = ((tlpa u first k).1.set! y x, y + 1, (tlpa u first k).2.2) := by
      show tlpa u first (u.cellend[first]! + 1 - first) = _
      rw [← hk1]; exact ep
    refine .done _ (Or.inl ⟨rfl, hk1, _, ⟨?_, ?_, hK, ?_, ?_⟩⟩)
    · exact TLC.wlab (w := u) hCs (by rw [epz])
    · rw [epz]; exact hL.w3
    · rw [epz]; exact hrdx
    · rw [epz, f3, g4]; exact hL.r8
  · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    have hk1 : k + 1 < u.cellend[first]! + 1 - first := by
      have := hL.hk; have := fun h => hp (hend.2 h); omega
    sym =>
    kstep 1
    tactic =>
    refine pk_ckpt fun s3 hs3 => ?_
    have hrcx3 : s3.regs.rcx.toBitVec = BitVec.ofNat 64 (y + 1) := by
      subst hs3; exact tc_sx _ _ hrdx (by omega)
    have e3 : TLS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f3' : s3.dmem = s2.dmem ∧ s3.regs.rax = s2.regs.rax ∧ s3.regs.r8 = s2.regs.r8 ∧
        s3.regs.rdi = s2.regs.rdi ∧ s3.regs.rbx = s2.regs.rbx := by
      subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs3
    obtain ⟨k1, k2, k3, k4, k5⟩ := f3'
    refine .done _ (Or.inr ⟨rfl, _, ⟨?_, ?_, hK.mv k4 k5, ?_, ?_, ?_, hk1⟩⟩)
    · exact TLC.wlab (w := u) (hCs.cs k1 e3) (by simp only [tlpa, partAt]; rw [ep])
    · simp only [tlpa, partAt]; rw [ep]; exact hL.w3
    · rw [k2, f2]; exact hrax1
    · simp only [tlpa, partAt]; rw [ep]; exact hrcx3
    · simp only [tlpa, partAt]; rw [ep, k3, f3, g4]; exact hL.r8
