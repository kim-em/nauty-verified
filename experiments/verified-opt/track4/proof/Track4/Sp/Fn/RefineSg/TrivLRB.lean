import Track4.Sp.Fn.RefineSg.TrivLRA

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the reverse write-back's body (892-899)

Stated for any `v2`, hits `hit` and labels `lab0` (`TLRG k`): `HITS[h-1-k]` is written to
`CELLSTART` (value `v2`) and to `lab[v2 + k]`.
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

/-- The model state of the write-back after `k` (generic). -/
abbrev tlrg {n : Nat} (u : RefineSt n) (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) : RefineSt n :=
  { u with lab := (revAt v2 hit lab0 u.cellstart k).1,
           cellstart := (revAt v2 hit lab0 u.cellstart k).2.1 }

/-- **892** (generic): `k` touched vertices written back. -/
structure TLRG (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TLC t P L q (tlrg u v2 hit lab0 k) V s
  w3 : TLW3 V.w3 hit
  rdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (hit.size - 1 - k)
  rcx : s.regs.rcx.toBitVec = cellAddr 4 P.pl (v2 + k)
  hk : k < hit.size

/-- The pure side conditions of the write-back. -/
structure TLRP (P : RP) (u : RefineSt P.n) (v2 : Nat) (hit lab0 : Array Nat) : Prop where
  ls : lab0.size = P.n
  lb : ∀ i < P.n, lab0[i]! < P.n
  hb : ∀ i < hit.size, hit[i]! < P.n
  cs : u.cellstart.size = P.n
  vn : v2 + hit.size ≤ P.n

theorem tl_rg_succ {n : Nat} (u : RefineSt n) (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) :
    revAt v2 hit lab0 u.cellstart (k + 1) =
      ((revAt v2 hit lab0 u.cellstart k).1.set! (v2 + k) hit[hit.size - 1 - k]!,
        (revAt v2 hit lab0 u.cellstart k).2.1.set! hit[hit.size - 1 - k]! v2, v2 + k + 1) := by
  rw [revAt_succ]
  simp only [revStep]
  rw [tl_ra_v3]

theorem tl_rg_rep {P : RP} {V : BV} {u : RefineSt P.n} {v2 : Nat} {hit lab0 : Array Nat} {k : Nat}
    (hp : TLRP P u v2 hit lab0) (hk : k < hit.size) (h : Rep P V (tlrg u v2 hit lab0 k)) :
    Rep P { V with w1 := upd V.w1 hit[hit.size - 1 - k]! (v2 : Int),
                   lab := upd V.lab (v2 + k) (hit[hit.size - 1 - k]! : Int) }
      (tlrg u v2 hit lab0 (k + 1)) := by
  obtain ⟨h1, -, h3⟩ := tl_ra_inv v2 hit lab0 u.cellstart hp.ls hp.lb hp.hb hp.cs k
    (Nat.le_of_lt hk) (by have := hp.vn; omega)
  have hx := hp.hb (hit.size - 1 - k) (by omega)
  have r1 := tl_rep_cs h hx h3 v2
  have r2 := tl_rep_lab (V := { V with w1 := upd V.w1 hit[hit.size - 1 - k]! (v2 : Int) }) r1
    (x := v2 + k) (by have := hp.vn; omega) h1 hit[hit.size - 1 - k]!
  refine tl_rep_congr r2 ?_ rfl rfl rfl ?_ rfl
  · show (revAt v2 hit lab0 u.cellstart (k + 1)).1 = _
    rw [tl_rg_succ]
  · show (revAt v2 hit lab0 u.cellstart (k + 1)).2.1 = _
    rw [tl_rg_succ]

theorem tl_cmpm1 (a k : Nat) (hk : k < a) (ha : a < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 (a - 1 - k) - 1#64) - 4294967295#32 == BitVec.zero 32) =
      decide (k + 1 = a) := by
  by_cases h : k + 1 = a
  · rw [decide_eq_true h, show a - 1 - k = 0 by omega]; decide
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    have h1 : 1 ≤ a - 1 - k := by omega
    have h2 : a - 1 - k < 2 ^ 31 := by omega
    generalize a - 1 - k = m at h1 h2
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have hz : (BitVec.zero 32).toNat = 0 := rfl
    omega

theorem tl_subm1 (a k : Nat) (hk : k + 1 < a) :
    BitVec.ofNat 64 (a - 1 - k) - 1#64 = BitVec.ofNat 64 (a - 1 - (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem tl_ca4 (a : BitVec 64) (j : Nat) : cellAddr 4 a j + 4#64 = cellAddr 4 a (j + 1) := by
  simp only [cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **892-899**: one touched vertex written back. -/
theorem tl_892 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hp : TLRP P u v2 hit lab0) (hS : TLRG t P L q u v2 hit lab0 k V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m => ∃ V', V'.fr = V.fr ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r8 = s.regs.r8 ∧ m.data.regs.r10 = s.regs.r10 ∧
      ((m.pc = refineSgProg.toExecutable.addrOf (min 892 1555) ∧ k + 1 < hit.size ∧
          TLRG t P L q u v2 hit lab0 (k + 1) V' m.data) ∨
        (m.pc = refineSgProg.toExecutable.addrOf 900 ∧ k + 1 = hit.size ∧
          TLC t P L q (tlrg u v2 hit lab0 (k + 1)) V' m.data ∧
          m.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2)))
      ⟨s, refineSgProg.toExecutable.addrOf 892⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hk := hS.hk
  have hvn := hp.vn
  have hi3 : hit.size - 1 - k < P.c3 := by have := hF.c3; omega
  have hxn := hp.hb (hit.size - 1 - k) (by omega)
  have hw := hS.w3 (hit.size - 1 - k) (by omega)
  have hrep := tl_rg_rep hp hk hC.rep
  generalize hx : hit[hit.size - 1 - k]! = x at hxn hw hrep
  have hx1 : x < P.c1 := by have := hF.c1; omega
  have hvk : v2 + k < P.n := by omega
  have hv31 : v2 < 2 ^ 31 := by omega
  have hx31 : x < 2 ^ 31 := by omega
  obtain ⟨Fw, hFw⟩ := w3_load hm hi3
  have el := tl_ldsx hw hx31
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr; simp only [cellAddr, hC.r9, hS.rax, RP.p3, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (hit.size - 1 - k) - 1#64 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat_toNat_u64,
      Nat.shiftRight_zero, hS.rax, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    try first | rfl | bv_omega
  have hcx1 : s1.regs.rcx.toBitVec = cellAddr 4 P.pl (v2 + k) + 4#64 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat_toNat_u64,
      Nat.shiftRight_zero, hS.rcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    try first | rfl | bv_omega
  have hdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 x := by subst hs1; rfl
  have g1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = s.dmem ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdx = s.regs.rdx ∧
      s1.regs.r8 = s.regs.r8 ∧ s1.regs.r10 = s.regs.r10 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6⟩ := g2
  rw [← g2] at hm hab
  have hbp1 : s1.regs.rbp.toBitVec = P.p1 := by rw [g1.rbp]; exact hC.rbp
  have hl1 : s1.regs.r15.toBitVec = P.pl := by rw [g1.r15]; exact hC.regs.lab
  have hdx1 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by rw [g4]; exact hS.rdx
  have hdi32 : s1.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hdi1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  obtain ⟨Fs, hFs⟩ := w1_load hm hx1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr; simp only [cellAddr, hbp1, hdi1, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_w1_st hm hab hx1 hX
    (by kaddr; simp only [cellAddr, hbp1, hdi1, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ hdx1 hv31] at hm1
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hvk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [hcx1, cellAddr, show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  obtain ⟨hm2, hab2⟩ := tl_lab_st hm1 hab1 hvk hX
    (by kaddr; simp only [hcx1, cellAddr, show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ hdi32 hx31] at hm2
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (k + 1 = hit.size) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, hax1]
    exact tl_cmpm1 _ _ hk (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have k1 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k2 : s2.dmem = dm2 ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r10 = s1.regs.r10 ∧ s2.regs.rax = s1.regs.rax ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨k2, k3, k4, k5, k6, k7, k8, k9⟩ := k2
  rw [← k2] at hm2 hab2
  have e2 := k1.tr g1
  have hC2 : TLC t P L q (tlrg u v2 hit lab0 (k + 1))
      { V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) } s2 := hC.re hm2 hab2 e2.rom e2.df e2.rsp e2.r15 e2.r12 e2.r11 e2.r9 e2.r13 e2.r14 e2.rbp
    hC.at_.fr hrep rfl rfl rfl rfl rfl rfl rfl rfl
  have hdx2 : s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 := by rw [k4]; exact hdx1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, k9, hz]
  by_cases hc : k + 1 = hit.size
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨{ V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) }, rfl, k3.trans g3, k5.trans g5, k6.trans g6, Or.inr ⟨rfl, hc, hC2, hdx2⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    refine .done _ ⟨{ V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) }, rfl, k3.trans g3, k5.trans g5, k6.trans g6, Or.inl ⟨rfl, by omega,
      ⟨hC2, hS.w3, hdx2, ?_, ?_, by omega⟩⟩⟩
    · rw [k7, hax1]; exact tl_subm1 _ _ (by omega)
    · rw [k8, hcx1]; exact tl_ca4 _ _

end

end Track4.Sp.Fn.RefineSg
