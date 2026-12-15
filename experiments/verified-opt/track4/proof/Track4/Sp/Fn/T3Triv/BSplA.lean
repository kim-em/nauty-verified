import Track4.Sp.Fn.T3Triv.BPartA

/-!
# TPMC half B: the split, the reverse write-back's body (145-151)

`TPR k` (at `.Ltp_r` 145 / `.Ltp_rr` 217): `k` touched vertices written back (gcc's `tlrg`),
`rcx = v2`, `rax = v2 + k`, `r8 = |hits| - k`. `bq_145`: one step of the loop at 145
(`CELLSTART[x] := v2`, `lab[v2 + k] := x`, `x = HITS[|hits| - 1 - k]`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Trivial (revStep)

set_option maxRecDepth 100000

/-- **145 / 217** (generic): `k` touched vertices written back. -/
structure TPR (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (u : RefineSt P.n)
    (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st L (tlrg u v2 hit lab0 k) V s
  w3 : TLW3 V.w3 hit
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v2
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + k)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (hit.size - k)
  hk : k < hit.size

/-- A start already `v2` stays `v2` along the write-back. -/
theorem bq_ra_cs (v2 : Nat) (hit lab starts : Array Nat) (y : Nat) (hy : starts[y]! = v2) :
    ∀ k, (revAt v2 hit lab starts k).2.1[y]! = v2
  | 0 => hy
  | k + 1 => by
    rw [revAt_succ]
    simp only [revStep]
    exact bp_set_n (bq_ra_cs v2 hit lab starts y hy k)

theorem bq_ofNat_sub1 (a k : Nat) (hk : k + 1 < a) :
    BitVec.ofNat 64 (a - k) - 1#64 = BitVec.ofNat 64 (a - (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem bq_sw32 (r : BitVec 64) (x : Nat) (h : r = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    r.setWidth 32 = BitVec.ofNat 32 x := by
  subst h; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem bq_add1 (v k : Nat) :
    BitVec.ofNat 64 (v + k) + 1#64 = BitVec.ofNat 64 (v + (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem bq_z1 (a k : Nat) (hk : k < a) (ha : a < 2 ^ 63) :
    (BitVec.ofNat 64 (a - k) - 1#64 == BitVec.zero 64) = decide (k + 1 = a) := by
  by_cases h : k + 1 = a
  · rw [decide_eq_true h, show a - k = 1 by omega]; decide
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    have hz : (BitVec.zero 64).toNat = 0 := rfl
    omega

end Track4.Sp.Fn.T3Triv

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- **145-151**: one touched vertex written back (`CELLSTART` and `lab`). -/
theorem bq_145 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (u : RefineSt P.n) (v2 : Nat) (hit lab0 : Array Nat) (k : Nat) (V : BV)
    (s : MachineData) (hF : Fixed t P) (hp : TLRP P u v2 hit lab0)
    (hS : TPR t P st L u v2 hit lab0 k V s) :
    Eventually (step1 tpProg.toExecutable) (fun m => ∃ V', V'.fr = V.fr ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.rdi = s.regs.rdi ∧
      m.data.regs.r10 = s.regs.r10 ∧
      ((m.pc = tA 145 ∧ k + 1 < hit.size ∧ TPR t P st L u v2 hit lab0 (k + 1) V' m.data) ∨
        (m.pc = tA 152 ∧ k + 1 = hit.size ∧
          TPC t P st L (tlrg u v2 hit lab0 (k + 1)) V' m.data ∧
          m.data.regs.rcx.toBitVec = BitVec.ofNat 64 v2 ∧
          m.data.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + hit.size))))
      ⟨s, tA 145⟩ := by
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
  have hr8 := hS.r8
  have hrax := hS.rax
  have hrcx := hS.rcx
  obtain ⟨Fw, hFw⟩ := w3_load hm hi3
  have el := tl_ldsx hw hx31
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, hC.r9, hr8, RP.p3, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
  refine pk_ckpt fun s1 hs1 => ?_
  have hdx1 : s1.regs.rdx.toBitVec = BitVec.ofNat 64 x := by subst hs1; rfl
  have g1 : BS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = s.dmem ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdi = s.regs.rdi ∧
      s1.regs.r8 = s.regs.r8 ∧ s1.regs.r10 = s.regs.r10 ∧ s1.regs.rax = s.regs.rax ∧
      s1.regs.rcx = s.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6, g7, g8⟩ := g2
  rw [← g2] at hm hab
  have hbp1 : s1.regs.rbp.toBitVec = P.p1 := by rw [g1.rbp]; exact hC.rbp
  have hl1 : s1.regs.r15.toBitVec = P.pl := by rw [g1.r15]; exact hC.regs.lab
  have hcx1 : s1.regs.rcx.toBitVec = BitVec.ofNat 64 v2 := by rw [g8]; exact hrcx
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + k) := by rw [g7]; exact hrax
  have hcx32 : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 v2 :=
    bq_sw32 _ _ hcx1 (by omega)
  have hdx32 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 x :=
    bq_sw32 _ _ hdx1 (by omega)
  obtain ⟨Fs, hFs⟩ := w1_load hm hx1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr; simp only [cellAddr, hbp1, hdx1, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_w1_st hm hab hx1 hX
    (by kaddr; simp only [cellAddr, hbp1, hdx1, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ hcx32 hv31] at hm1
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hvk
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hl1, hax1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  obtain ⟨hm2, hab2⟩ := tl_lab_st hm1 hab1 hvk hX
    (by kaddr; simp only [cellAddr, hl1, hax1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ hdx32 hx31] at hm2
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (k + 1 = hit.size) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64, g5, hr8]
    exact bq_z1 _ _ hk (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have k1 : BS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + k) + 1#64 := by
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat_toNat_u64,
      Nat.shiftRight_zero, hax1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    try first | rfl | bv_omega
  have h8x2 : s2.regs.r8.toBitVec = BitVec.ofNat 64 (hit.size - k) - 1#64 := by
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, ofNat_toNat_u64,
      Nat.shiftRight_zero, g5, hr8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    try first | rfl | bv_omega
  have k2 : s2.dmem = dm2 ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdi = s1.regs.rdi ∧
      s2.regs.r10 = s1.regs.r10 ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨k2, k3, k4, k5, k6, k9⟩ := k2
  rw [← k2] at hm2 hab2
  have e2 := k1.tr g1
  have hC2 : TPC t P st L (tlrg u v2 hit lab0 (k + 1))
      { V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) } s2 :=
    hC.re hm2 hab2 e2 hC.at_.fr hrep rfl rfl rfl rfl rfl
  have hcx2 : s2.regs.rcx.toBitVec = BitVec.ofNat 64 v2 := by rw [k6]; exact hcx1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, k9, hz]
  by_cases hc : k + 1 = hit.size
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨{ V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) },
      rfl, k3.trans g3, k4.trans g4, k5.trans g6, Or.inr ⟨rfl, hc, hC2, hcx2,
        by rw [hax2, bq_add1, hc]⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨{ V with w1 := upd V.w1 x (v2 : Int), lab := upd V.lab (v2 + k) (x : Int) },
      rfl, k3.trans g3, k4.trans g4, k5.trans g6, Or.inl ⟨rfl, by omega,
      ⟨hC2, hS.w3, hcx2, by rw [hax2, bq_add1], by rw [h8x2, bq_ofNat_sub1 _ _ (by omega)],
        by omega⟩⟩⟩

end Track4.Sp.Fn.T3Triv
