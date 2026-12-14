import Track4.Sp.Fn.RefineSg.DistCIC

/-!
# `InstSeg`, part D: the second fragment's starts loop (1527-1542)

`ia_1527` (1527-1535): `v2 ≥ v3` (unreached), `rsi = &lab[v2]`, `rdx = &lab[v3]`,
`r10 = CELLSTART`; `ia_1537` (1537-1542): `CELLSTART[lab[k]] = v2`, `k + 1 = v3`? (1536 or 1319).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.IO (rip_addr)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem ia_z64 (a b : BitVec 64) : ((a - b) == BitVec.zero 64) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.zero]
  · have : a - b ≠ 0#64 := fun h' => h (by bv_omega)
    simp only [h, decide_false]
    simpa [BitVec.zero] using this

theorem ia_cmp_eq64 (p : BitVec 64) {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) :
    (((p + BitVec.ofNat 64 (4 * a)) - (p + BitVec.ofNat 64 (4 * b))) == BitVec.zero 64) =
      decide (a = b) := by
  rw [ia_z64]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false_iff_not]
    intro e
    apply h
    have e2 := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e2
    omega

theorem ia_lea_m1 (x : BitVec 64) (n : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (x + BitVec.ofInt 64 (-1 : Int64).toInt))) = BitVec.ofNat 32 (n - 1) := by
  rw [show ((-1 : Int64).toInt) = -1 by decide,
    show BitVec.ofInt 64 (-1) = 18446744073709551615#64 by decide,
    show x + 18446744073709551615#64 = x - 1#64 by bv_omega]
  have hx' := congrArg BitVec.toNat hx
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hx'
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ia_rdx_a (p a rbp : BitVec 64) (v2 v3 : Nat) (h2 : v2 < v3) (h3 : v3 < 2 ^ 30)
    (ha : a.setWidth 32 = BitVec.ofNat 32 (v3 - 1)) (hp : rbp.setWidth 32 = BitVec.ofNat 32 v2) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 v2 + BitVec.setWidth 64 (BitVec.setWidth 32 a -
        BitVec.setWidth 32 rbp)).toInt * ((4 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 4) =
      p + BitVec.ofNat 64 (4 * v3) := by
  have e1 : BitVec.setWidth 64 (BitVec.setWidth 32 a - BitVec.setWidth 32 rbp) =
      BitVec.ofNat 64 (v3 - 1 - v2) := by
    have ha' := congrArg BitVec.toNat ha
    have hp' := congrArg BitVec.toNat hp
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ha' hp'
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e2 : BitVec.ofNat 64 v2 + BitVec.ofNat 64 (v3 - 1 - v2) = BitVec.ofNat 64 (v3 - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e1, e2, lea4_v (by omega), show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 by decide]
  bv_omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 1000000 in
/-- **1530**: `lea -1(%rbx), %eax`. -/
theorem ia_1530 (s : MachineData) (n : Nat) (hr : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable) (fun st => st.pc = refineSgProg.toExecutable.addrOf 1531 ∧
      ∃ v : UInt64, st.data = { s with regs := { s.regs with rax := v } } ∧
        v.toBitVec.setWidth 32 = BitVec.ofNat 32 (n - 1)) ⟨s, refineSgProg.toExecutable.addrOf 1530⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  exact .done _ ⟨rfl, _, rfl, ia_lea_m1 _ n hr hn0 hn⟩

set_option maxHeartbeats 8000000 in
/-- **1527-1535**: the loop's setup. -/
theorem ia_1527 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j)
    (hF : Fixed t P) (hS : DiIP4 t P σ first v2 v3 last V m) (h2 : v2 < v3) (h3 : v3 ≤ last)
    (hl : last ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1536 1555) ∧
        DiI19 t P σ first v2 v3 last V m'.data ∧
        m'.data.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) ∧
        m'.data.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) ∧
        m'.data.regs.r10.toBitVec = P.p1)
      ⟨m, refineSgProg.toExecutable.addrOf 1527⟩ := by
  have hD := hS.dm
  have hg := hS.rg
  have hm := hD.at_.mem
  have hn1 := hF.nm.nlt
  have r1531 := hAd.ripA.r1531
  have hbx := ia_lo32 _ _ hg.rbx
  have hbp := ia_lo32 _ _ hg.rbp
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf == sf.of) = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, hbx, hbp, hg.rbx, hg.rbp]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le, decide_eq_false_iff_not]; omega
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = m.regs ∧ s1.dmem = m.dmem ∧ s1.rom = m.rom ∧ s1.df = m.df ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5⟩ := e1
  rw [← f2] at hm
  sym =>
  kstep 1
  tactic =>
  simp only [f5, hcnd, Bool.false_eq_true, ↓reduceIte]
  refine eventually_trans _ _ _ _ (ia_1530 _ v3 (by rw [f1]; exact hg.rbx) (by omega)
    (by omega)) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc, v, hdat, hv⟩
  obtain rfl : pc2 = _ := hpc
  simp only at hdat
  subst hdat
  obtain ⟨F1, h1⟩ := b_load hm .work1
  rw [nausparse_width] at h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1531]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hr10 : s2.regs.r10.toBitVec = P.p1 := by
    subst hs2
    simp only [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt]
  have hrsi : s2.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, f1, hD.lab,
      hS.rdi, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
  have hrdx : s2.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, f1, hD.lab,
      hg.rdx]
    exact ia_rdx_a _ _ _ v2 v3 h2 (by omega) hv hg.rbp
  have e2 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = m.dmem ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbx = m.regs.rbx ∧ s2.regs.rdi = m.regs.rdi ∧
      s2.regs.rbp = m.regs.rbp ∧ s2.regs.r14 = m.regs.r14 ∧ s2.regs.r13 = m.regs.r13 := by
    subst hs2
    exact ⟨by rw [f1], f4, f3, f2, by rw [f1], by rw [f1], by rw [f1], by rw [f1], by rw [f1],
      by rw [f1], by rw [f1], by rw [f1], by rw [f1]⟩
  clear hs2
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e2
  exact .done _ ⟨rfl, ⟨hD.mv e4 e3 e1 e2 e6 e5 e7 e8, by rw [e11]; exact hg.rbp,
    by rw [e9]; exact hg.rbx, by rw [e12]; exact hg.r14, by rw [e13]; exact hg.r13, hg.s10,
    by rw [e10]; exact hS.rdi⟩, hrsi, hrdx, hr10⟩

set_option maxHeartbeats 8000000 in
/-- **1537-1542**: one turn of the starts loop at `k`. -/
theorem ia_1537 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last k : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hS : DiI19 t P σ first v2 v3 last V m)
    (hrsi : m.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * k))
    (hrdx : m.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3))
    (hr10 : m.regs.r10.toBitVec = P.p1) (hv2k : v2 ≤ k) (hk : k < v3) (h3 : v3 ≤ P.n)
    (hlab : σ.lab[k]! < P.n) (hsz : σ.cellstart.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V', DiI19 t P { σ with cellstart := σ.cellstart.set! σ.lab[k]! v2 }
          first v2 v3 last V' m'.data ∧
        ((m'.pc = refineSgProg.toExecutable.addrOf (min 1536 1555) ∧ k + 1 < v3 ∧
            m'.data.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) ∧
            m'.data.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) ∧
            m'.data.regs.r10.toBitVec = P.p1) ∨
         (m'.pc = refineSgProg.toExecutable.addrOf (min 1319 1555) ∧ k + 1 = v3)))
      ⟨m, refineSgProg.toExecutable.addrOf 1536⟩ := by
  have hD := hS.dm
  have hm := hD.at_.mem
  have hn1 := hF.nm.nlt
  have hkn : k < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hkn
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab k)))) =
      BitVec.ofNat 64 σ.lab[k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hkn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hrsi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = P.pl + BitVec.ofNat 64 (4 * (k + 1)) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hrsi]
    bv_omega
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 σ.lab[k]! := by subst hs1; rfl
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbx = m.regs.rbx ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.rdx = m.regs.rdx ∧ s1.regs.r10 = m.regs.r10 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  have hm1 := hD1.at_.mem
  have hx1 : σ.lab[k]! < P.c1 := by have := hF.c1; omega
  have hv2 : v2 < 2 ^ 31 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm1 hx1).choose_spec ?_
    kaddr
    simp only [cellAddr, e15, hr10, hrax1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 σ.lab[k]!) 4 (v2 : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr
      simp only [cellAddr, e15, hr10, hrax1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · rw [e11]; exact st32_val hv2 _ hS.rbp
  clear hX
  have hD2 := hD1.di_w1st hsz hF.c1 hlab v2 { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (v3 = k + 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, e14, hrdx, hrsi1]
    exact ia_cmp_eq64 _ (by omega) (by omega)
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = s1.regs ∧ s2.dmem = dm2 ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
      s2.status = sf := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨g1, g2, g3, g4, g5⟩ := e2
  have hI : DiI19 t P { σ with cellstart := σ.cellstart.set! σ.lab[k]! v2 } first v2 v3 last
      { V with w1 := upd V.w1 σ.lab[k]! (v2 : Int) } s2 :=
    ⟨hD2.mv g2 g3 (by rw [g1]) g4 (by rw [g1]) (by rw [g1]) (by rw [g1]) (by rw [g1]),
      by rw [g1, e11]; exact hS.rbp, by rw [g1, e9]; exact hS.rbx, by rw [g1, e12]; exact hS.r14,
      by rw [g1, e13]; exact hS.r13, hS.s10, by rw [g1, e10]; exact hS.rdi⟩
  sym =>
  kstep 1
  tactic =>
  simp only [g5, hcnd]
  by_cases hc : v3 = k + 1
  · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨_, hI, Or.inr ⟨rfl, hc.symm⟩⟩
  · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte]
    have hk1 : k + 1 < v3 := Nat.lt_of_le_of_ne hk (fun h => hc h.symm)
    exact .done _ ⟨_, hI, Or.inl ⟨rfl, hk1, by rw [g1]; exact hrsi1,
      by rw [g1, e14]; exact hrdx, by rw [g1, e15]; exact hr10⟩⟩

end

end Track4.Sp.Fn.RefineSg
