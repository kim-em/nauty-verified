import Track4.Sp.Fn.RefineSg.DistCMinA

/-!
# `CellSeg`: the three-way insertion, cases `w3 < w1` (274-284) and `w3 < w2` (1277-1283)

`mn_274`: `lab[j] = lab[v2]; lab[v2] = lab[first]; lab[first] = lj; v3 = v2 + 1; v2 = first + 1;
w2 = w1; w1 = w3` (`minStep`'s third case). `mn_1277`: `lab[j] = lab[v2]; lab[v2] = lj;
v3 = v2 + 1; w2 = w3` (the fourth). Both to the join 285.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (minStep)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem minStep_eq3 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : hits[st.2.2.2.2[j]!]! < st.1) :
    minStep hits first st j = (hits[st.2.2.2.2[j]!]!, first + 1, st.1, st.2.1 + 1,
      ((st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!).set! st.2.1
        (st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!)[first]!).set! first st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3
  simp [minStep, h1, h2, h3]

theorem minStep_eq4 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ hits[st.2.2.2.2[j]!]! < st.1) (h4 : hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    minStep hits first st j = (st.1, st.2.1, hits[st.2.2.2.2[j]!]!, st.2.1 + 1,
      (st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!).set! st.2.1 st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3 h4
  simp [minStep, h1, h2, h3, h4]

/-- `lea 1(%r), %e` on a register holding a small natural in its low half. -/
theorem lea1_32 (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 r.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (a + 1) := by
  have hrn : r.toBitVec.toNat % 2 ^ 32 = a % 2 ^ 32 := by
    have := congrArg BitVec.toNat hr
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl,
    show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 32 (BitVec.ofNat 64 r.toBitVec.toNat + 0#64 + 1#64)).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `lea 1(%r), %e`, the simplified form. -/
theorem lea1_32' (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (r.toBitVec + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (a + 1) := by
  have hrn : r.toBitVec.toNat % 2 ^ 32 = a % 2 ^ 32 := by
    have := congrArg BitVec.toNat hr
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] using this
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The low half of a 32-bit `mov` from a register. -/
theorem mov32_lo (r : UInt64) (a : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 a) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 r.toNat)) = BitVec.ofNat 32 a := by
  rw [Track4.Fn.RefineP.pk_sw3264]
  show BitVec.ofNat 32 r.toBitVec.toNat = _
  rw [BitVec.ofNat_toNat]; exact hr

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1277-1283**: `w3 < w2` (and not the other cases). -/
theorem mn_1277 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m) (hj : j < P.n)
    (hv2 : st.2.1 ≤ j) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (hw : s.hits[st.2.2.2.2[j]!]! ≤ P.n)
    (h1 : s.hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : s.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ s.hits[st.2.2.2.2[j]!]! < st.1) (h4 : s.hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 285 1555) ∧ ∃ V',
        MS t P s first j (minStep s.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1277⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv2 hsz hlt hw h1 h2 h3 h4 hJ ⊢
  rw [minStep_eq4 s.hits first (w1, v2, w2, v3, l) j h1 h2 h3 h4]
  simp only
  have hD := hJ.dm
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hr9 : s1.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hJ.rdx,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [lea4_v (v := v2) (by omega)]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.r10 = m.regs.r10 ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.r14 = m.regs.r14 ∧ s1.regs.rbp = m.regs.rbp ∧ s1.regs.rdx = m.regs.rdx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  have hm1 := hD1.at_.mem
  have hv2n : l[v2]! < P.n := hlt _ (by omega)
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2))) = BitVec.ofNat 32 l[v2]! :=
    ld32_val _ (by rw [hD.rep.lab _ (by omega), mstate_lab])
  -- 1278-1279: ebx = lab[v2]; lab[j] = ebx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr9]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, e6, hD.lab, e12, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e6, hD.lab, e12, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hD2 := hD1.labst hsz hj l[v2]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  have hsz1 : (l.set! j l[v2]!).size = P.n := by simp [hsz]
  have hm2 := hD2.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    show BitVec.ofNat 32 s1.regs.rdi.toBitVec.toNat = _
    rw [e13, (show m.regs.rdi.toBitVec = BitVec.ofNat 64 l[j]! from hJ.rdi), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hlt j hj; omega)]
  have hb : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 s1.regs.rbp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (v2 + 1) :=
    lea1_32 _ _ (by rw [e15]; exact hJ.regs.rbp)
  -- 1280-1281: ebx = v2 + 1; lab[v2] = lj
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr9]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v2) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hr9]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hD3 := hD2.labst hsz1 (show v2 < P.n by omega) l[j]! { s1 with dmem := dm3 }
    hX' rfl rfl rfl rfl rfl rfl rfl
  -- 1282-1283: r9d = w3; to 285
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm3 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.r11 = s1.regs.r11 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.r14 = s1.regs.r14 ∧
      s2.regs.rbp = s1.regs.rbp ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n s.hits[l[j]!]!) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [Track4.Fn.RefineP.pk_sw3264]
      first | exact hb | exact lea1_32' _ _ (by rw [e15]; exact hJ.regs.rbp)
    · rw [cw_of_le hw]
      exact mov32_lo _ _ (by rw [e10]; exact hJ.r10)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hD4 := hD3.mv f1 f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, ⟨hD4, ⟨?_, ?_, f16, f15, ?_, hJ.regs.s28, hJ.regs.s38, hJ.regs.s40⟩,
    ?_, ?_, ?_, hJ.s10⟩⟩
  · rw [f9, e9]; exact hJ.regs.rsi
  · rw [f13, e15]; exact hJ.regs.rbp
  · rw [f10, e11]; exact hJ.regs.r11
  · rw [f11, e12]; exact hJ.rax
  · rw [f14, e16]; exact hJ.rdx
  · rw [f12, e14]; exact hJ.r14

set_option maxHeartbeats 8000000 in
/-- **274-284**: `w3 < w1` (and not equal to `w1` or `w2`). -/
theorem mn_274 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m) (hj : j < P.n)
    (hv2 : st.2.1 ≤ j) (hfj : first < j) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (hw1 : st.1 ≤ P.n)
    (h1 : s.hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : s.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : s.hits[st.2.2.2.2[j]!]! < st.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 285 1555) ∧ ∃ V',
        MS t P s first j (minStep s.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 274⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv2 hsz hlt hw1 h1 h2 h3 hJ ⊢
  rw [minStep_eq3 s.hits first (w1, v2, w2, v3, l) j h1 h2 h3]
  simp only
  have hD := hJ.dm
  have hn1 := hF.nm.nlt
  have hrsp := hD.at_.mach.rsp
  have hm := hD.at_.mem
  have hbp : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 m.regs.rbp.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (v2 + 1) :=
    lea1_32 _ _ hJ.regs.rbp
  have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) = BitVec.ofNat 32 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hJ.regs.s28
  obtain ⟨F28, hF28⟩ := fr_load4 hm .s28 rfl
  -- 274-276: rdx = &lab[v2]; ebx = v2 + 1; ebp = first + 1
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF28 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h28]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hJ.rdx,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [lea4_v (v := v2) (by omega)]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.r10 = m.regs.r10 ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) ∧
      s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (first + 1) := by
    subst hs1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [Track4.Fn.RefineP.pk_sw3264]; exact hbp
    · simp only [Track4.Fn.RefineP.pk_sw3264]
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  have hm1 := hD1.at_.mem
  have hv2n : l[v2]! < P.n := hlt _ (by omega)
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2))) = BitVec.ofNat 32 l[v2]! :=
    ld32_val _ (by rw [hD.rep.lab _ (by omega), mstate_lab])
  -- 277-278: r9d = lab[v2]; lab[j] = r9d
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, e6, hD.lab, e12, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e6, hD.lab, e12, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hD2 := hD1.labst hsz hj l[v2]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  have hsz1 : (l.set! j l[v2]!).size = P.n := by simp [hsz]
  have hm2 := hD2.at_.mem
  have hfn : first < P.n := by omega
  have hl1 : (l.set! j l[v2]!)[first]! < P.n := set_lt hlt hv2n _ hfn
  have hla2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (upd V.lab j (l[v2]! : Int) first))) =
      BitVec.ofNat 32 (l.set! j l[v2]!)[first]! :=
    ld32_val _ (hD2.rep.lab first hfn)
  -- 279-280: r9d = l1[first]; l1[v2] = r9d
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 hfn).choose_spec ?_
    kaddr
    simp only [cellAddr, e11, hJ.regs.r11]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v2) 4 ((l.set! j l[v2]!)[first]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hrdx]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hD3 := hD2.labst hsz1 (show v2 < P.n by omega) (l.set! j l[v2]!)[first]!
    { s1 with dmem := dm3 } hX' rfl rfl rfl rfl rfl rfl rfl
  have hsz2 : ((l.set! j l[v2]!).set! v2 (l.set! j l[v2]!)[first]!).size = P.n := by simp [hsz]
  have hm3 := hD3.at_.mem
  obtain ⟨F38, hF38⟩ := fr_load hm3 .s38
  have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) =
      BitVec.ofNat 64 (first + 1) := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hJ.regs.s38
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    show BitVec.ofNat 32 s1.regs.rdi.toBitVec.toNat = _
    rw [e13, (show m.regs.rdi.toBitVec = BitVec.ofNat 64 l[j]! from hJ.rdi), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hlt j hj; omega)]
  -- 281-284: rdx = first + 1; r9d = w1; esi = w3; lab[first] = lj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF38 ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h38]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm3 hfn).choose_spec ?_
    kaddr
    simp only [cellAddr, e11, hJ.regs.r11]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.pl first) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, e11, hJ.regs.r11]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hD4 := hD3.labst hsz2 hfn l[j]! { s1 with dmem := dm4 } hX' rfl rfl rfl rfl rfl rfl rfl
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm4 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r11 = s1.regs.r11 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.r14 = s1.regs.r14 ∧
      s2.regs.rbp = s1.regs.rbp ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.rdx.toBitVec = BitVec.ofNat 64 (first + 1) ∧
      s2.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 s.hits[l[j]!]! ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n w1) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [ofNat_toNat_bv]
    · exact mov32_lo _ _ (by rw [e10]; exact hJ.r10)
    · rw [cw_of_le hw1]
      exact mov32_lo _ _ (by rw [e9]; exact hJ.regs.rsi)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hD5 := hD4.mv f1 f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, ⟨hD5, ⟨f15, ?_, f16, ?_, ?_, hJ.regs.s28, hJ.regs.s38, hJ.regs.s40⟩,
    ?_, f14, ?_, hJ.s10⟩⟩
  · rw [f12]; exact e16
  · rw [f13]; exact e15
  · rw [f9, e11]; exact hJ.regs.r11
  · rw [f10, e12]; exact hJ.rax
  · rw [f11, e14]; exact hJ.r14

end

end Track4.Sp.Fn.RefineSg
