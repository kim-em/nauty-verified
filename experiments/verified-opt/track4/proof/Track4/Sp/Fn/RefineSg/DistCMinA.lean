import Track4.Sp.Fn.RefineSg.DistCMin

/-!
# `CellSeg`: the three-way insertion, case `w3 = w1` (299-310)

`lab[j] = lab[v3]; lab[v3] = lab[v2]; lab[v2] = lj; ++v2; ++v3` (`minStep`'s first case), to the
join 285.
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

/-- The 4-byte value a 32-bit register holding a small natural stores. -/
theorem st32_val {x : Nat} (hx : x < 2 ^ 31) (r : UInt64)
    (h : r.toBitVec.setWidth 32 = BitVec.ofNat 32 x) :
    (BitVec.ofNat 32 r.toNat).toInt = (x : Int) := by
  show (BitVec.ofNat 32 r.toBitVec.toNat).toInt = _
  rw [BitVec.ofNat_toNat, h, toInt_ofNat32 hx]

/-- A loaded `lab` entry, as a register's low half. -/
theorem ld32_val {x : Nat} (v : Int) (hv : v = (x : Int)) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v)) = BitVec.ofNat 32 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hv, BitVec.ofInt_natCast]

/-- The scaled index of a `lea (%r12,%r,4)`. -/
theorem lea4_v {v : Nat} (hv : v < 2 ^ 62) :
    BitVec.ofInt 64 ((BitVec.ofNat 64 v).toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * v) := by
  rw [toInt_ofNat64 (by omega)]
  have e : ((v : Int) * ((4 : Nat) : Int)) = ((4 * v : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast]

theorem minStep_eq1 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (he : hits[st.2.2.2.2[j]!]! = st.1) :
    minStep hits first st j = (st.1, st.2.1 + 1, st.2.2.1, st.2.2.2.1 + 1,
      ((st.2.2.2.2.set! j st.2.2.2.2[st.2.2.2.1]!).set! st.2.2.2.1
        (st.2.2.2.2.set! j st.2.2.2.2[st.2.2.2.1]!)[st.2.1]!).set! st.2.1 st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at he
  simp [minStep, he]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **299-310**: `w3 = w1`. -/
theorem mn_299 (t : MachineData) (P : RP) (s : RefineSt P.n) (first j : Nat) (st : MinSt)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hJ : MJ t P s first j st V m) (hj : j < P.n)
    (hv3 : st.2.2.2.1 ≤ j) (hv23 : st.2.1 ≤ st.2.2.2.1) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (he : s.hits[st.2.2.2.2[j]!]! = st.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 285 1555) ∧ ∃ V',
        MS t P s first j (minStep s.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 299⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv3 hv23 hsz hlt he hJ ⊢
  rw [minStep_eq1 s.hits first (w1, v2, w2, v3, l) j he]
  simp only
  have hD := hJ.dm
  have hn1 := hF.nm.nlt
  have hrsp := hD.at_.mach.rsp
  sym =>
  kstep 5
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hJ.rdx,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [lea4_v (v := v2) (by omega)]
    try bv_omega
  have hr10 : s1.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs1
    have hbx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toNat) = BitVec.ofNat 64 v3 := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbx.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hJ.regs.rbx]; exact pk_sext (x := v3) (by omega)
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hD.lab, hbx,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [lea4_v (v := v3) (by omega)]
    try bv_omega
  have hrbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.regs.rbp,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have hrbx : s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.regs.rbx,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧ s1.regs.r9 = m.regs.r9 ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧
      s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := e1
  have hD1 := hD.mv e4 e3 e1 e2 e6 e5 e7 e8
  -- 304-305: r13d = lab[v3]; lab[j] = r13d
  have hm1 := hD1.at_.mem
  obtain ⟨Fa, hFa⟩ := lab_load hm1 (show v3 < P.n by omega)
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v3))) = BitVec.ofNat 32 l[v3]! :=
    ld32_val _ (by rw [hD.rep.lab _ (by omega), mstate_lab])
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFa ?_
    kaddr
    simp only [cellAddr, hr10]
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
  have hv3n : l[v3]! < P.n := hlt _ (by omega)
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v3]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e6, hD.lab, e12, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hD2 := hD1.labst hsz hj l[v3]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl rfl
  -- 306-307: r13d = l1[v2]; l1[v3] = r13d
  have hsz1 : (l.set! j l[v3]!).size = P.n := by simp [hsz]
  have hm2 := hD2.at_.mem
  have hla2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (upd V.lab j (l[v3]! : Int) v2))) =
      BitVec.ofNat 32 (l.set! j l[v3]!)[v2]! :=
    ld32_val _ (hD2.rep.lab v2 (by omega))
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v3 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr10]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hv2n : (l.set! j l[v3]!)[v2]! < P.n := set_lt hlt hv3n _ (by omega)
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v3) 4 ((l.set! j l[v3]!)[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hr10]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hD3 := hD2.labst hsz1 (show v3 < P.n by omega) (l.set! j l[v3]!)[v2]! { s1 with dmem := dm3 }
    hX' rfl rfl rfl rfl rfl rfl rfl
  -- 308: l2[v2] = lj (edi)
  have hsz2 : ((l.set! j l[v3]!).set! v3 (l.set! j l[v3]!)[v2]!).size = P.n := by simp [hsz]
  have hm3 := hD3.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    show BitVec.ofNat 32 s1.regs.rdi.toBitVec.toNat = _
    rw [e13, (show m.regs.rdi.toBitVec = BitVec.ofNat 64 l[j]! from hJ.rdi), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hlt j hj; omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm3 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.pl v2) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hrdx]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hD4 := hD3.labst hsz2 (show v2 < P.n by omega) l[j]! { s1 with dmem := dm4 }
    hX' rfl rfl rfl rfl rfl rfl rfl
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm4 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.r9 = s1.regs.r9 ∧
      s2.regs.r11 = s1.regs.r11 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r14 = s1.regs.r14 ∧
      s2.regs.rbp = s1.regs.rbp ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 + 1) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have : BitVec.ofNat 32 s1.regs.rbp.toNat = BitVec.ofNat 32 (v2 + 1) := by
      show BitVec.ofNat 32 s1.regs.rbp.toBitVec.toNat = _
      rw [BitVec.ofNat_toNat]; exact hrbp
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, ofNat_toNat_u64,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, hrbp, this]
    exact pk_sext (x := v2 + 1) (by omega)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hD5 := hD4.mv f1 f2 f3 f4 f5 f6 f7 f8
  refine .done _ ⟨rfl, _, ⟨hD5, ⟨?_, ?_, ?_, ?_, ?_, hJ.regs.s28, hJ.regs.s38, hJ.regs.s40⟩,
    ?_, f16, ?_, hJ.s10⟩⟩
  · rw [f9, e9]; exact hJ.regs.rsi
  · rw [f14]; exact hrbp
  · rw [f10, e10]; exact hJ.regs.r9
  · rw [f15]; exact hrbx
  · rw [f11, e11]; exact hJ.regs.r11
  · rw [f12, e12]; exact hJ.rax
  · rw [f13, e14]; exact hJ.r14

end

end Track4.Sp.Fn.RefineSg
