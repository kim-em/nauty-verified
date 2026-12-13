import Track4.Sp.Fn.RefineSg.NtLR2

/-!
# `refine_sg`'s cell loop, `NtRunSeg` part 3: the insertion, case `w3 = w1` (599-613)

`lab[j] = lab[v3]; lab[v3] = lab[v2]; lab[v2] = lj; ++v2; ++v3` (`minStep`'s first case), `++j`,
then its own `ptn[j] > level` test: back to 591 or out (614).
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

theorem nr_minStep_eq1 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (he : hits[st.2.2.2.2[j]!]! = st.1) :
    minStep hits first st j = (st.1, st.2.1 + 1, st.2.2.1, st.2.2.2.1 + 1,
      ((st.2.2.2.2.set! j st.2.2.2.2[st.2.2.2.1]!).set! st.2.2.2.1
        (st.2.2.2.2.set! j st.2.2.2.2[st.2.2.2.1]!)[st.2.1]!).set! st.2.1 st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at he
  simp [minStep, he]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 16000000 in
/-- **599-613**: `w3 = w1`; then `ptn[j] > level`? -/
theorem nr_599 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m) (hj : j < P.n)
    (hv3 : st.2.2.2.1 ≤ j) (hv23 : st.2.1 ≤ st.2.2.2.1) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (he : b.hits[st.2.2.2.2[j]!]! = st.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 591 1555) ∧ P.level < b.ptn[j]! ∧
          NH t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 614 1555) ∧ b.ptn[j]! ≤ P.level ∧
          NlM614 t P T i b first (j + 1) (minStep b.hits first st j) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 599⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv3 hv23 hsz hlt he hJ ⊢
  rw [nr_minStep_eq1 b.hits first (w1, v2, w2, v3, l) j he]
  simp only
  have hC := hJ.cm
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hbp : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 v3 := by
    rw [nr_lo32 _ _ hJ.regs.rbp]; exact pk_sext (x := v3) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hbp]
  sym =>
  kstep 5
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hC.lab,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [nr_lea4 (v := v3) (by omega)]
    try bv_omega
  have hr8 : s1.regs.r8.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hC.lab,
      hJ.regs.r8, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [nr_lea4 (v := v2) (by omega)]
    try bv_omega
  have hr14 : s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.regs.r14,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have hrbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.regs.rbp,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have hrsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (j + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.rsi,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r9 = m.regs.r9 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧ s1.regs.r13 = m.regs.r13 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1 hbp
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  have hC1 := hC.mv e4 e3 e1 e2 e6 e5 e7
  -- 605-606: r10d = lab[v3]; lab[j] = r10d
  have hm1 := hC1.at_.mem
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v3))) = BitVec.ofNat 32 l[v3]! :=
    nr_ld32 _ (by rw [hC.rep.lab _ (by omega), nr_mstate_lab])
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 (show v3 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, e5, hC.lab, e11, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hv3n : l[v3]! < P.n := hlt _ (by omega)
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v3]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e5, hC.lab, e11, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC2 := hC1.labst hsz hj l[v3]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl
  -- 607-609: r10d = l1[v2]; ++rax; l1[v3] = r10d
  have hsz1 : (l.set! j l[v3]!).size = P.n := by simp [hsz]
  have hm2 := hC2.at_.mem
  have hla2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (upd V.lab j (l[v3]! : Int) v2))) =
      BitVec.ofNat 32 (l.set! j l[v3]!)[v2]! :=
    nr_ld32 _ (hC2.rep.lab v2 (by omega))
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla2]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v3 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hv2n : (l.set! j l[v3]!)[v2]! < P.n := set_lt hlt hv3n _ (by omega)
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v3) 4 ((l.set! j l[v3]!)[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hrdx]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC3 := hC2.labst hsz1 (show v3 < P.n by omega) (l.set! j l[v3]!)[v2]!
    { s1 with dmem := dm3 } hX' rfl rfl rfl rfl rfl rfl
  -- 610: l2[v2] = lj (edi)
  have hsz2 : ((l.set! j l[v3]!).set! v3 (l.set! j l[v3]!)[v2]!).size = P.n := by simp [hsz]
  have hm3 := hC3.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    rw [e12]; exact nr_lo64 _ _ (by have := hlt j hj; omega) hJ.rdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm3 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All, hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.pl v2) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hr8]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hC4 := hC3.labst hsz2 (show v2 < P.n by omega) l[j]! { s1 with dmem := dm4 }
    hX' rfl rfl rfl rfl rfl rfl
  -- 611: r8 = v2 + 1
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm4 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r9 = s1.regs.r9 ∧ s2.regs.r11 = s1.regs.r11 ∧
      s2.regs.r14 = s1.regs.r14 ∧ s2.regs.rbp = s1.regs.rbp ∧ s2.regs.rsi = s1.regs.rsi ∧
      s2.regs.r13 = s1.regs.r13 ∧
      s2.regs.rax.toBitVec = BitVec.ofNat 64 (j + 1) ∧
      s2.regs.r8.toBitVec = BitVec.ofNat 64 (v2 + 1) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, e11, hJ.rax]
      try bv_omega
    · rw [nr_lo32 _ _ hr14]; exact pk_sext (x := v2 + 1) (by omega)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hC5 := hC4.mv (m' := s2) f1 f2 f3 f4 f5 f6 f7
  clear hC4 hC3 hC2 hC1 hm1 hm2 hm3 hX' hla hla2 hdi
  -- 612-613: ptn[j] > level?
  have hm5 := hC5.at_.mem
  have hps : b.ptn[j]! < 2147483648 := hC.rep.ptnSmall j hj
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn j))) =
      BitVec.ofNat 32 b.ptn[j]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.ptn _ hj, nr_mstate_ptn, BitVec.ofInt_natCast]
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  have h12 : BitVec.ofNat 32 s2.regs.r12.toNat = BitVec.ofNat 32 P.level :=
    nr_lo64 _ _ (by omega) (by rw [f5, e6]; exact hC.level)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (ptn_load hm5 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, f10, e10, hJ.regs.r11, f15, hd4,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h12]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!(sf.zf) && (sf.sf == sf.of)) = decide (P.level < b.ptn[j]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    rw [cond_g32, toInt_ofNat32 hps, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s3 hs3 => ?_
  have e3 : s3.regs = s2.regs ∧ s3.dmem = s2.dmem ∧ s3.rom = s2.rom ∧ s3.df = s2.df ∧
      s3.status = sf := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨g1, g2, g3, g4, g5⟩ := e3
  have hN := hC5.mv (m' := s3) g2 g3 (by rw [g1]) g4 (by rw [g1]) (by rw [g1]) (by rw [g1])
  have hR : NRegs P i first (w1, v2 + 1, w2, v3 + 1,
      ((l.set! j l[v3]!).set! v3 (l.set! j l[v3]!)[v2]!).set! v2 l[j]!)
      { V with lab := (upd (upd (upd V.lab j (l[v3]! : Int)) v3 ((l.set! j l[v3]!)[v2]! : Int)) v2 (l[j]! : Int)) } s3 :=
    ⟨hJ.regs.s10, hJ.regs.s70, hJ.regs.s28, hJ.regs.s38, hJ.regs.s48, hJ.regs.s78,
      by rw [g1, f8, e8]; exact hJ.regs.rcx, by rw [g1, f9, e9]; exact hJ.regs.r9,
      by rw [g1, f11]; exact hr14, by rw [g1]; exact f16, by rw [g1, f12]; exact hrbp,
      by rw [g1, f10, e10]; exact hJ.regs.r11⟩
  sym =>
  kstep 1
  tactic =>
  by_cases hp : P.level < b.ptn[j]!
  · simp only [g5, hcnd, decide_eq_true hp, ↓reduceIte]
    exact .done _ ⟨_, Or.inl ⟨rfl, hp, ⟨hN, hR, by rw [g1]; exact f15⟩⟩⟩
  · simp only [g5, hcnd, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, Or.inr ⟨rfl, by omega, ⟨hN, hR.s10, hR.s70, hR.s28, hR.s38, hR.s78,
      by rw [g1, f13]; exact hrsi, by rw [g1, f14, e13, Nat.add_sub_cancel]; exact hJ.r13,
      hR.rcx, hR.r14, hR.r8, hR.rbp⟩⟩⟩

end

end Track4.Sp.Fn.RefineSg
