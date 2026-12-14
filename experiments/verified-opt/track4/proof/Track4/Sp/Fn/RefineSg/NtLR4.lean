import Track4.Sp.Fn.RefineSg.NtLR2

/-!
# `refine_sg`'s cell loop, `NtRunSeg` part 4: the insertion's other cases (717-723, 574-585,
729-734)

`nr_717`: `w3 = w2` (`lab[j] = lab[v3]; lab[v3] = lj; ++v3`). `nr_574`: `w3 < w1` (the first
run moves: `lab[j] = lab[v2]; lab[v2] = lab[first]; lab[first] = lj`, `v3 = v2 + 1`,
`v2 = first + 1`, `w2 = w1`, `w1 = w3`). `nr_729`: `w3 < w2` (`lab[j] = lab[v2]; lab[v2] = lj`,
`v3 = v2 + 1`, `w2 = w3`). All to the join 586.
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

theorem nr_minStep_eq2 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! = st.2.2.1) :
    minStep hits first st j = (st.1, st.2.1, st.2.2.1, st.2.2.2.1 + 1,
      (st.2.2.2.2.set! j st.2.2.2.2[st.2.2.2.1]!).set! st.2.2.2.1 st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2
  have h3 : w2 ≠ w1 := fun h => h1 (h2.trans h)
  simp [minStep, h1, h2, h3]

theorem nr_minStep_eq3 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : hits[st.2.2.2.2[j]!]! < st.1) :
    minStep hits first st j = (hits[st.2.2.2.2[j]!]!, first + 1, st.1, st.2.1 + 1,
      ((st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!).set! st.2.1
        (st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!)[first]!).set! first st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3
  simp [minStep, h1, h2, h3]

theorem nr_minStep_eq4 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ hits[st.2.2.2.2[j]!]! < st.1) (h4 : hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    minStep hits first st j = (st.1, st.2.1, hits[st.2.2.2.2[j]!]!, st.2.1 + 1,
      (st.2.2.2.2.set! j st.2.2.2.2[st.2.1]!).set! st.2.1 st.2.2.2.2[j]!) := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3 h4
  simp [minStep, h1, h2, h3, h4]

theorem nr_minStep_eq5 (hits : Array Nat) (first : Nat) (st : MinSt) (j : Nat)
    (h1 : hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ hits[st.2.2.2.2[j]!]! < st.1) (h4 : ¬ hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    minStep hits first st j = st := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at h1 h2 h3 h4
  simp [minStep, h1, h2, h3, h4]

theorem nr_zx32 {w : Nat} (hw : w < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 w) = BitVec.ofNat 64 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **717-724**: `w3 = w2`. -/
theorem nr_717 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m) (hj : j < P.n)
    (hv3 : st.2.2.2.1 ≤ j) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (h1 : b.hits[st.2.2.2.2[j]!]! ≠ st.1)
    (h2 : b.hits[st.2.2.2.2[j]!]! = st.2.2.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 586 1555) ∧ ∃ V',
        NS t P T i b first j (minStep b.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 717⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv3 hsz hlt h1 h2 hJ ⊢
  rw [nr_minStep_eq2 b.hits first (w1, v2, w2, v3, l) j h1 h2]
  simp only
  have hC := hJ.cm
  have hn1 := hF.nm.nlt
  have hbp : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rbp.toNat) = BitVec.ofNat 64 v3 := by
    rw [nr_lo32 _ _ hJ.regs.rbp]; exact pk_sext (x := v3) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hbp]
  sym =>
  kstep 2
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
  have hrbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v3 + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hJ.regs.rbp,
      Track4.Fn.RefineP.pk_sw3264]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r9 = m.regs.r9 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.r14 = m.regs.r14 ∧ s1.regs.r8 = m.regs.r8 ∧ s1.regs.rsi = m.regs.rsi := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1 hbp
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  have hC1 := hC.mv e4 e3 e1 e2 e6 e5 e7
  have hm1 := hC1.at_.mem
  have hv3n : l[v3]! < P.n := hlt _ (by omega)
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
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v3]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e5, hC.lab, e11, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC2 := hC1.labst hsz hj l[v3]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl
  have hsz1 : (l.set! j l[v3]!).size = P.n := by simp [hsz]
  have hm2 := hC2.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    rw [e12]; exact nr_lo64 _ _ (by have := hlt j hj; omega) hJ.rdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v3 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hrdx]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All, hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v3) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hrdx]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hC3 := hC2.labst hsz1 (show v3 < P.n by omega) l[j]! { s1 with dmem := dm3 }
    hX' rfl rfl rfl rfl rfl rfl
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm3 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r9 = s1.regs.r9 ∧ s2.regs.r14 = s1.regs.r14 ∧
      s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rbp = s1.regs.rbp ∧ s2.regs.r11 = s1.regs.r11 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.r13 = s1.regs.r13 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hC4 := hC3.mv (m' := s2) f1 f2 f3 f4 f5 f6 f7
  refine .done _ ⟨rfl, _, ⟨hC4, ⟨hJ.regs.s10, hJ.regs.s70, hJ.regs.s28, hJ.regs.s38, hJ.regs.s48,
    hJ.regs.s78, by rw [f8, e8]; exact hJ.regs.rcx, by rw [f9, e9]; exact hJ.regs.r9,
    by rw [f10, e14]; exact hJ.regs.r14, by rw [f11, e15]; exact hJ.regs.r8, by rw [f12]; exact hrbp,
    by rw [f13, e10]; exact hJ.regs.r11⟩,
    by rw [f14, e11]; exact hJ.rax, by rw [f15, e16]; exact hJ.rsi, by rw [f16, e13]; exact hJ.r13⟩⟩

set_option maxHeartbeats 8000000 in
/-- **729-735**: `w3 < w2` (and not the other cases). -/
theorem nr_729 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m) (hj : j < P.n)
    (hv2 : st.2.1 ≤ j) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n)
    (h1 : b.hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : b.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : ¬ b.hits[st.2.2.2.2[j]!]! < st.1) (h4 : b.hits[st.2.2.2.2[j]!]! < st.2.2.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 586 1555) ∧ ∃ V',
        NS t P T i b first j (minStep b.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 729⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv2 hsz hlt hw h1 h2 h3 h4 hJ ⊢
  rw [nr_minStep_eq4 b.hits first (w1, v2, w2, v3, l) j h1 h2 h3 h4]
  simp only
  have hC := hJ.cm
  have hn1 := hF.nm.nlt
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hr9 : s1.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hC.lab,
      hJ.regs.r8, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [nr_lea4 (v := v2) (by omega)]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.r14 = m.regs.r14 ∧ s1.regs.r8 = m.regs.r8 ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rdx = m.regs.rdx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  have hC1 := hC.mv e4 e3 e1 e2 e6 e5 e7
  have hm1 := hC1.at_.mem
  have hv2n : l[v2]! < P.n := hlt _ (by omega)
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2))) = BitVec.ofNat 32 l[v2]! :=
    nr_ld32 _ (by rw [hC.rep.lab _ (by omega), nr_mstate_lab])
  -- 730-731: ebp = lab[v2]; lab[j] = ebp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr9]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, e5, hC.lab, e10, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e5, hC.lab, e10, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC2 := hC1.labst hsz hj l[v2]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl
  have hsz1 : (l.set! j l[v2]!).size = P.n := by simp [hsz]
  have hm2 := hC2.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    rw [e11]; exact nr_lo64 _ _ (by have := hlt j hj; omega) hJ.rdi
  -- 732-733: ebp = v2 + 1; lab[v2] = lj
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr9]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All, hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v2) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hr9]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hC3 := hC2.labst hsz1 (show v2 < P.n by omega) l[j]! { s1 with dmem := dm3 }
    hX' rfl rfl rfl rfl rfl rfl
  -- 734-735: r9d = w3; to 586
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm3 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.r11 = s1.regs.r11 ∧
      s2.regs.rax = s1.regs.rax ∧ s2.regs.r13 = s1.regs.r13 ∧
      s2.regs.r14 = s1.regs.r14 ∧ s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rsi = s1.regs.rsi ∧
      s2.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n b.hits[l[j]!]!) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [Track4.Fn.RefineP.pk_sw3264]
      first
        | exact nr_lea1 _ _ (by rw [e13]; exact hJ.regs.r14)
        | exact nr_lea1' _ _ (by rw [e13]; exact hJ.regs.r14)
    · rw [cw_of_le hw]
      exact nr_mov32 _ _ (by rw [e16]; exact hJ.rdx)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hC4 := hC3.mv (m' := s2) f1 f2 f3 f4 f5 f6 f7
  refine .done _ ⟨rfl, _, ⟨hC4, ⟨hJ.regs.s10, hJ.regs.s70, hJ.regs.s28, hJ.regs.s38, hJ.regs.s48,
    hJ.regs.s78, by rw [f8, e8]; exact hJ.regs.rcx, f16,
    by rw [f12, e13]; exact hJ.regs.r14, by rw [f13, e14]; exact hJ.regs.r8, f15,
    by rw [f9, e9]; exact hJ.regs.r11⟩,
    by rw [f10, e10]; exact hJ.rax, by rw [f14, e15]; exact hJ.rsi, by rw [f11, e12]; exact hJ.r13⟩⟩

set_option maxHeartbeats 12000000 in
/-- **574-585**: `w3 < w1` (and not equal to `w1` or `w2`). -/
theorem nr_574 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first j : Nat) (st : MinSt) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : NJ t P T i b first j st V m) (hj : j < P.n)
    (hv2 : st.2.1 ≤ j) (hfj : first < j) (hsz : st.2.2.2.2.size = P.n)
    (hlt : ∀ q < P.n, st.2.2.2.2[q]! < P.n) (hw : b.hits[st.2.2.2.2[j]!]! ≤ P.n)
    (hw1 : st.1 ≤ P.n)
    (h1 : b.hits[st.2.2.2.2[j]!]! ≠ st.1) (h2 : b.hits[st.2.2.2.2[j]!]! ≠ st.2.2.1)
    (h3 : b.hits[st.2.2.2.2[j]!]! < st.1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 586 1555) ∧ ∃ V',
        NS t P T i b first j (minStep b.hits first st j) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 574⟩ := by
  obtain ⟨w1, v2, w2, v3, l⟩ := st
  simp only at hv2 hsz hlt hw hw1 h1 h2 h3 hJ ⊢
  rw [nr_minStep_eq3 b.hits first (w1, v2, w2, v3, l) j h1 h2 h3]
  simp only
  have hC := hJ.cm
  have hn1 := hF.nm.nlt
  have hrsp := hC.at_.mach.rsp
  have hm := hC.at_.mem
  have hcx2 : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 w1 :=
    (pk_lo32 _).symm.trans (nr_lo64 _ _ (by omega) hJ.regs.rcx)
  have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) =
      P.pl + BitVec.ofNat 64 (4 * first) := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hJ.regs.s38
  have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) =
      BitVec.ofNat 32 (first + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hJ.regs.s28
  have h48 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s48.width (V.fr .s48))) =
      BitVec.ofNat 64 (first + 1) := by
    rw [show RSF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hJ.regs.s48
  -- 574-577: r8 = &lab[v2]; r10 = &lab[first]; ebp = v2 + 1; r14d = first + 1
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s38).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h38]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s28 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h28]
  refine pk_ckpt fun s1 hs1 => ?_
  have hr8 : s1.regs.r8.toBitVec = P.pl + BitVec.ofNat 64 (4 * v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hC.lab,
      hJ.regs.r8, show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try rw [nr_lea4 (v := v2) (by omega)]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.rdi = m.regs.rdi ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.rsi = m.regs.rsi ∧ s1.regs.rdx = m.regs.rdx ∧
      s1.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * first) ∧
      s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + 1) ∧
      s1.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 (first + 1) := by
    subst hs1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [ofNat_toNat_bv]
    · simp only [Track4.Fn.RefineP.pk_sw3264]
      first
        | exact nr_lea1 _ _ hJ.regs.r14
        | exact nr_lea1' _ _ hJ.regs.r14
    · simp only [Track4.Fn.RefineP.pk_sw3264]
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := e1
  have hC1 := hC.mv e4 e3 e1 e2 e6 e5 e7
  have hm1 := hC1.at_.mem
  have hv2n : l[v2]! < P.n := hlt _ (by omega)
  have hla : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab v2))) = BitVec.ofNat 32 l[v2]! :=
    nr_ld32 _ (by rw [hC.rep.lab _ (by omega), nr_mstate_lab])
  -- 578-579: r9d = lab[v2]; lab[j] = r9d
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm1 hj).choose_spec ?_
    kaddr
    simp only [cellAddr, e5, hC.lab, e10, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 4 P.pl j) 4 (l[v2]! : Int) := by
    rw [← hX]; congr 1
    · kaddr
      simp only [cellAddr, e5, hC.lab, e10, hJ.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC2 := hC1.labst hsz hj l[v2]! { s1 with dmem := dm2 } hX' rfl rfl rfl rfl rfl rfl
  have hsz1 : (l.set! j l[v2]!).size = P.n := by simp [hsz]
  have hm2 := hC2.at_.mem
  have hfn : first < P.n := by omega
  have hl1 : (l.set! j l[v2]!)[first]! < P.n := set_lt hlt hv2n _ hfn
  have hla2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (upd V.lab j (l[v2]! : Int) first))) =
      BitVec.ofNat 32 (l.set! j l[v2]!)[first]! :=
    nr_ld32 _ (hC2.rep.lab first hfn)
  -- 580-581: r9d = l1[first]; l1[v2] = r9d
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 hfn).choose_spec ?_
    kaddr
    simp only [cellAddr, e15]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla2]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm2 (show v2 < P.n by omega)).choose_spec ?_
    kaddr
    simp only [cellAddr, hr8]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.pl v2) 4 ((l.set! j l[v2]!)[first]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, hr8]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by omega)
  clear hX
  have hC3 := hC2.labst hsz1 (show v2 < P.n by omega) (l.set! j l[v2]!)[first]!
    { s1 with dmem := dm3 } hX' rfl rfl rfl rfl rfl rfl
  have hsz2 : ((l.set! j l[v2]!).set! v2 (l.set! j l[v2]!)[first]!).size = P.n := by simp [hsz]
  have hm3 := hC3.at_.mem
  have hdi : BitVec.ofNat 32 s1.regs.rdi.toNat = BitVec.ofNat 32 l[j]! := by
    rw [e11]; exact nr_lo64 _ _ (by have := hlt j hj; omega) hJ.rdi
  -- 582-585: r8 = first + 1; r9d = w1; ecx = w3; lab[first] = lj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm3 .s48).choose_spec ?_
    kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h48]
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (lab_load hm3 hfn).choose_spec ?_
    kaddr
    simp only [cellAddr, e15]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All, hdi]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.pl first) 4 (l[j]! : Int) := by
    rw [← hX]; congr 1
    · kaddr; simp only [cellAddr, e15]
    · (try simp only [ofNat_toNat_bv, pk_sw32]); exact toInt_ofNat32 (by have := hlt j hj; omega)
  clear hX
  have hC4 := hC3.labst hsz2 hfn l[j]! { s1 with dmem := dm4 } hX' rfl rfl rfl rfl rfl rfl
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : s2.dmem = dm4 ∧ s2.rom = s1.rom ∧ s2.regs.rsp = s1.regs.rsp ∧ s2.df = s1.df ∧
      s2.regs.r12 = s1.regs.r12 ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.rbx = s1.regs.rbx ∧
      s2.regs.r11 = s1.regs.r11 ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r14 = s1.regs.r14 ∧
      s2.regs.rbp = s1.regs.rbp ∧ s2.regs.rsi = s1.regs.rsi ∧ s2.regs.r13 = s1.regs.r13 ∧
      s2.regs.r8.toBitVec = BitVec.ofNat 64 (first + 1) ∧
      s2.regs.rcx.toBitVec = BitVec.ofNat 64 b.hits[l[j]!]! ∧
      s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (cw P.n w1) := by
    subst hs2
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [ofNat_toNat_bv]
    · rw [nr_lo32 _ _ (by rw [e14]; exact hJ.rdx)]
      exact nr_zx32 (w := b.hits[l[j]!]!) (by omega)
    · rw [cw_of_le hw1]
      exact nr_mov32 _ _ (by rw [e8]; exact hcx2)
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := e2
  have hC5 := hC4.mv (m' := s2) f1 f2 f3 f4 f5 f6 f7
  refine .done _ ⟨rfl, _, ⟨hC5, ⟨hJ.regs.s10, hJ.regs.s70, hJ.regs.s28, hJ.regs.s38, hJ.regs.s48,
    hJ.regs.s78, f15, f16, by rw [f10]; exact e17, f14, by rw [f11]; exact e16,
    by rw [f8, e9]; exact hJ.regs.r11⟩,
    by rw [f9, e10]; exact hJ.rax, by rw [f12, e13]; exact hJ.rsi, by rw [f13, e12]; exact hJ.r13⟩⟩

end

end Track4.Sp.Fn.RefineSg
