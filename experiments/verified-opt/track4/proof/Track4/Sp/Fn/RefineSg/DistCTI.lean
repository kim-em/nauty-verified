import Track4.Sp.Fn.RefineSg.DistCTH

/-!
# `TailSeg`, part I: a fragment's end (1457-1469, 1507-1511) and the loop's latch (1470-1473)
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section Post
variable {n : Nat}

theorem dt_post_one (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) :
    dtPost l bp bs (s, l) =
      ({ { s with cellend := s.cellend.set! l l } with
        cellstart := s.cellstart.set! s.lab[l]! n }, bp, bs, l) := by
  simp [dtPost]

theorem dt_post_big (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) (k : Nat)
    (h1 : l < k) (h2 : bs < k - l + 1) :
    dtPost l bp bs (s, k) =
      ({ { s with cellend := s.cellend.set! l k } with
        cellstart := s.cellstart.set! s.lab[l]! l }, some (s.queue.size - 1), k - l + 1, k) := by
  have e : (k - l + 1 == 1) = false := by simp; omega
  simp only [dtPost, e, Bool.false_eq_true, ↓reduceIte, h2]

theorem dt_post_small (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) (k : Nat)
    (h1 : l < k) (h2 : ¬ bs < k - l + 1) :
    dtPost l bp bs (s, k) =
      ({ { s with cellend := s.cellend.set! l k } with
        cellstart := s.cellstart.set! s.lab[l]! l }, bp, bs, k) := by
  have e : (k - l + 1 == 1) = false := by simp; omega
  simp only [dtPost, e, Bool.false_eq_true, ↓reduceIte, h2, gt_iff_lt]

end Post

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1507-1511**: a singleton fragment, `CELLSTART[lab[l]] = n`; to 1470. -/
theorem dt_1507 (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hS : S1507 t P first last bp bs l s V m) (hlab : s.lab[l]! < P.n)
    (hcs : s.cellstart.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1470 1555) ∧ ∃ V',
        FJ t P first last (dtPost l bp bs (s, l)) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1507⟩ := by
  have hD := hS.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) = P.p1 := by
    rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hS.fr.s38
  obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s38).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h38]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFN ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hbv]
  have hc1 : s.lab[l]! < P.c1 := by have := hF.c1; omega
  have hca : P.p1 + BitVec.ofNat 64 (4 * s.lab[l]!) * BitVec.ofInt 64 ((1 : Nat) : Int) =
      cellAddr 4 P.p1 s.lab[l]! := by
    rw [cellAddr, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w1_load hm hc1).choose_spec ?_
    kaddr; rw [hS.rdi]; first | exact hca | exact hca.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt m.dmem (cellAddr 4 P.p1 s.lab[l]!) 4 (P.n : Int) := by
    rw [← hX]; congr 1
    · kaddr; rw [hS.rdi]; first | exact hca | exact hca.symm
    · simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_ofInt32_nat]
      first
        | exact toInt_ofNat32 (x := P.n) (by omega)
        | (rw [pk_ofInt32_nat]; exact toInt_ofNat32 (x := P.n) (by omega))
        | (rw [Track4.Fn.RefineP.pk_sw3264]; exact toInt_ofNat32 (x := P.n) (by omega))
  clear hX
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  rw [← e4] at hm1 hab1
  have hdm := (hD.ce (s.cellend.set! l l)).cs (v := s.lab[l]!) hlab hcs P.n s1 hm1 hab1 e3 e1 e2
    e6 e5 e8 e9
  rw [dt_post_one]
  exact .done _ ⟨rfl, _, hdm, hS.fr.mv rfl rfl rfl e11 e12 e13, by rw [e7]; exact hS.rbx,
    by rw [e10]; exact hS.rsi⟩

set_option maxHeartbeats 12000000 in
/-- **1457-1469**: the run `[l, k]` ended; a singleton to 1507, else `CELLSTART[lab[l]] = l`,
`bigsize`/`bigpos`, to 1470. -/
theorem dt_1457 (t : MachineData) (P : RP) (first last : Nat) (bp : Option Nat) (bs l k : Nat)
    (s : RefineSt P.n) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hR : DtRE t P first last bp bs l k s V m) (hlk : l ≤ k) (hkn : k < P.n)
    (hlab : s.lab[l]! < P.n) (hcs : s.cellstart.size = P.n) (hbs : bs ≤ P.n)
    (hq : 0 < s.queue.size) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 1507 1555) ∧ k = l ∧
          ∃ V', S1507 t P first last bp bs l s V' m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1470 1555) ∧ l < k ∧
          ∃ V', FJ t P first last (dtPost l bp bs (s, k)) V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1457⟩ := by
  have hD := hR.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hl1 : l < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab l)))) =
      BitVec.ofNat 64 s.lab[l]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hD.rep.lab _ hl1, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hR.r9]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (k = l) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hR.rbx, hR.rax]
    rw [cond_z32]
    simp only [dt_eq32 (show k < 2 ^ 32 by omega) (show l < 2 ^ 32 by omega)]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdi1 : s1.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt]
    first
      | exact pk_lea4 (by omega)
      | (simp only [show BitVec.ofInt 64 0 = 0#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero]
         rw [toInt_ofNat64 (by omega),
           show ((s.lab[l]! : Int) * ((4 : Nat) : Int)) = ((4 * s.lab[l]! : Nat) : Int) by
             rw [Int.natCast_mul, Int.mul_comm], BitVec.ofInt_natCast])
  have hr91 : s1.regs.r9.toBitVec = BitVec.ofNat 64 s.lab[l]! := by
    subst hs1; simp only [BitVec.ofInt_toInt]
  have hrdx1 : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (k - l + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, hR.rbx, hR.rax,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
      BitVec.toNat_ofInt]
    first | omega | (simp; omega)
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rsi = m.regs.rsi ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rax = m.regs.rax ∧ s1.regs.r11 = m.regs.r11 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  sym =>
  kstep 1
  tactic =>
  simp only [e16]
  by_cases hc : k = l
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    subst hc
    exact .done _ (Or.inl ⟨rfl, rfl, V, hD.mv' e4 e3 e1 e2 e6 e5 e8 e9,
      hR.fr.mv rfl rfl rfl e11 e12 e13, by rw [e7]; exact hR.rbx, hrdi1,
      by rw [e10]; exact hR.rsi⟩)
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hlk' : l < k := by omega
    rw [← e4] at hm hab
    have h38 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s38.width (V.fr .s38))) = P.p1 := by
      rw [show RSF.s38.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hR.fr.s38
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm .s38).choose_spec ?_
      kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h38]
    have hc1 : s.lab[l]! < P.c1 := by have := hF.c1; omega
    have hca : P.p1 + BitVec.ofNat 64 s.lab[l]! * BitVec.ofInt 64 ((4 : Nat) : Int) =
        cellAddr 4 P.p1 s.lab[l]! := (pk_ca _ _ _).symm
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (w1_load hm hc1).choose_spec ?_
      kaddr; rw [hr91]; first | exact hca | exact hca.symm
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[l]!) 4 (l : Int) := by
      rw [← hX]; congr 1
      · kaddr; rw [hr91]; first | exact hca | exact hca.symm
      · rw [e14]; exact st32_val (by omega) _ hR.rax
    clear hX
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
    have hdm := (hD.ce (s.cellend.set! l k)).cs (v := s.lab[l]!) hlab hcs l
      { s1 with dmem := dm1 } hm1 hab1 e3 e1 e2 e6 e5 e8 e9
    have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) = BitVec.ofNat 32 bs := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hR.fr.s28
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load4 hm1 .s28 rfl).choose_spec ?_
      kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h28]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : ((sf2.sf != sf2.of) || sf2.zf) = decide (k - l + 1 ≤ bs) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
        hrdx1, dt_sw64]
      rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_le]
    refine pk_ckpt fun s2 hs2 => ?_
    have f1 : s2.dmem = dm1 ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧ s2.status = sf2 := by
      subst hs2; exact ⟨rfl, rfl, rfl, rfl⟩
    have q1 : s2.regs.rsp = s1.regs.rsp ∧ s2.regs.r15 = s1.regs.r15 ∧ s2.regs.r12 = s1.regs.r12 ∧
        s2.regs.r8 = s1.regs.r8 ∧ s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rbx = s1.regs.rbx ∧
        s2.regs.rsi = s1.regs.rsi ∧ s2.regs.rbp = s1.regs.rbp ∧ s2.regs.r13 = s1.regs.r13 ∧
        s2.regs.r14 = s1.regs.r14 ∧ s2.regs.r11 = s1.regs.r11 ∧ s2.regs.rdx = s1.regs.rdx := by
      subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs2
    obtain ⟨f2, f3, f4, f5⟩ := f1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := q1
    have hdm2 := hdm.mv' (m' := s2) f2 f3 q1 f4 q3 q2 q4 q5
    rw [← f2] at hm1 hab1
    sym =>
    kstep 1
    tactic =>
    simp only [f5]
    by_cases hc2 : k - l + 1 ≤ bs
    · simp only [hcnd2, decide_eq_true hc2, ↓reduceIte]
      rw [dt_post_small l bp bs s k hlk' (by omega)]
      exact .done _ (Or.inr ⟨rfl, hlk', _, hdm2,
        hR.fr.mv rfl rfl rfl (q8.trans e11) (q9.trans e12) (q10.trans e13),
        by rw [q6, e7]; exact hR.rbx, by rw [q7, e10]; exact hR.rsi⟩)
    · simp only [hcnd2, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq (fr_load4 hm1 .s28 rfl).choose_spec ?_
        kaddr; rw [q1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 4 _ = dm2
      obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s28 rfl hX
        (by kaddr; rw [q1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
      clear hX
      sym =>
      kstep 1
      tactic =>
      refine pk_ckpt fun s3 hs3 => ?_
      have hrbp3 : s3.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (s.queue.size - 1) := by
        subst hs3
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
          ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
          Track4.Fn.RefineP.pk_sw3264, q11, e15, hR.r11]
      have g1 : s3.regs.rsp = m.regs.rsp ∧ s3.df = m.df ∧ s3.rom = m.rom ∧ s3.dmem = dm2 ∧
          s3.regs.r15 = m.regs.r15 ∧ s3.regs.r12 = m.regs.r12 ∧ s3.regs.rbx = m.regs.rbx ∧
          s3.regs.r8 = m.regs.r8 ∧ s3.regs.rcx = m.regs.rcx ∧ s3.regs.rsi = m.regs.rsi ∧
          s3.regs.r13 = m.regs.r13 ∧ s3.regs.r14 = m.regs.r14 ∧ s3.regs.rdx = s1.regs.rdx := by
        subst hs3
        exact ⟨q1.trans e1, f4.trans e2, f3.trans e3, rfl, q2.trans e5, q3.trans e6,
          q6.trans e7, q4.trans e8, q5.trans e9, q7.trans e10, q9.trans e12,
          q10.trans e13, q12⟩
      clear hs3
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := g1
      rw [← g4] at hm2 hab2
      rw [dt_post_big l bp bs s k hlk' (by omega)]
      have hdm3 := hdm2.setfr .s28 (lo32 (V.fr .s28) (BitVec.ofNat 32 s2.regs.rdx.toNat).toInt)
        (by decide) s3 hm2 hab2 (by rw [g3, f3, e3]) (by rw [g1, q1, e1]) (by rw [g2, f4, e2])
        (by rw [g6, q3, e6]) (by rw [g5, q2, e5]) (by rw [g8, q4, e8]) (by rw [g9, q5, e9])
      refine .done _ (Or.inr ⟨rfl, hlk', _, hdm3, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩)
      · rw [hrbp3]; show _ = BitVec.ofInt 32 ((s.queue.size - 1 : Nat) : Int); rw [pk_ofInt32_nat]
      · dt_fs
        rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32, q12, hrdx1]
      · dt_fs; exact hR.fr.s38
      · dt_fs; exact hR.fr.s10
      · rw [g11]; exact hR.fr.r13
      · rw [g12]; exact hR.fr.r14
      · rw [g7]; exact hR.rbx
      · rw [g10]; exact hR.rsi

set_option maxHeartbeats 8000000 in
/-- **1470-1473**: to the loop head (1411) or the exit (1474). -/
theorem dt_1470 (t : MachineData) (P : RP) (first last : Nat)
    (st : RefineSt P.n × Option Nat × Nat × Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hJ : FJ t P first last st V m) (hq : 0 < st.1.queue.size) (hkn : st.2.2.2 < P.n)
    (hln : last ≤ P.n) (hl1 : 1 ≤ last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => (m'.pc = refineSgProg.toExecutable.addrOf (min 1411 1555) ∧
          st.2.2.2 < last - 1 ∧ DtFH t P first last st V m'.data) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1474 1555) ∧ ¬ st.2.2.2 < last - 1 ∧
          DtFX t P first last st.1 st.2.1 V m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1470⟩ := by
  have hD := hJ.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have h10 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) =
      BitVec.ofNat 32 (last - 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hJ.fr.s10
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s10 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h10]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (st.2.2.2 < last - 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hJ.rbx]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 st.1.queue.size := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt, hJ.rsi]
    first
      | (rw [BitVec.ofNat_add_ofNat]; congr 1; omega)
      | (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧
      s1.regs.rbp = m.regs.rbp ∧ s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e1
  have hdm := hD.mv' e4 e3 e1 e2 e6 e5 e8 e9
  sym =>
  kstep 1
  tactic =>
  simp only [e13]
  by_cases hc : st.2.2.2 < last - 1
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, hc, hdm.toDQ, hJ.fr.mv rfl rfl rfl e10 e11 e12,
      by rw [e7]; exact hJ.rbx, hrsi⟩)
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, hc, hdm, by rw [e10]; exact hJ.fr.rbp, by rw [e11]; exact hJ.fr.r13,
      by rw [e12]; exact hJ.fr.r14⟩)

end
end Track4.Sp.Fn.RefineSg
