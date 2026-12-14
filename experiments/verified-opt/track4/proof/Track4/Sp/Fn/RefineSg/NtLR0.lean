import Track4.Sp.Fn.RefineSg.NtLHd

/-!
# `refine_sg`'s cell loop, `NtRunSeg` part 0: the turn's start (525-547)

`R552`: the first run's head `L40b30e` (552) at position `v` (`[first, v)` one run of key
`w1 = HITS[lab[first]]`). `nr_525`: from the loop head, `first = HITCELL[i]`, `MASH(first)` into
slot `0x08`, slots `0x70 = first`, `0x28 = first + 1`, `w1`; the `ptn[first] ≤ level` exit (544) is
not taken (the cell is nontrivial); to 552 with `v = first + 1`.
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

/-- **The first run's head `L40b30e` (552)** at `v`: `rax = 4 v`, `edx = v`, `rcx = w1`,
`rdi = ptn - 4`, `r10 = &lab[first]`, `r11 = CELLSTART`. -/
structure R552 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n)
    (first v : Nat) (V : BV) (m : MachineData) : Prop where
  cm : NlM t P T (b.hash first) V m
  s10 : BitVec.ofInt 64 (V.fr .s10) = BitVec.ofNat 64 i
  s70 : BitVec.ofInt 32 (V.fr .s70) = BitVec.ofNat 32 first
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 (first + 1)
  r11 : m.regs.r11.toBitVec = P.p1
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 (4 * v)
  rdx : m.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 v
  rcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 b.hits[b.lab[first]!]!
  rdi : m.regs.rdi.toBitVec = P.pp - 4#64
  r10 : m.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * first)

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 16000000 in
/-- **525-547**: to the first run's head with `v = first + 1`. -/
theorem nr_525 (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (b : RefineSt P.n) (V : BV)
    (m : MachineData) (hF : Fixed t P) (hH : NlH t P T i b V m) (hp : NlPre P b T[i]!) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 552 1555) ∧
        ∃ V', R552 t P T i b T[i]! (T[i]! + 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 525⟩ := by
  have hC := hH.cm
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hi := hH.lt
  have hc4 : i < P.c4 := by have := hF.c4; have := hH.tn; omega
  have hlt := hp.lt
  have hen := hp.en
  have hfn : T[i]! < P.n := by omega
  have hlc := hC.lc
  have hlf : b.lab[T[i]!]! < P.n := Hex.GraphIso.Nauty.Sparse.perm_bound hp.valid.lab hfn
  have hl3 : b.lab[T[i]!]! < P.c3 := by have := hF.c3; omega
  have hw1 : b.hits[b.lab[T[i]!]!]! ≤ P.n := hp.hk _ (Nat.le_refl _) (by omega)
  have hpf : P.level < b.ptn[T[i]!]! := hp.cell.2.2.1 _ (Nat.le_refl _) (by omega)
  have hps := hC.rep.ptnSmall _ hfn
  obtain ⟨F18, hF18⟩ := fr_load hm .s18
  obtain ⟨F10, hF10⟩ := fr_load hm .s10
  obtain ⟨F08, hF08⟩ := fr_load hm .s08
  obtain ⟨F30, hF30⟩ := fr_load hm .s30
  obtain ⟨Fw4, hFw4⟩ := w4_load hm hc4
  have h18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) = P.p4 := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s18
  have h10 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s10.width (V.fr .s10))) =
      BitVec.ofNat 64 i := by
    rw [show RSF.s10.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hH.s10
  have h08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 b.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.code
  have h30 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s30.width (V.fr .s30))) = P.pp := by
    rw [show RSF.s30.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s30
  have hw4 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w4 i)))) =
      BitVec.ofNat 64 T[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.cells i hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF18 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF10 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF08 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h18, h10, h08]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw4 ?_
    kaddr; simp only [cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hw4]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF30 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h30]
  obtain ⟨F70, hF70⟩ := fr_load hm .s70
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF70 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s70 hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 112) = 112#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (mash b.longcode T[i]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]
    exact pk_mash_bv _ _ hlc (by omega)
  have hr10 : s1.regs.r10.toBitVec = P.pl + BitVec.ofNat 64 (4 * T[i]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, hC.lab]
    simp only [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, BitVec.ofInt_toInt,
      show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl, show BitVec.ofInt 64 (4 : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (1 : Int) = 1#64 from rfl, BitVec.mul_one]
    try bv_omega
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64 (4 * T[i]! + 4) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt]
    simp only [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (4 : Int) = 4#64 from rfl, show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    try bv_omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r11 = m.regs.r11 ∧ s1.regs.rdx.toBitVec = BitVec.ofNat 64 T[i]! ∧
      s1.regs.rdi.toBitVec = P.pp := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := e1
  rw [← f4] at hm1 hab1
  obtain ⟨Fl, hFl⟩ := lab_load hm1 hfn
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab T[i]!)))) =
      BitVec.ofNat 64 b.lab[T[i]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.lab _ hfn, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  obtain ⟨G08, hG08⟩ := fr_load hm1 .s08
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr
    simp only [cellAddr, hr10]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG08 ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s08 hX
    (by (try kaddr); rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  have hb28 : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 s1.regs.rdx.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (T[i]! + 1) := by
    rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    show BitVec.setWidth 32 (BitVec.ofNat 64 s1.regs.rdx.toBitVec.toNat + 0#64 + 1#64) = _
    rw [f9]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm2 .s28 rfl).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  simp only [hb28]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s28 rfl hX
    (by (try kaddr); rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
  have hm3' : Body P { V with fr := setF (setF (setF V.fr .s70
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 T[i]!).toNat).toNat).toInt) .s08
      s1.regs.rsi.toBitVec.toInt) .s28 (lo32 (V.fr .s28)
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (T[i]! + 1))).toNat).toNat).toInt) }
      dm3 := hm3
  clear hm3 hm2 hab2 hm1 hab1 hFl hG08 hF70 hF18 hF10 hF08 hF30 hFw4
  have hx70 : BitVec.ofInt 32
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 T[i]!).toNat).toNat).toInt =
      BitVec.ofNat 32 T[i]! := by
    rw [BitVec.ofInt_toInt]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have hx08 : BitVec.ofInt 64 s1.regs.rsi.toBitVec.toInt = BitVec.ofNat 64 (mash b.longcode T[i]!) := by
    rw [BitVec.ofInt_toInt, hrsi1]
  have hx28 : BitVec.ofInt 32 (lo32 (V.fr .s28)
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (T[i]! + 1))).toNat).toNat).toInt) =
      BitVec.ofNat 32 (T[i]! + 1) := by
    rw [ofInt32_lo32, BitVec.ofInt_toInt]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
  generalize (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.ofNat 64 T[i]!).toNat).toNat).toInt = x70 at hm3' hx70
  generalize s1.regs.rsi.toBitVec.toInt = x08 at hm3' hx08
  generalize lo32 (V.fr .s28)
      (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (T[i]! + 1))).toNat).toNat).toInt = x28 at hm3' hx28
  obtain ⟨Fw, hFw⟩ := w3_load hm3' hl3
  obtain ⟨Fp, hFp⟩ := ptn_load hm3' hfn
  have hwv : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w3 b.lab[T[i]!]!))) =
      BitVec.ofNat 32 b.hits[b.lab[T[i]!]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.hits _ hlf, BitVec.ofInt_natCast]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn T[i]!))) =
      BitVec.ofNat 32 b.ptn[T[i]!]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.ptn _ hfn, BitVec.ofInt_natCast]
  have h12' : BitVec.ofNat 32 s1.regs.r12.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s1.regs.r12.toBitVec.toNat = _
    rw [f6, hC.level]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFw ?_
    kaddr
    simp only [cellAddr, f7, hC.hitsp, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hwv]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, f9, f10, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h12']
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf == sf.of) = decide (b.ptn[T[i]!]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, decide_eq_false (show ¬ b.ptn[T[i]!]! ≤ P.level by omega), Bool.false_eq_true,
    ↓reduceIte]
  clear hcnd hsf
  sym =>
  kstep 3
  tactic =>
  rename_i vd _
  have hvd : vd = P.pp - 4#64 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, f10]
    try bv_omega
  clear_value vd
  subst hvd
  have hk : ∀ g, g ∈ [RSF.s24, .s08, .s18, .s30, .s40, .s74, .s10, .s28, .rbx, .rbp, .r12, .r13,
      .r14, .r15, .s50, .s58, .s60, .s68] → g ≠ RSF.s70 := by decide
  have hR := pk_rep_fr (pk_rep_fr (pk_rep_fr hC.rep .s70 x70 (by decide)) .s08 x08 (by decide))
    .s28 x28 (by decide)
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨by rw [f1]; exact hrsp, by rw [f2]; exact hC.at_.mach.df,
      by rw [f3]; exact hC.at_.mach.rom.1, hab3⟩,
    pk_frOk (pk_frOk (pk_frOk hC.at_.fr .s70 x70 (by decide)) .s08 x08 (by decide)) .s28 x28
      (by decide), hm3'⟩,
    ⟨hR.lab, hR.ptn, hR.nc, hR.act, hR.starts, hR.queue, hR.nactive, hR.marks, hR.ptnSmall⟩,
    hC.hits, ?_, Nat.lt_of_lt_of_le (pk_mash_lt _ _) (by decide), hC.cells, ?_, ?_, ?_, ?_,
    by rw [f5]; exact hC.lab, by rw [f7]; exact hC.hitsp, by rw [f6]; exact hC.level⟩,
    ?_, ?_, ?_, by rw [f8]; exact hH.r11, ?_, ?_, ?_, rfl, by rw [hr10]⟩⟩
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s08) = _
    rw [setF_ne _ _ (by decide), setF_self]; exact hx08
  · show setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s74 = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s74
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s18) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s18
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s30) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s30
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s40) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hC.s40
  · show BitVec.ofInt 64 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s10) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hH.s10
  · show BitVec.ofInt 32 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s70) = _
    rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self]; exact hx70
  · show BitVec.ofInt 32 (setF (setF (setF V.fr .s70 x70) .s08 x08) .s28 x28 .s28) = _
    rw [setF_self]; exact hx28
  · show s1.regs.rax.toBitVec = _
    rw [hrax, show 4 * (T[i]! + 1) = 4 * T[i]! + 4 by omega]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32
      (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 (T[i]! + 1))).toNat).toNat)).setWidth 32 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
  · show BitVec.setWidth 64 (BitVec.ofNat 32 b.hits[b.lab[T[i]!]!]!) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega

end
end Track4.Sp.Fn.RefineSg
