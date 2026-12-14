import Track4.Sp.Fn.RefineSg.StartB

/-!
# `refine_sg`'s start, part 4: the distance guard (directives 175-195, 329-334, 1232-1238)

From `L40ad0b` (175, `S175`) to the loop head `L40af60` (335, `Head`) or the distance split
(196, `DistIn`), on `distGuard`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! ## `Rep` of the start state -/

theorem lab_surj {n : Nat} {lab : Array Nat} (hp : lab.toList.Perm (List.range n))
    (hs : lab.size = n) (v : Nat) (hv : v < n) : ∃ x < n, lab[x]! = v := by
  have h1 : v ∈ lab.toList := hp.mem_iff.mpr (List.mem_range.mpr hv)
  obtain ⟨x, hx, e⟩ := List.getElem_of_mem h1
  refine ⟨x, by simp at hx; omega, ?_⟩
  rw [getElem!_pos lab x (by simp at hx; omega)]
  simpa using e

theorem rep_of {P : RP} {V : BV} {lab ptn : Array Nat} {active : VSet P.n} {numcells : Nat}
    {q : Array Nat} (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hS : SRefinePre P.n P.level lab ptn active numcells)
    (hsv : SV P lab ptn active numcells V)
    (hw1 : W1 P V lab (Hex.GraphIso.Nauty.Sparse.indexCells P.n lab ptn P.level
      (Array.replicate P.n P.n) (Array.replicate P.n 0)).1 P.n)
    (hq : ∀ i < q.size, V.w2 i = (q[i]! : Int))
    (h24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 q.size)
    (hQ : Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q) :
    Rep P V (startIdx P.level lab ptn active numcells) where
  lab := by rw [sti_lab]; exact hsv.lab
  ptn := by rw [sti_ptn]; exact hsv.ptn
  nc := by rw [sti_numcells]; exact hsv.nc
  act := by rw [sti_active]; exact hsv.act
  starts := fun v hv => by
    rw [sti_cellstart]; exact hw1 v hv (lab_surj hS.perm hR.labSize v hv)
  queue := by rw [sti_queue, hQ]; exact hq
  nactive := by rw [sti_queue, hQ]; exact h24
  marks := hsv.marks
  ptnSmall := by rw [sti_ptn]; exact hR.ptnSmall

/-- `Rep` across a frame store off slot `0x24`. -/
theorem Rep.setfr {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) {f : RSF} (hf : f ≠ .s24)
    (v : Int) : Rep P { V with fr := setF V.fr f v } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue,
    by show BitVec.ofInt 32 (setF V.fr f v .s24) = _; rw [setF_ne _ _ (Ne.symm hf)]; exact h.nactive,
    h.marks.setfr _, h.ptnSmall⟩

/-- `Rep` across `nactive = 1` when the queue has one entry. -/
theorem Rep.set24 {P : RP} {V : BV} {st : RefineSt P.n} (h : Rep P V st) (hq : st.queue.size = 1) :
    Rep P { V with fr := setF V.fr .s24 (1#32).toInt } st :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue,
    by show BitVec.ofInt 32 (setF V.fr .s24 (1#32).toInt .s24) = _; rw [setF_self, hq]; rfl,
    h.marks.setfr _, h.ptnSmall⟩

/-! ## To the loop head -/

/-- **At `L40af53` (329) or `L40bd43` (1232)**: `Head` but the registers (`r11 = lab`,
`r14 = ptn`, `r15d = level`). -/
structure G329 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData) :
    Prop where
  at_ : At t P V s
  rep : Rep P V st
  sti : StI P st
  ne : 0 < st.queue.size
  r11 : s.regs.r11.toBitVec = P.pl
  r14 : s.regs.r14.toBitVec = P.pp
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level
  code : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 st.longcode
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.numcells

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- 329-334: `ebx = r15d; r12 = r14; r15 = r11; r11d = ebx`. -/
theorem g_329 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hG : G329 t P st V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 335 1555) ∧ Head t P st V m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 329⟩ := by
  sym =>
  kstep 5
  tactic =>
  refine .done _ ⟨rfl, ⟨⟨hG.at_.mach.rsp, hG.at_.mach.df, hG.at_.mach.rom⟩, hG.at_.fr, hG.at_.mem⟩,
    hG.rep, hG.sti, hG.ne, ⟨hG.r11, hG.r14, ?_⟩, hG.code, hG.rax⟩
  have h := congrArg BitVec.toNat hG.r15
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  have h' : s.regs.r15.toNat % 2 ^ 32 = P.level % 2 ^ 32 := h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
/-- 1232-1238: `ebx = r15d; nactive = 1; r15 = r11; r12 = r14; r11d = ebx`, to 335. -/
theorem g_1232 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (s : MachineData)
    (hG : G329 t P st V s) (hq1 : st.queue.size = 1) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m => m.pc = refineSgProg.toExecutable.addrOf (min 335 1555) ∧
        ∃ V', Head t P st V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 1232⟩ := by
  have hm := hG.at_.mem
  have hrsp := hG.at_.mach.rsp
  have hab := hG.at_.mach.rom.2
  obtain ⟨F, hF⟩ := fr_load hm .s24
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  sym =>
  kstep 4
  tactic =>
  refine .done _ ⟨rfl, _, ⟨⟨hrsp, hG.at_.mach.df, hG.at_.mach.rom.1, hab1⟩,
    by exact frOk_set hG.at_.fr (by decide) _, hm1⟩,
    by exact hG.rep.set24 hq1, hG.sti, hG.ne, ⟨hG.r11, hG.r14, ?_⟩,
    by show BitVec.ofInt 64 (setF V.fr .s24 (1#32).toInt .s08) = _
       rw [setF_ne _ _ (by decide)]; exact hG.code,
    hG.rax⟩
  have h := congrArg BitVec.toNat hG.r15
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
  have h' : s.regs.r15.toNat % 2 ^ 32 = P.level % 2 ^ 32 := h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The guard's exits. -/
def GOut (t : MachineData) (P : RP) (ptn : Array Nat) (numcells : Nat) (st : RefineSt P.n)
    (A : Nat → Int64) (m : MachineState) : Prop :=
  (m.pc = A 335 ∧ distGuard P.level st ptn numcells = false ∧ ∃ V', Head t P st V' m.data) ∨
  (m.pc = A 196 ∧ distGuard P.level st ptn numcells = true ∧ ∃ V', DistIn t P st V' m.data)

theorem g_out329 (t : MachineData) (P : RP) (ptn : Array Nat) (numcells : Nat) (st : RefineSt P.n)
    (V : BV) (s : MachineData) (hg : distGuard P.level st ptn numcells = false)
    (hG : G329 t P st V s) :
    Eventually (step1 refineSgProg.toExecutable)
      (GOut t P ptn numcells st fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 329⟩ :=
  eventually_trans _ _ _ _ (g_329 t P st V s hG) fun _ h => .done _ (Or.inl ⟨h.1, hg, _, h.2⟩)

set_option maxHeartbeats 4000000 in
/-- **175-195**: `level <= 2`, `nactive == 1`, `ptn[ACTIVE[0]] <= level`, `numcells <= n/8`. -/
theorem g_175 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q : Array Nat) (s : MachineData)
    (hA : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hS : SRefinePre P.n P.level lab ptn active numcells)
    (hQ : Hex.GraphIso.Nauty.Sparse.Refinement.queue active = q) (hq0 : 0 < q.size)
    (hqn : q.size ≤ P.n) (h175 : S175 t P lab ptn active numcells V q s) :
    Eventually (step1 refineSgProg.toExecutable)
      (GOut t P ptn numcells (startIdx P.level lab ptn active numcells)
        fun j => refineSgProg.toExecutable.addrOf (min j 1555))
      ⟨s, refineSgProg.toExecutable.addrOf 175⟩ := by
  have hC := h175.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hnc := hR.ncle
  have hstq : (startIdx P.level lab ptn active numcells).queue = q := by rw [sti_queue, hQ]
  have hrep : Rep P V (startIdx P.level lab ptn active numcells) :=
    rep_of hR hS hC.sv h175.w1 hC.q hC.s24 hQ
  have hsti := sti_start P lab ptn active numcells hR hS (by rw [hstq]; exact hqn)
  obtain ⟨F60, hF60⟩ := fr_load hm .s60
  have hnc4 := nc_load hm
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V.fr .s60))) = P.pnc := by
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.at_.fr.nc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF60 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h60]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc4 ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hnc32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc)) = BitVec.ofNat 32 numcells := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.nc, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hrax : (BitVec.setWidth 64 (BitVec.ofNat 32 numcells)).setWidth 32 =
      BitVec.ofNat 32 (startIdx P.level lab ptn active numcells).numcells := by
    rw [sti_numcells]; exact Track4.Fn.RefineP.pk_sw3264 _
  have hcode : BitVec.ofInt 64 (V.fr .s08) =
      BitVec.ofNat 64 (startIdx P.level lab ptn active numcells).longcode := by
    rw [sti_longcode]; exact hC.s08
  simp only [hnc32]
  have hptn0 : (startIdx P.level lab ptn active numcells).ptn = ptn := sti_ptn ..
  generalize startIdx P.level lab ptn active numcells = st at hstq hrep hsti hrax hcode hptn0 ⊢
  clear h175 hS hR hQ hF60 hnc4 h60
  generalize hGd : GOut t P ptn numcells st
    (fun j => refineSgProg.toExecutable.addrOf (min j 1555)) = G
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (2 < P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hC.r15]
    rw [show (2 : Int) = (2#32 : BitVec 32).toInt from rfl, cond_g32, toInt_ofNat32 hlev,
      show (2#32 : BitVec 32).toInt = ((2 : Nat) : Int) from rfl]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases h2 : 2 < P.level
  · simp only [hcnd, h2, decide_true, ↓reduceIte]
    subst hGd
    refine g_out329 t P ptn numcells _ V _ ?_ ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom⟩,
      hC.at_.fr, hm⟩, hrep, hsti, by rw [hstq]; exact hq0, hC.r11, hC.r14, hC.r15, hcode, hrax⟩
    simp only [distGuard]
    simp [show ¬ P.level ≤ 2 by omega]
  · simp only [hcnd, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    clear hcnd hsf
    obtain ⟨F24, hF24⟩ := fr_load hm .s24
    have h24 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width (V.fr .s24))) =
        BitVec.ofNat 32 q.size := by
      rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]; exact hC.s24
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF24 ?_
      kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h24]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : sf2.zf = decide (q.size = 1) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only
      rw [cond_z32, decide_eq_decide]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h]
    sym =>
    kstep 1
    tactic =>
    by_cases h1 : q.size = 1
    · simp only [hcnd2, h1, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      clear hcnd2 hsf2
      have r182 := hA.ripB.r182
      have hc2 : 0 < P.c2 := by have := hF.c2; have := hF.nm.n0; omega
      have hq0n : q[0]! < P.n := by
        have hmem : st.queue[0]! ∈ st.queue.toList := by
          rw [hstq, getElem!_pos q 0 hq0]; exact Array.getElem_mem_toList _
        have := hsti.valid.queue.set.bound hmem
        rwa [hstq] at this
      have hw20 : V.w2 0 = (q[0]! : Int) := hC.q 0 hq0
      obtain ⟨Fw, hw⟩ := b_load hm .work2
      obtain ⟨Fw2, hFw2⟩ := w2_load hm hc2
      sym =>
      kstep 1
      case h_mem => tactic =>
        simp only [address_size, rip_addr, r182]
        exact at_eq hw rfl
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      have hp2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nausparseR.width .work2) (P.b .work2))) =
          P.p2 :=
        ofInt_ofBytes_toBytes 64 8 rfl _
      simp only [hp2]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hFw2 ?_
        kaddr; simp only [cellAddr]; bv_omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      have hq32 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.w2 0)))) =
          BitVec.ofNat 64 q[0]! := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, hw20, BitVec.ofInt_natCast]
        exact Track4.signExtend_ofNat32' (by omega)
      simp only [hq32]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq (fr_load hm .s30).choose_spec ?_
        kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 8 _ = dm1
      obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s30 hX
        (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 48) = 48#64 from rfl]; rfl) rfl
      clear hX
      generalize hv30e : (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (P.b NausparseF.work2)).toNat).toNat).toInt = v30 at hm1
      have h30 : BitVec.ofInt 64 v30 = P.p2 := by
        rw [← hv30e, BitVec.ofInt_toInt]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      clear hv30e
      obtain ⟨Fp, hFp⟩ := ptn_load hm1 hq0n
      sym =>
      kstep 1
      kstep 1
      case h_mem => tactic =>
        refine at_eq hFp ?_
        kaddr
        simp only [cellAddr, hC.r14, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        bv_omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      have hpq : ptn[q[0]!]! < 2147483648 := by
        have := hrep.ptnSmall _ hq0n; rwa [hptn0] at this
      have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn q[0]!))) =
          BitVec.ofNat 32 ptn[q[0]!]! := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, hrep.ptn _ hq0n, hptn0, BitVec.ofInt_natCast]
      simp only [hpa, hlv]
      refine gen_status _ _ fun sf3 hsf3 => ?_
      simp only at hsf3 ⊢
      have hcnd3 : (!sf3.zf && (sf3.sf == sf3.of)) = decide (P.level < ptn[q[0]!]!) := by
        rw [← hsf3]
        simp (config := { zetaDelta := true }) only
        rw [cond_g32, toInt_ofNat32 hpq, toInt_ofNat32 hlev]
        simp only [Int.ofNat_lt]
      have hcode1 : ∀ v : Int, BitVec.ofInt 64 (setF V.fr .s30 v .s08) =
          BitVec.ofNat 64 st.longcode := fun v => by
        rw [setF_ne _ _ (by decide)]; exact hcode
      sym =>
      kstep 1
      tactic =>
      by_cases h3 : P.level < ptn[q[0]!]!
      · simp only [hcnd3, h3, decide_true, ↓reduceIte]
        clear hcnd3 hsf3
        subst hGd
        refine eventually_trans _ _ _ _ (g_1232 t P st _ _ ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1,
          hab1⟩, by exact frOk_set hC.at_.fr (by decide) _, hm1⟩, by exact hrep.setfr (by decide) _,
          hsti, by rw [hstq]; exact hq0, hC.r11, hC.r14, hC.r15, hcode1 v30, hrax⟩
          (by rw [hstq]; exact h1)) fun _ h => .done _ (Or.inl ⟨h.1, ?_, h.2⟩)
        have hb : decide (ptn[q[0]!]! ≤ P.level) = false := by simp; omega
        simp only [distGuard, hstq, hb, Bool.and_false, Bool.false_and]
      · simp only [hcnd3, h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        clear hcnd3 hsf3
        obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm1
        sym =>
        kstep 1
        case h_mem => tactic =>
          refine at_eq hFn ?_
          kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
        case h_len => exact Int.toBytes_length _ _
        tactic =>
        simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
        have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
          rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
        simp only [hn32]
        sym =>
        kstep 1
        case h_mem => tactic =>
          refine at_eq (fr_load hm1 .s24).choose_spec ?_
          kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
        case h_len => exact Int.toBytes_length _ _
        tactic =>
        simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
        generalize hX : Mem.storeInt _ _ 4 _ = dm2
        obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s24 hX
          (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
        clear hX
        sym =>
        kstep 1
        tactic =>
        refine gen_status _ _ fun sf4 hsf4 => ?_
        simp only at hsf4 ⊢
        have hs4 : sf4.sf = false := by
          rw [← hsf4]
          simp (config := { zetaDelta := true }) only [BitVec.and_self, BitVec.ofNat_toNat,
            BitVec.setWidth_eq, Nat.shiftRight_zero, Track4.Fn.RefineP.pk_sw3264]
          exact Track4.Sp.Fn.msb_ofNat32 (by omega)
        clear hsf4
        sym =>
        kstep 3
        tactic =>
        rename_i vc cnt
        have hcnt : cnt = 3 := rfl
        clear_value cnt
        subst hcnt
        simp only [Nat.reduceBEq, Bool.false_eq_true, ite_false, ↓reduceIte]
        have hvc : vc = BitVec.ofNat 32 P.n := by
          simp (config := { zetaDelta := true }) only [vc, hs4, Bool.not_false, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
          omega
        clear_value vc
        subst hvc
        have hsh : (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 P.n)).toNat).toNat).sshiftRight 3 =
            BitVec.ofNat 32 (P.n / 8) := by
          have e : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 P.n)).toNat).toNat =
              BitVec.ofNat 32 P.n := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
            omega
          rw [e, BitVec.sshiftRight_eq_of_msb_false (Track4.Sp.Fn.msb_ofNat32 (by omega))]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        simp only [hsh]
        sym =>
        kstep 1
        tactic =>
        refine gen_status _ _ fun sf5 hsf5 => ?_
        simp only at hsf5 ⊢
        have hcnd5 : (sf5.sf != sf5.of) = decide (P.n / 8 < numcells) := by
          rw [← hsf5]
          simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
            BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264]
          rw [cond_l32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
          simp only [Int.ofNat_lt]
        have hcode2 : ∀ v w : Int, BitVec.ofInt 64 (setF (setF V.fr .s30 v) .s24 w .s08) =
            BitVec.ofNat 64 st.longcode := fun v w => by
          rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hcode
        have hq1' : st.queue.size = 1 := by rw [hstq]; exact h1
        have hrep2 := (hrep.setfr (f := .s30) (by decide) v30).set24 hq1'
        have hfr2 := frOk_set (frOk_set hC.at_.fr (f := .s30) (by decide) v30) (f := .s24) (by decide)
          (1#32).toInt
        sym =>
        kstep 1
        tactic =>
        by_cases h5 : P.n / 8 < numcells
        · simp only [hcnd5, h5, decide_true, ↓reduceIte]
          clear hcnd5 hsf5
          subst hGd
          refine g_out329 t P ptn numcells _
            { V with fr := setF (setF V.fr .s30 v30) .s24 (1#32).toInt } _ ?_
            ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab2⟩,
            by exact hfr2, by exact hm2⟩, by exact hrep2, hsti, by rw [hstq]; exact hq0, hC.r11, hC.r14,
            hC.r15, by exact hcode2 v30 (1#32).toInt, hrax⟩
          have hb : decide (numcells ≤ P.n / 8) = false := by simp; omega
          simp only [distGuard, hb, Bool.and_false]
        · simp only [hcnd5, h5, decide_false, Bool.false_eq_true, ↓reduceIte]
          clear hcnd5 hsf5
          subst hGd
          refine .done _ (Or.inr ⟨rfl, ?_, { V with fr := setF (setF V.fr .s30 v30) .s24 (1#32).toInt },
            ⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab2⟩,
            by exact hfr2, by exact hm2⟩, by exact hrep2, hsti, by rw [hstq], hC.r11, hC.r14,
            hC.r15, hq1', by exact hcode2 v30 (1#32).toInt,
            by show BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 q[0]!).toNat).toNat = _
               simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rw [hstq], ?_, hC.r12, ?_⟩)
          rotate_left
          · exact Track4.Fn.RefineP.pk_sw3264 _
          · show BitVec.ofInt 64 (setF (setF V.fr .s30 v30) .s24 (1#32).toInt .s30) = _
            rw [setF_ne _ _ (by decide), setF_self]; exact h30
          have hb1 : decide (P.level ≤ 2) = true := by simp; omega
          have hb2 : (q.size == 1) = true := by simp [h1]
          have hb3 : decide (ptn[q[0]!]! ≤ P.level) = true := by simp; omega
          have hb4 : decide (numcells ≤ P.n / 8) = true := by simp; omega
          simp only [distGuard, hstq, hb1, hb2, hb3, hb4, Bool.and_self]
    · simp only [hcnd2, h1, decide_false, ↓reduceIte, Bool.not_false]
      subst hGd
      refine g_out329 t P ptn numcells _ V _ ?_ ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom⟩,
        hC.at_.fr, hm⟩, hrep, hsti, by rw [hstq]; exact hq0, hC.r11, hC.r14, hC.r15, hcode, hrax⟩
      have hb : (q.size == 1) = false := by simp [h1]
      simp only [distGuard, hstq, hb, Bool.and_false, Bool.false_and]

end

end Track4.Sp.Fn.RefineSg
