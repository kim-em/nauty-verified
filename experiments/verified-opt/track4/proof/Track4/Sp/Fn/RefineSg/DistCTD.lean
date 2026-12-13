import Track4.Sp.Fn.RefineSg.DistCTC

/-!
# `TailSeg`, part D: `bigpos`/`bigsize` (1402-1405, 1520-1522) and the loop's entry (1406-1410)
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

/-- A store to a scratch slot (`0x24` included) keeps `DQ`. -/
theorem DQ.setfr {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DQ t P s V m) (f : RSF) (v : Int)
    (hf : f ∉ [RSF.s08, .s18, .s30, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60,
      .s68]) (m' : MachineData)
    (hmem : m'.dmem =⋆ Body P { V with fr := setF V.fr f v })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DQ t P s { V with fr := setF V.fr f v } m' := by
  have k : ∀ g, g ∈ [RSF.s08, .s18, .s30, .rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58,
      .s60, .s68] → setF V.fr f v g = V.fr g := fun g hg => setF_ne _ _ (fun e => hf (e ▸ hg))
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩,
    pk_frOk h.at_.fr f v (fun hh => hf (by simp at hh ⊢; rcases hh with h|h|h|h|h|h|h|h|h|h <;>
      simp [h])), hmem⟩,
    rep_s24 h.rep rfl (by simp only [setF, ↓reduceIte, pk_ofInt32_nat]), h.hits, ?_, h.lc,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr f v .s08) = _; rw [k _ (by decide)]; exact h.code
  · show BitVec.ofInt 64 (setF V.fr f v .s18) = _; rw [k _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr f v .s30) = _; rw [k _ (by decide)]; exact h.s30

theorem DQ.mv {t : MachineData} {P : RP} {s : RefineSt P.n} {V : BV} {m m' : MachineData}
    (h : DQ t P s V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) : DQ t P s V m' :=
  ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, by rw [hmem]; exact h.at_.mach.rom.2⟩⟩,
    h.at_.fr, by rw [hmem]; exact h.at_.mem⟩,
    h.rep, h.hits, h.code, h.lc, by rw [h12]; exact h.lab, by rw [h15]; exact h.act,
    by rw [h8]; exact h.level, by rw [hcx]; exact h.hitsp, h.s18, h.s30⟩

theorem DtE1.mv {t : MachineData} {P : RP} {σ : RefineSt P.n} {first v2 v3 last : Nat}
    {bp : Option Nat} {bs : Nat} {V : BV} {m m' : MachineData}
    (h : DtE1 t P σ first v2 v3 last bp bs V m) (hmem : m'.dmem = m.dmem) (hrom : m'.rom = m.rom)
    (hr : m'.regs = m.regs) (hdf : m'.df = m.df) : DtE1 t P σ first v2 v3 last bp bs V m' :=
  ⟨h.dq.mv hmem hrom (by rw [hr]) hdf (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]),
    h.s24, h.s28, h.s10, by rw [hr]; exact h.rbx, by rw [hr]; exact h.rax, by rw [hr]; exact h.r11,
    by rw [hr]; exact h.r13, by rw [hr]; exact h.r14⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 4000000 in
/-- **1520-1522**: `k = v3 - 1 < last - 1`, on to 1406. -/
theorem dt_1520 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (bp : Option Nat) (bs : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hE : DtE1 t P σ first v2 v3 last bp bs V m) (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1406 1555) ∧
        DtE1 t P σ first v2 v3 last bp bs V m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1520⟩ := by
  have hm := hE.dq.at_.mem
  have hrsp := hE.dq.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hv3 := hp.v3l
  have hln := hp.ln
  have h23 := hp.v23
  have h10 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s10))) =
      BitVec.ofNat 32 (last - 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hE.s10
  sym =>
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
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = true := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hE.rbx]
    rw [cond_g32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_true_eq]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, ↓reduceIte]
  exact .done _ ⟨rfl, hE.mv rfl rfl rfl rfl⟩

set_option maxHeartbeats 8000000 in
/-- **1402-1405**: `bigsize = v2 - first`, `bigpos = -1` (slot `0x24`); `v3 - 1 < last - 1`,
on to 1406. -/
theorem dt_1402 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P)
    (hE : DtE1 t P σ first v2 v3 last (some σ.queue.size) (v3 - v2) V m)
    (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1406 1555) ∧ ∃ V',
        DtE1 t P σ first v2 v3 last none (v2 - first) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1402⟩ := by
  have hm := hE.dq.at_.mem
  have hrsp := hE.dq.at_.mach.rsp
  have hab := hE.dq.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hv3 := hp.v3l
  have hln := hp.ln
  have h23 := hp.v23
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm .s28 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st4 hm hab .s28 rfl hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
  clear hX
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
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = _ ∧ Body P V2 dm2 := ⟨_, rfl, hm2⟩
  clear hm2
  have h10 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V2.fr .s10))) =
      BitVec.ofNat 32 (last - 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl]; subst hV2; dt_fs; exact hE.s10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load4 hm2' .s10 rfl).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h10]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = false := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hE.rbx]
    rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  refine .done _ ⟨rfl, V2, ?_⟩
  have hfr : V2.fr = setF (setF V.fr .s28 (lo32 (V.fr .s28)
      (BitVec.ofNat 32 m.regs.r11.toNat).toInt)) .s24 (V2.fr .s24) := by
    subst hV2; funext g; simp only [setF]; split <;> simp_all
  have hq : V2 = { { V with fr := setF V.fr .s28 (lo32 (V.fr .s28)
      (BitVec.ofNat 32 m.regs.r11.toNat).toInt) } with
      fr := setF (setF V.fr .s28 (lo32 (V.fr .s28) (BitVec.ofNat 32 m.regs.r11.toNat).toInt)) .s24
        (V2.fr .s24) } := by
    subst hV2; rfl
  have hdq1 := hE.dq.setfr .s28 (lo32 (V.fr .s28) (BitVec.ofNat 32 m.regs.r11.toNat).toInt)
    (by decide) { m with dmem := dm1, status := sf } hm1 hab1 rfl rfl rfl rfl rfl rfl rfl
  have hdq2 := hdq1.setfr .s24 (V2.fr .s24) (by decide) { m with dmem := dm2, status := sf }
    (by rw [← hq]; exact hm2') hab2 rfl rfl rfl rfl rfl rfl rfl
  rw [← hq] at hdq2
  refine ⟨hdq2, ?_, ?_, ?_, hE.rbx, hE.rax, hE.r11, hE.r13, hE.r14⟩
  · subst hV2; dt_fs; first | rfl | decide | simp [bpI]
  · subst hV2; dt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]; exact hE.r11
  · subst hV2; dt_fs; exact hE.s10

set_option maxHeartbeats 8000000 in
/-- **1406-1410**: `rdi = CELLSTART` (slot `0x38`), `ebp = bigpos`, `rsi = nactive + 1`; to the
loop head 1411. -/
theorem dt_1406 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (bp : Option Nat) (bs : Nat) (V : BV) (m : MachineData)
    (hAd : AddrOk fun j => refineSgProg.toExecutable.addrOf j) (hF : Fixed t P)
    (hE : DtE1 t P σ first v2 v3 last bp bs V m) (hp : TailPre P σ first v2 v3 last) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1411 1555) ∧ ∃ V',
        DtFH t P first last (dtS σ v2 v3 last, bp, bs, v3 - 1) V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1406⟩ := by
  have hm := hE.dq.at_.mem
  have hrsp := hE.dq.at_.mach.rsp
  have hab := hE.dq.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hv3 := hp.v3l
  have hln := hp.ln
  have r1407 := hAd.ripA.r1407
  have hq := dt_qlt hp
  obtain ⟨F1, h1⟩ := b_load hm .work1
  rw [nausparse_width] at h1
  have h24 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width (V.fr .s24))) =
      BitVec.ofInt 32 (bpI bp) := by
    rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]; exact hE.s24
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, r1407]
    exact at_eq h1 rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [h24]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s38).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s38 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 56) = 56#64 from rfl]; rfl) rfl
  clear hX
  refine pk_ckpt fun s1 hs1 => ?_
  have hrbp : s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofInt 32 (bpI bp) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264]
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (σ.queue.size + 1) := by
    subst hs1
    have hx : BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rax.toNat) =
        BitVec.ofNat 64 (σ.queue.size + 1) := by
      show BitVec.signExtend 64 (BitVec.ofNat 32 m.regs.rax.toBitVec.toNat) = _
      rw [BitVec.ofNat_toNat, hE.rax]; exact pk_sext (by omega)
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.r13 = m.regs.r13 ∧
      s1.regs.r14 = m.regs.r14 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e1
  rw [← e4] at hm1 hab1
  have hdq := hE.dq.setfr .s38 _ (by decide) s1 hm1 hab1 e3 e1 e2 e6 e5 e8 e9
  have h28 : BitVec.ofInt 32 (setF V.fr RSF.s38 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.work1)))).toNat).toNat).toInt
      RSF.s28) = BitVec.ofNat 32 bs := by
    rw [setF_ne _ _ (by decide)]; exact hE.s28
  have h38 : BitVec.ofInt 64 (setF V.fr RSF.s38 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.work1)))).toNat).toNat).toInt
      RSF.s38) = P.p1 := by
    rw [setF_self, BitVec.ofInt_toInt]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_ofBytes_toBytes 64 8 rfl]
  have h10 : BitVec.ofInt 32 (setF V.fr RSF.s38 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.work1)))).toNat).toNat).toInt
      RSF.s10) = BitVec.ofNat 32 (last - 1) := by
    rw [setF_ne _ _ (by decide)]; exact hE.s10
  have hFR : FRegs P first last bp bs { V with fr := setF V.fr RSF.s38 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.work1)))).toNat).toNat).toInt } s1 :=
    ⟨hrbp, h28, h38, h10, by rw [e10]; exact hE.r13, by rw [e11]; exact hE.r14⟩
  have hrsi' : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (dtS σ v2 v3 last).queue.size := by
    rw [hrsi]; simp [RefineSt.push]
  have hFH : DtFH t P first last (dtS σ v2 v3 last, bp, bs, v3 - 1)
      { V with fr := setF V.fr RSF.s38 (BitVec.ofNat 64 (BitVec.ofNat 64
      (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (P.b NausparseF.work1)))).toNat).toNat).toInt } s1 :=
    ⟨hdq, hFR, by rw [e7]; exact hE.rbx, hrsi'⟩
  exact .done _ ⟨rfl, _, hFH⟩
end
end Track4.Sp.Fn.RefineSg
