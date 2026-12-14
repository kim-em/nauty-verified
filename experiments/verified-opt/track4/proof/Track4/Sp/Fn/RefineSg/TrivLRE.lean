import Track4.Sp.Fn.RefineSg.TrivLRD

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: `numcells` and the singleton starts (906-921)

`tl_906`: `++*numcells`. `tl_908`: `v2 = first + 1` -> `CELLSTART[lab[first]] := n`.
`tl_915`: `v3 = v2 + 1` -> `CELLSTART[lab[v2]] := n`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_bytes32 (x : Int) : Int.toBytes 4 ((BitVec.ofInt 32 x).toInt) = Int.toBytes 4 x := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x).toInt), ← Int.toBytes_emod 4 x]
  congr 1
  rw [BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

/-- `store_sep` for a state whose memory is `m` up to defeq. -/
theorem tl_store_sep {m : Mem 64} (s : MachineData) (addr : BitVec 64) (w : Width) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : Mem 64 → Prop) (hd : s.dmem = m)
    (h_mem : m =⋆ Eq (bs.At addr) ⋆ R) (h_len : bs.length = w.bytes) :
    MachineData.store s addr v ret =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := Mem.storeInt m addr w.bytes v.toInt }) := by
  subst hd; exact store_sep s addr w v ret bs R h_mem h_len

theorem tl_body_nc {P : RP} {V : BV} {v w : Int} (h : Int.toBytes 4 v = Int.toBytes 4 w) :
    Body P { V with nc := v } = Body P { V with nc := w } := by
  rw [body_focus _ _ 6 (by decide), body_focus _ _ 6 (by decide)]
  show (cell 4 P.pnc v ⋆ _) = (cell 4 P.pnc w ⋆ _)
  rw [cell, cell, h]
  simp only [rest_nc]

theorem tl_rep_nc {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) :
    Rep P { V with nc := V.nc + 1 } { s with numcells := s.numcells + 1 } := by
  refine ⟨h.lab, h.ptn, ?_, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, h.ptnSmall⟩
  show V.nc + 1 = ((s.numcells + 1 : Nat) : Int)
  rw [h.nc]; push_cast; rfl

/-- `TLQ` after stores (same frame), model `w'`. -/
theorem TLQ.re {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n}
    {first v2 h : Nat} {V : BV} {s : MachineData} (hS : TLQ t P L q w first v2 h V s)
    {w' : RefineSt P.n} {V' : BV} {s' : MachineData}
    (hmem : s'.dmem =⋆ Body P V') (hab : Absent sparseBit 512 s'.dmem) (e : TLS s' s)
    (hbx : s'.regs.rbx = s.regs.rbx) (hdx : s'.regs.rdx = s.regs.rdx) (h8 : s'.regs.r8 = s.regs.r8)
    (h10 : s'.regs.r10 = s.regs.r10) (hfr : V'.fr = V.fr) (hrep : Rep P V' w')
    (hst2 : V'.st2 = V.st2) (hmk2 : V'.mk2 = V.mk2) (hw4 : V'.w4 = V.w4)
    (hvm : w'.vmarks = w.vmarks) (hlc : w'.longcode = w.longcode) :
    TLQ t P L q w' first v2 h V' s' :=
  ⟨hS.c.re hmem hab e.rom e.df e.rsp e.r15 e.r12 e.r11 e.r9 e.r13 e.r14 e.rbp (hfr ▸ hS.c.at_.fr) hrep
      (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) hst2 hmk2 hvm hw4,
    by rw [hfr, hlc]; exact hS.s08, by rw [hlc]; exact hS.lc, by rw [hfr]; exact hS.s28,
    by rw [hfr]; exact hS.s18, by rw [hfr]; exact hS.s40, by rw [hbx]; exact hS.rbx,
    by rw [hdx]; exact hS.rdx, by rw [h8]; exact hS.r8, by rw [h10]; exact hS.r10⟩

/-- The starts after the first singleton test. -/
def tlst1 {n : Nat} (w : RefineSt n) (first v2 : Nat) : Array Nat :=
  if (v2 == first + 1) = true then w.cellstart.set! w.lab[first]! n else w.cellstart

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **906-907**: `++*numcells`. -/
theorem tl_906 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1)) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 908 ∧
        TLQ t P L q { w with numcells := w.numcells + 1 } first v2 h { V with nc := V.nc + 1 } m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
      ⟨s, refineSgProg.toExecutable.addrOf 906⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have h60 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s60.width (V.fr .s60))) = P.pnc := by
    rw [show RSF.s60.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.at_.fr.nc
  obtain ⟨F60, hF60⟩ := fr_load hm .s60
  have hnc := nc_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF60 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 96) = 96#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h60]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hnc ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have ev : 1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc)) = BitVec.ofInt 32 (V.nc + 1) := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_add, BitVec.add_comm]; rfl
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ev]
  rw [tl_store_sep (hd := ?hd) (h_mem := at_eq hnc ?ea) (h_len := Int.toBytes_length _ _)]
  case hd => rfl
  case ea => kaddr
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  generalize hA : BitVec.setWidth 64 _ = A at hX
  have eA : A = P.pnc := by rw [← hA]; kaddr
  subst eA
  have hm1 : dm1 =⋆ Body P { V with nc := V.nc + 1 } := by
    rw [← tl_body_nc (tl_bytes32 (V.nc + 1)), ← hX]; exact nc_store hm _
  have hab1 : Track4.Absent sparseBit 512 dm1 := by
    rw [← hX]; exact hab.store hnc (Int.toBytes_length _ _) _
  clear hX
  refine pk_ckpt fun s2 hs2 => ?_
  have e2 : TLS s2 s := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rbx = s.regs.rbx ∧ s2.regs.rdx = s.regs.rdx ∧
      s2.regs.r8 = s.regs.r8 ∧ s2.regs.r10 = s.regs.r10 ∧ s2.regs.rcx = s.regs.rcx := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f2
  rw [← f1] at hm1 hab1
  exact .done _ ⟨rfl, hS.re hm1 hab1 e2 f2 f3 f4 f5 rfl (tl_rep_nc hC.rep) rfl rfl rfl rfl rfl,
    by rw [f6]; exact hcx⟩

set_option maxHeartbeats 8000000 in
/-- **908-914**: `v2 = first + 1` -> `CELLSTART[lab[first]] := n`. -/
theorem tl_908 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s)
    (hcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
    (hfn : first < P.n) (hlx : w.lab[first]! < P.n) (hcs : w.cellstart.size = P.n)
    (hv : v2 < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 915 ∧ ∃ V',
        TLQ t P L q { w with cellstart := tlst1 w first v2 } first v2 h V' m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 + h - 1))
      ⟨s, refineSgProg.toExecutable.addrOf 908⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hdx := hS.rdx
  have hbx := hS.rbx
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hax1 : s1.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (first + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt,
      Track4.Fn.RefineP.pk_sw3264, hbx, show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    have : first < 2 ^ 31 := by omega
    bv_omega
  have hS1 : TLQ t P L q w first v2 h V s1 := by
    subst hs1; exact hS.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have g1 : s1.regs.rcx = s.regs.rcx ∧ s1.regs.rdx = s.regs.rdx := by subst hs1; exact ⟨rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2⟩ := g1
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (v2 = first + 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, pk_lo32, g2, hdx, hax1, cond_z32]
    by_cases e : v2 = first + 1
    · simp [e]
    · rw [decide_eq_false e, decide_eq_false]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
  refine pk_ckpt fun s2 hs2 => ?_
  have hS2 : TLQ t P L q w first v2 h V s2 := by
    subst hs2; exact hS1.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  have k1 : s2.status = sf ∧ s2.regs.rcx = s.regs.rcx := by
    subst hs2; exact ⟨rfl, g1⟩
  clear hs2
  obtain ⟨k1, k2⟩ := k1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, k1, hz]
  by_cases e : v2 = first + 1
  · simp only [decide_eq_true e, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ec : tlst1 w first v2 = w.cellstart.set! w.lab[first]! P.n := by simp [tlst1, e]
    rw [ec]
    have hC2 := hS2.c
    have hm2 := hC2.at_.mem
    have hab2 := hC2.at_.mach.rom.2
    have hrsp2 := hC2.at_.mach.rsp
    have hlab : V.lab first = (w.lab[first]! : Int) := hC2.rep.lab first hfn
    generalize hx : w.lab[first]! = x at hlab hlx
    have hx1 : x < P.c1 := by have := hF.c1; omega
    have e28 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s28.width (V.fr .s28))) =
        BitVec.ofNat 64 first := by
      rw [show RSF.s28.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hS2.s28
    obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm2
    obtain ⟨Fl, hFl⟩ := lab_load hm2 hfn
    have el := tl_ldsx hlab (by omega)
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load hm2 .s28).choose_spec ?_
      kaddr; rw [hrsp2, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFN ?_
      kaddr; rw [hrsp2, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
    case h_len => exact hbl
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e28, hbv]
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      kaddr; simp only [cellAddr, hC2.regs.lab, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
    refine pk_ckpt fun s3 hs3 => ?_
    have hsi3 : s3.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
      subst hs3
      simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
        pk_ofInt32_nat]
    have hax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 x := by subst hs3; rfl
    have e3 : TLS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f3 : s3.dmem = s2.dmem ∧ s3.regs.rbx = s2.regs.rbx ∧ s3.regs.rdx = s2.regs.rdx ∧
        s3.regs.r8 = s2.regs.r8 ∧ s3.regs.r10 = s2.regs.r10 ∧ s3.regs.rcx = s2.regs.rcx := by
      subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs3
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f3
    rw [← f1] at hm2 hab2
    have hbp3 : s3.regs.rbp.toBitVec = P.p1 := by rw [e3.rbp]; exact hC2.rbp
    obtain ⟨Fs, hFs⟩ := w1_load hm2 hx1
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFs ?_
      kaddr; simp only [cellAddr, hbp3, hax3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm3, hab3⟩ := tl_w1_st hm2 hab2 hx1 hX
      (by kaddr; simp only [cellAddr, hbp3, hax3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
          try bv_omega)
    clear hX
    rw [tc_st32 _ _ hsi3 (by omega)] at hm3
    refine pk_ckpt fun s4 hs4 => ?_
    have e4 : TLS s4 s3 := by subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f4 : s4.dmem = dm1 ∧ s4.regs.rbx = s3.regs.rbx ∧ s4.regs.rdx = s3.regs.rdx ∧
        s4.regs.r8 = s3.regs.r8 ∧ s4.regs.r10 = s3.regs.r10 ∧ s4.regs.rcx = s3.regs.rcx := by
      subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs4
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := f4
    rw [← j1] at hm3 hab3
    have hrep := tl_rep_cs hC2.rep hlx hcs P.n
    exact .done _ ⟨rfl, _, hS2.re hm3 hab3 (e4.tr e3) (j2.trans f2) (j3.trans f3) (j4.trans f4)
      (j5.trans f5) rfl hrep rfl rfl rfl rfl rfl, by rw [j6, f6, k2]; exact hcx⟩
  · simp only [decide_eq_false e, Bool.not_false, ↓reduceIte]
    have ec : tlst1 w first v2 = w.cellstart := by simp [tlst1, e]
    rw [ec]
    exact .done _ ⟨rfl, V, hS2, by rw [k2]; exact hcx⟩

end

end Track4.Sp.Fn.RefineSg
