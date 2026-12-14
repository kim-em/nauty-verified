import Track4.Sp.Fn.T3Triv.BSplC

/-!
# TPMC half B: the split's bookkeeping, `numcells` and the first singleton test (152-159)

`TPQ w first v2 h` (from 152 on): `rdi = first`, `rcx = v2`, `rax = v3 = v2 + h`.
`bq_152`: `++*numcells`; `v2 = first + 1`? (to 157 or 160). `bq_157`:
`CELLSTART[lab[first]] := n`.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

/-- **152** on: the write-back done, model `w`; `v3 = v2 + h`. -/
structure TPQ (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st L w V s
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 first
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v2
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + h)

theorem TPQ.mv {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {first v2 h : Nat} {V : BV} {s s' : MachineData} (hS : TPQ t P st L w first v2 h V s)
    (hmem : s'.dmem = s.dmem) (e : BS s' s) (hdi : s'.regs.rdi = s.regs.rdi)
    (hcx : s'.regs.rcx = s.regs.rcx) (hax : s'.regs.rax = s.regs.rax) :
    TPQ t P st L w first v2 h V s' :=
  ⟨hS.c.cs hmem e, by rw [hdi]; exact hS.rdi, by rw [hcx]; exact hS.rcx, by rw [hax]; exact hS.rax⟩

theorem TPQ.re {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {first v2 h : Nat} {V : BV} {s : MachineData} (hS : TPQ t P st L w first v2 h V s)
    {w' : RefineSt P.n} {V' : BV} {s' : MachineData} (hmem : s'.dmem =⋆ Body P V')
    (hab : Absent sparseBit 512 s'.dmem) (e : BS s' s) (hfr : FrOk t P V'.fr) (hrep : Rep P V' w')
    (h40 : V'.fr .s40 = V.fr .s40) (hst2 : V'.st2 = V.st2) (hmk2 : V'.mk2 = V.mk2)
    (hvm : w'.vmarks = w.vmarks) (hw4 : V'.w4 = V.w4) (hdi : s'.regs.rdi = s.regs.rdi)
    (hcx : s'.regs.rcx = s.regs.rcx) (hax : s'.regs.rax = s.regs.rax) :
    TPQ t P st L w' first v2 h V' s' :=
  ⟨hS.c.re hmem hab e hfr hrep h40 hst2 hmk2 hvm hw4, by rw [hdi]; exact hS.rdi,
    by rw [hcx]; exact hS.rcx, by rw [hax]; exact hS.rax⟩

set_option maxHeartbeats 8000000 in
/-- **152-156**: `++*numcells`; `v2 = first + 1`? -/
theorem bq_152 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s) (hvn : v2 + h ≤ P.n)
    (hfn : first < P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => ∃ V',
      TPQ t P st L { w with numcells := w.numcells + 1 } first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10 ∧
      ((m.pc = tA 157 ∧ v2 = first + 1) ∨ (m.pc = tA 160 ∧ v2 ≠ first + 1)))
      ⟨s, tA 152⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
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
  have e2 : BS s2 s := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rbx = s.regs.rbx ∧ s2.regs.rdi = s.regs.rdi ∧
      s2.regs.r10 = s.regs.r10 ∧ s2.regs.rcx = s.regs.rcx ∧ s2.regs.rax = s.regs.rax := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f2
  rw [← f1] at hm1 hab1
  have hS2 : TPQ t P st L { w with numcells := w.numcells + 1 } first v2 h
      { V with nc := V.nc + 1 } s2 :=
    hS.re hm1 hab1 e2 hC.at_.fr (tl_rep_nc hC.rep) rfl rfl rfl rfl rfl f3 f5 f6
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s3 hs3 => ?_
  have hdx3 : s3.regs.rdx.toBitVec = BitVec.ofNat 64 (first + 1) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero,
      ofNat_toNat_bv, ofNat_toNat_u64, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, hS2.rdi,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    try bv_omega
  have hS3 : TPQ t P st L { w with numcells := w.numcells + 1 } first v2 h
      { V with nc := V.nc + 1 } s3 := by
    subst hs3; exact hS2.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g3 : s3.regs.rbx = s2.regs.rbx ∧ s3.regs.r10 = s2.regs.r10 := by subst hs3; exact ⟨rfl, rfl⟩
  clear hs3
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (v2 = first + 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, hdx3, hS3.rcx]
    exact bq_zeq _ _ (by omega) (by omega)
  refine pk_ckpt fun s4 hs4 => ?_
  have hS4 : TPQ t P st L { w with numcells := w.numcells + 1 } first v2 h
      { V with nc := V.nc + 1 } s4 := by
    subst hs4; exact hS3.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g4 : s4.regs.rbx = s3.regs.rbx ∧ s4.regs.r10 = s3.regs.r10 ∧ s4.status = sf := by
    subst hs4; exact ⟨rfl, rfl, rfl⟩
  clear hs4
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g4.2.2, hz]
  by_cases e : v2 = first + 1
  · simp only [decide_eq_true e, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hS4, g4.1.trans (g3.1.trans f2), g4.2.1.trans (g3.2.trans f4),
      Or.inl ⟨rfl, e⟩⟩
  · simp only [decide_eq_false e, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hS4, g4.1.trans (g3.1.trans f2), g4.2.1.trans (g3.2.trans f4),
      Or.inr ⟨rfl, e⟩⟩

set_option maxHeartbeats 8000000 in
/-- **157-159**: `CELLSTART[lab[first]] := n`. -/
theorem bq_157 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s)
    (hfn : first < P.n) (hlx : w.lab[first]! < P.n) (hcs : w.cellstart.size = P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 160 ∧ ∃ V',
      TPQ t P st L { w with cellstart := w.cellstart.set! w.lab[first]! P.n } first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10)
      ⟨s, tA 157⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hcs' := hcs
  have hlab : V.lab first = (w.lab[first]! : Int) := hC.rep.lab first hfn
  have hrep := tl_rep_cs hC.rep hlx hcs P.n
  generalize hx : w.lab[first]! = x at hlab hlx hrep
  have hx1 : x < P.c1 := by have := hF.c1; omega
  obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm
  obtain ⟨Fl, hFl⟩ := lab_load hm hfn
  have el := tl_ldsx hlab (by omega)
  have hix := hS.rdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hix, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFN ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el, hbv]
  refine pk_ckpt fun s3 hs3 => ?_
  have h83 : s3.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs3
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      pk_ofInt32_nat]
  have hdx3 : s3.regs.rdx.toBitVec = BitVec.ofNat 64 x := by subst hs3; rfl
  have e3 : BS s3 s := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f3 : s3.dmem = s.dmem ∧ s3.regs.rbx = s.regs.rbx ∧ s3.regs.rdi = s.regs.rdi ∧
      s3.regs.r10 = s.regs.r10 ∧ s3.regs.rcx = s.regs.rcx ∧ s3.regs.rax = s.regs.rax := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f3
  rw [← f1] at hm hab
  have hbp3 : s3.regs.rbp.toBitVec = P.p1 := by rw [e3.rbp]; exact hC.rbp
  obtain ⟨Fs, hFs⟩ := w1_load hm hx1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr; simp only [cellAddr, hbp3, hdx3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm3, hab3⟩ := tl_w1_st hm hab hx1 hX
    (by kaddr; simp only [cellAddr, hbp3, hdx3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ h83 (by omega)] at hm3
  refine pk_ckpt fun s4 hs4 => ?_
  have e4 : BS s4 s3 := by subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f4 : s4.dmem = dm1 ∧ s4.regs.rbx = s3.regs.rbx ∧ s4.regs.rdi = s3.regs.rdi ∧
      s4.regs.r10 = s3.regs.r10 ∧ s4.regs.rcx = s3.regs.rcx ∧ s4.regs.rax = s3.regs.rax := by
    subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs4
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := f4
  rw [← j1] at hm3 hab3
  exact .done _ ⟨rfl, _, hS.re hm3 hab3 (e4.tr e3) hC.at_.fr hrep rfl rfl rfl rfl rfl
    (j3.trans f3) (j5.trans f5) (j6.trans f6), j2.trans f2, j4.trans f4⟩

set_option maxHeartbeats 8000000 in
/-- **164-166**: `CELLSTART[lab[v2]] := n`. -/
theorem bq_164 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s)
    (hfn : v2 < P.n) (hlx : w.lab[v2]! < P.n) (hcs : w.cellstart.size = P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 167 ∧ ∃ V',
      TPQ t P st L { w with cellstart := w.cellstart.set! w.lab[v2]! P.n } first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10)
      ⟨s, tA 164⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hcs' := hcs
  have hlab : V.lab v2 = (w.lab[v2]! : Int) := hC.rep.lab v2 hfn
  have hrep := tl_rep_cs hC.rep hlx hcs P.n
  generalize hx : w.lab[v2]! = x at hlab hlx hrep
  have hx1 : x < P.c1 := by have := hF.c1; omega
  obtain ⟨bsN, FN, hbl, hbv, hFN⟩ := pk_n_load hm
  obtain ⟨Fl, hFl⟩ := lab_load hm hfn
  have el := tl_ldsx hlab (by omega)
  have hix := hS.rcx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hix, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFN ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el, hbv]
  refine pk_ckpt fun s3 hs3 => ?_
  have h83 : s3.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n := by
    subst hs3
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      pk_ofInt32_nat]
  have hdx3 : s3.regs.rdx.toBitVec = BitVec.ofNat 64 x := by subst hs3; rfl
  have e3 : BS s3 s := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f3 : s3.dmem = s.dmem ∧ s3.regs.rbx = s.regs.rbx ∧ s3.regs.rdi = s.regs.rdi ∧
      s3.regs.r10 = s.regs.r10 ∧ s3.regs.rcx = s.regs.rcx ∧ s3.regs.rax = s.regs.rax := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f3
  rw [← f1] at hm hab
  have hbp3 : s3.regs.rbp.toBitVec = P.p1 := by rw [e3.rbp]; exact hC.rbp
  obtain ⟨Fs, hFs⟩ := w1_load hm hx1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr; simp only [cellAddr, hbp3, hdx3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm3, hab3⟩ := tl_w1_st hm hab hx1 hX
    (by kaddr; simp only [cellAddr, hbp3, hdx3, RP.p1, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ h83 (by omega)] at hm3
  refine pk_ckpt fun s4 hs4 => ?_
  have e4 : BS s4 s3 := by subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f4 : s4.dmem = dm1 ∧ s4.regs.rbx = s3.regs.rbx ∧ s4.regs.rdi = s3.regs.rdi ∧
      s4.regs.r10 = s3.regs.r10 ∧ s4.regs.rcx = s3.regs.rcx ∧ s4.regs.rax = s3.regs.rax := by
    subst hs4; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs4
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := f4
  rw [← j1] at hm3 hab3
  exact .done _ ⟨rfl, _, hS.re hm3 hab3 (e4.tr e3) hC.at_.fr hrep rfl rfl rfl rfl rfl
    (j3.trans f3) (j5.trans f5) (j6.trans f6), j2.trans f2, j4.trans f4⟩

end Track4.Sp.Fn.T3Triv
