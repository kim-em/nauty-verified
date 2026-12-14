import Track4.Sp.Fn.T3Triv.BSplD

/-!
# TPMC half B: the split's bookkeeping, the second singleton test, `ptn`, the code and the
queue slot (160-181)

`bq_160`: `v3 = v2 + 1`? (to 164 or 167). `TPU`: slot `0x24` bumped (memory only), `r8 =
&ACTIVE[nactive]`. `bq_167`: `ptn[v2 - 1] := level`, `r10 = MASH(r10, v2)`, the slot, then
`v2 - first > h`? (to 195, else 182).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- **160-163**: `v3 = v2 + 1`? -/
theorem bq_160 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s) (hvn : v2 + h ≤ P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m => ∃ V',
      TPQ t P st L w first v2 h V' m.data ∧
      m.data.regs.rbx = s.regs.rbx ∧ m.data.regs.r10 = s.regs.r10 ∧
      ((m.pc = tA 164 ∧ v2 + h = v2 + 1) ∨ (m.pc = tA 167 ∧ v2 + h ≠ v2 + 1)))
      ⟨s, tA 160⟩ := by
  have hn1 := hF.nm.nlt
  have hS2 := hS
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s3 hs3 => ?_
  have hdx3 : s3.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 + 1) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero,
      ofNat_toNat_bv, ofNat_toNat_u64, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt, hS2.rcx,
      show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from rfl]
    try bv_omega
  have hS3 : TPQ t P st L w first v2 h V s3 := by
    subst hs3; exact hS2.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g3 : s3.regs.rbx = s.regs.rbx ∧ s3.regs.r10 = s.regs.r10 := by subst hs3; exact ⟨rfl, rfl⟩
  clear hs3
  sym =>
  kstep 1
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hz : sf.zf = decide (v2 + h = v2 + 1) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, hdx3, hS3.rax]
    exact bq_zeq _ _ (by omega) (by omega)
  refine pk_ckpt fun s4 hs4 => ?_
  have hS4 : TPQ t P st L w first v2 h V s4 := by
    subst hs4; exact hS3.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have g4 : s4.regs.rbx = s3.regs.rbx ∧ s4.regs.r10 = s3.regs.r10 ∧ s4.status = sf := by
    subst hs4; exact ⟨rfl, rfl, rfl⟩
  clear hs4
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, g4.2.2, hz]
  by_cases e : v2 + h = v2 + 1
  · simp only [decide_eq_true e, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hS4, g4.1.trans g3.1, g4.2.1.trans g3.2,
      Or.inl ⟨rfl, e⟩⟩
  · simp only [decide_eq_false e, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨_, hS4, g4.1.trans g3.1, g4.2.1.trans g3.2,
      Or.inr ⟨rfl, e⟩⟩

/-- **182 / 195**: slot `0x24` bumped to `nactive + 1` (memory of `tlV24`), the rest as `TPC`
of the values `V`; `r8 = &ACTIVE[nactive]`. -/
structure TPU (t : MachineData) (P : RP) (st : RefineSt P.n) (L : Array Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) : Prop where
  mach : Mach t P s
  fr : FrOk t P V.fr
  mem : s.dmem =⋆ Body P { V with fr := setF V.fr .s24 ((w.queue.size + 1 : Nat) : Int) }
  rep : Rep P V w
  regs : LoopRegs P s
  s40 : BitVec.ofInt 64 (V.fr .s40) = P.p2
  r9 : s.regs.r9.toBitVec = P.p3
  rsi : s.regs.rsi.toBitVec = P.p4 + BitVec.ofNat 64 (4 * L.size)
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  mk2 : MkRelNT P.mc2 P.n V.mk2 V.st2 w.vmarks st.cellstart
  w4 : W4Rel V.w4 L
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 first
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 v2
  r8 : s.regs.r8.toBitVec = cellAddr 4 P.p2 w.queue.size

theorem TPU.mv {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {first v2 : Nat} {V : BV} {s s' : MachineData} (h : TPU t P st L w first v2 V s)
    (hmem : s'.dmem = s.dmem) (e : BS s' s) (hdi : s'.regs.rdi = s.regs.rdi)
    (hcx : s'.regs.rcx = s.regs.rcx) (h8 : s'.regs.r8 = s.regs.r8) :
    TPU t P st L w first v2 V s' :=
  ⟨⟨by rw [e.rsp]; exact h.mach.rsp, by rw [e.df]; exact h.mach.df,
      ⟨by rw [e.rom]; exact h.mach.rom.1, by rw [hmem]; exact h.mach.rom.2⟩⟩, h.fr,
    by rw [hmem]; exact h.mem, h.rep,
    ⟨by rw [e.r15]; exact h.regs.lab, by rw [e.r12]; exact h.regs.ptn, by rw [e.r11]; exact h.regs.level⟩,
    h.s40, by rw [e.r9]; exact h.r9, by rw [e.rsi]; exact h.rsi, by rw [e.r13]; exact h.r13,
    by rw [e.r14]; exact h.r14, by rw [e.rbp]; exact h.rbp, h.mk2, h.w4,
    by rw [hdi]; exact h.rdi, by rw [hcx]; exact h.rcx, by rw [h8]; exact h.r8⟩

/-- `TPU` -> `TPC` of `w.push x` after the word and the queue entry. -/
theorem TPU.fin {t : MachineData} {P : RP} {st : RefineSt P.n} {L : Array Nat} {w : RefineSt P.n}
    {first v2 : Nat} {V : BV} {s s' : MachineData} (h : TPU t P st L w first v2 V s) {x : Nat}
    (hx : x < P.n) (hmem : s'.dmem =⋆ Body P (tlVp V w.queue.size x))
    (hab : Absent sparseBit 512 s'.dmem) (e : BS s' s) :
    TPC t P st L (w.push x) (tlVp V w.queue.size x) s' :=
  ⟨⟨⟨by rw [e.rsp]; exact h.mach.rsp, by rw [e.df]; exact h.mach.df,
        ⟨by rw [e.rom]; exact h.mach.rom.1, hab⟩⟩, pk_frOk h.fr .s24 _ (by decide), hmem⟩,
      tl_rep_push h.rep hx,
      ⟨by rw [e.r15]; exact h.regs.lab, by rw [e.r12]; exact h.regs.ptn, by rw [e.r11]; exact h.regs.level⟩,
      by dsimp only; rw [setF_ne _ _ (by decide)]; exact h.s40,
      by rw [e.r9]; exact h.r9, by rw [e.rsi]; exact h.rsi, by rw [e.r13]; exact h.r13,
      by rw [e.r14]; exact h.r14, by rw [e.rbp]; exact h.rbp, h.mk2, h.w4⟩

theorem bq_sub64 (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 12000000 in
/-- **167-181**: `ptn[v2 - 1] := level`, the code, slot `0x24 := nactive + 1`,
`r8 = &ACTIVE[nactive]`; `v2 - first > h`? -/
theorem bq_167 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (L : Array Nat) (w : RefineSt P.n) (first v2 h : Nat) (V : BV) (s : MachineData)
    (hF : Fixed t P) (hS : TPQ t P st L w first v2 h V s)
    (h10 : s.regs.r10.toBitVec = BitVec.ofNat 64 w.longcode) (hlc : w.longcode < 32768)
    (hqn : w.queue.size < P.n) (hfv : first < v2) (hvh : v2 + h ≤ P.n)
    (hps : w.ptn.size = P.n) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      m.data.regs.rbx = s.regs.rbx ∧
      m.data.regs.r10.toBitVec = BitVec.ofNat 64 (tlw5 P.level first v2 h w).longcode ∧
      ((m.pc = tA 182 ∧ v2 - first ≤ h ∧
        TPU t P st L (tlw5 P.level first v2 h w) first v2 { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } m.data) ∨
      (m.pc = tA 195 ∧ ¬ v2 - first ≤ h ∧
        TPU t P st L (tlw5 P.level first v2 h w) first v2 { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } m.data)))
      ⟨s, tA 167⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hcx := hS.rcx
  have hdi := hS.rdi
  have hax := hS.rax
  obtain ⟨Fp, hFp⟩ := ptn_load hm (show v2 - 1 < P.n by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hC.regs.ptn, hcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_ptn_st hm hab (show v2 - 1 < P.n by omega) hX
    (by kaddr
        simp only [cellAddr, hC.regs.ptn, hcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
          show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
        bv_omega)
  clear hX
  rw [tc_st32 _ _ hC.regs.level hlv] at hm1
  sym =>
  kstep 1
  tactic =>
  rename_i vx fa
  have hvx : vx = BitVec.ofNat 64 (w.longcode ^^^ 0x6b1d) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64]
    rw [h10]; exact tb_xor _ hlc
  clear_value vx
  subst hvx
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have h101 : s1.regs.r10.toBitVec =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash w.longcode v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, hcx]
    exact bb_mash _ _
  have g1 : BS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = dm1 ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdi = s.regs.rdi ∧
      s1.regs.rcx = s.regs.rcx ∧ s1.regs.rax = s.regs.rax := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6⟩ := g2
  rw [← g2] at hm1 hab1
  rw [← g1.rsp] at hrsp
  obtain ⟨F24, hF24⟩ := fr_load hm1 .s24
  have h24 : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes RSF.s24.width
      (V.fr .s24)))) = BitVec.ofNat 64 w.queue.size := by
    rw [show RSF.s24.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hC.rep.nactive]
    exact pk_sext (by omega)
  have e40 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s40.width (V.fr .s40))) = P.p2 := by
    rw [show RSF.s40.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s40
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF24 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s40).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h24, e40]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have h82 : s2.regs.r8.toBitVec = cellAddr 4 P.p2 w.queue.size := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt]
    rw [tl_lea4v (by omega)]; rfl
  have hdx2 : s2.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (w.queue.size + 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, ofInt_zero64,
      ofInt_disp_zero, BitVec.add_zero, BitVec.zero_add, BitVec.ofInt_toInt,
      Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    have : w.queue.size < 2 ^ 31 := by omega
    bv_omega
  have k1 : BS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k2 : s2.dmem = s1.dmem ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdi = s1.regs.rdi ∧
      s2.regs.rcx = s1.regs.rcx ∧ s2.regs.rax = s1.regs.rax ∧ s2.regs.r10 = s1.regs.r10 := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨k2, k3, k4, k5, k6, k7⟩ := k2
  rw [← k2] at hm1 hab1
  rw [← k1.rsp] at hrsp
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
  rw [tc_st32 _ _ hdx2 (by omega)] at hm2
  refine pk_ckpt fun s3 hs3 => ?_
  have j1 : BS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have j2 : s3.dmem = dm2 ∧ s3.regs.rbx = s2.regs.rbx ∧ s3.regs.rdi = s2.regs.rdi ∧
      s3.regs.rcx = s2.regs.rcx ∧ s3.regs.rax = s2.regs.rax ∧ s3.regs.r10 = s2.regs.r10 ∧
      s3.regs.r8 = s2.regs.r8 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨j2, j3, j4, j5, j6, j7, j8⟩ := j2
  rw [← j2] at hm2 hab2
  have e3 := j1.tr (k1.tr g1)
  have hcx3 : s3.regs.rcx.toBitVec = BitVec.ofNat 64 v2 := by rw [j5, k5, g5]; exact hcx
  have hdi3 : s3.regs.rdi.toBitVec = BitVec.ofNat 64 first := by rw [j4, k4, g4]; exact hdi
  have hax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (v2 + h) := by rw [j6, k6, g6]; exact hax
  have hrep := tl_rep_hash (tl_rep_ptn hC.rep (show v2 - 1 < P.n by omega) hps hlv
    ((w.cellend.set! first (v2 - 1)).set! v2 (v2 + h - 1))) v2
  have hU : TPU t P st L (tlw5 P.level first v2 h w) first v2
      { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } s3 :=
    ⟨⟨by rw [e3.rsp]; exact hC.at_.mach.rsp, by rw [e3.df]; exact hC.at_.mach.df,
        ⟨by rw [e3.rom]; exact hC.at_.mach.rom.1, hab2⟩⟩, hC.at_.fr, hm2, hrep,
      ⟨by rw [e3.r15]; exact hC.regs.lab, by rw [e3.r12]; exact hC.regs.ptn,
        by rw [e3.r11]; exact hC.regs.level⟩,
      hC.s40, by rw [e3.r9]; exact hC.r9, by rw [e3.rsi]; exact hC.rsi, by rw [e3.r13]; exact hC.r13,
      by rw [e3.r14]; exact hC.r14, by rw [e3.rbp]; exact hC.rbp, hC.mk2, hC.w4,
      hdi3, hcx3, by rw [j8]; exact h82⟩
  have hr10 : s3.regs.r10.toBitVec = BitVec.ofNat 64 (tlw5 P.level first v2 h w).longcode := by
    rw [j7, k7]; exact h101
  have hbx3 : s3.regs.rbx = s.regs.rbx := j3.trans (k3.trans g3)
  sym =>
  kstep 4
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (h < v2 - first) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64, hcx3, hdi3, hax3,
      bq_sub64 _ _ (show v2 ≤ v2 + h by omega) (show v2 + h < 2 ^ 64 by omega),
      bq_sub64 _ _ (show first ≤ v2 by omega) (show v2 < 2 ^ 64 by omega),
      Nat.add_sub_cancel_left]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [Int.ofNat_lt]
  refine pk_ckpt fun s4 hs4 => ?_
  have hU4 : TPU t P st L (tlw5 P.level first v2 h w) first v2
      { V with ptn := upd V.ptn (v2 - 1) (P.level : Int) } s4 := by
    subst hs4; exact hU.mv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  have f4 : s4.status = sf ∧ s4.regs.rbx = s3.regs.rbx ∧ s4.regs.r10 = s3.regs.r10 := by
    subst hs4; exact ⟨rfl, rfl, rfl⟩
  clear hs4
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, f4.1, hcnd]
  by_cases hc : h < v2 - first
  · simp only [decide_eq_true hc, ↓reduceIte]
    exact .done _ ⟨f4.2.1.trans hbx3, by rw [f4.2.2]; exact hr10, Or.inr ⟨rfl, by omega, hU4⟩⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨f4.2.1.trans hbx3, by rw [f4.2.2]; exact hr10, Or.inl ⟨rfl, by omega, hU4⟩⟩

end Track4.Sp.Fn.T3Triv
