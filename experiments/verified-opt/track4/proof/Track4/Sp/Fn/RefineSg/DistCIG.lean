import Track4.Sp.Fn.RefineSg.DistCIF

/-!
# `InstSeg`, part G: the two-fragment push (1346-1351, 1355-1366)

`ia_1346`: queue `first` (`ADDELEMENT`, `ACTIVE[nactive++] = first`), `r13d = v3`, to 226.
`ia_1355`: queue `v2`, `r13d = last`, to 226.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `DM` after a push: slot `0x24`, `ACTIVE[q]`, the `active` word. -/
theorem DM.di_push {t : MachineData} {P : RP} {σ : RefineSt P.n} {V : BV} {m : MachineData}
    (h : DM t P σ V m) {x : Nat} (hx : x < P.n) (y : Int)
    (hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (σ.queue.size + 1)) (V' : BV)
    (hV' : V' = { V with
      fr := setF V.fr .s24 y
      w2 := upd V.w2 σ.queue.size (x : Int)
      aw := fun w => if w = x / 64 then V.aw (x / 64) ||| bitAt (x % 64) else V.aw w })
    (m' : MachineData) (hmem : m'.dmem =⋆ Body P V')
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df)
    (h12 : m'.regs.r12 = m.regs.r12) (h15 : m'.regs.r15 = m.regs.r15)
    (h8 : m'.regs.r8 = m.regs.r8) (hcx : m'.regs.rcx = m.regs.rcx) :
    DM t P (σ.push x) V' m' := by
  subst hV'
  refine ⟨⟨⟨by rw [hrsp]; exact h.at_.mach.rsp, by rw [hdf]; exact h.at_.mach.df,
      ⟨by rw [hrom]; exact h.at_.mach.rom.1, hab⟩⟩, pk_frOk h.at_.fr .s24 y (by decide), hmem⟩,
    ia_rep_push h.rep hx y hy, h.hits, ?_, h.lc,
    by rw [h12]; exact h.lab, by rw [h15]; exact h.act, by rw [h8]; exact h.level,
    by rw [hcx]; exact h.hitsp, ?_, ?_⟩
  · show BitVec.ofInt 64 (setF V.fr .s24 y .s08) = _; rw [setF_ne _ _ (by decide)]; exact h.code
  · show BitVec.ofInt 64 (setF V.fr .s24 y .s18) = _; rw [setF_ne _ _ (by decide)]; exact h.s18
  · show BitVec.ofInt 64 (setF V.fr .s24 y .s30) = _; rw [setF_ne _ _ (by decide)]; exact h.s30

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1346-1351**: queue `first`. -/
theorem ia_1346 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hI : DiI46 t P σ first v2 v3 last V m)
    (hfn : first < P.n) (hv3 : v3 ≤ P.n) (hq : σ.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
        DM t P (σ.push first) V' m'.data ∧
        m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 v3)
      ⟨m, refineSgProg.toExecutable.addrOf 1346⟩ := by
  have hT := hI.tt
  have hD := hT.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : σ.queue.size < P.c2 := Nat.lt_of_lt_of_le hq hF.c2
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : (BitVec.ofNat 32 m.regs.rax.toNat).toInt = y at hm1
  have hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (σ.queue.size + 1) := by
    rw [← hY, BitVec.ofInt_toInt]; exact ia_lo32 _ _ hT.rax
  clear hY
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hI.rsi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  have hX' : dm2 = Mem.storeInt dm1 (cellAddr 8 P.pact (first / 64)) 8
      (V.aw (first / 64) ||| bitAt (first % 64)).toInt := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr; first | exact hI.rsi | exact hI.rsi.symm | rw [hI.rsi]
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hI.rdx, hI.rdi]
  clear hX
  have hm2 := aw_store hm1 hiM (V.aw (first / 64) ||| bitAt (first % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (first / 64) ||| bitAt (first % 64)).toInt
  rw [← hX'] at hm2 hab2
  -- 1349: ACTIVE[q] = first
  have hr10 : m.regs.r10.toBitVec = cellAddr 4 P.p2 σ.queue.size := hT.r10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr; first | exact hr10 | exact hr10.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 σ.queue.size) 4 (first : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr; first | exact hr10 | exact hr10.symm
    · exact st32_val (by omega) _ hT.r13
  clear hX
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hX'.symm rfl
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hr13 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 v3 := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, hT.rbx]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm3 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e1
  rw [← e4] at hm3 hab3
  have hDM := hD.di_push hfn y hy _ rfl s1 hm3 hab3 e3 e1 e2 e6 e5 e7 e8
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hDM, hr13⟩

set_option maxHeartbeats 12000000 in
/-- **1355-1366**: queue `v2`. -/
theorem ia_1355 (t : MachineData) (P : RP) (σ : RefineSt P.n) (first v2 v3 last : Nat)
    (V : BV) (m : MachineData) (hF : Fixed t P) (hT : T1371 t P σ first v2 v3 last V m)
    (hv2 : v2 < P.n) (hq : σ.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 226 1555) ∧ ∃ V',
        DM t P (σ.push v2) V' m'.data ∧
        m'.data.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last)
      ⟨m, refineSgProg.toExecutable.addrOf 1355⟩ := by
  have hD := hT.dm
  have hm := hD.at_.mem
  have hrsp := hD.at_.mach.rsp
  have hab := hD.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : σ.queue.size < P.c2 := Nat.lt_of_lt_of_le hq hF.c2
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by (try kaddr); rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  generalize hY : (BitVec.ofNat 32 m.regs.rax.toNat).toInt = y at hm1
  have hy : BitVec.ofInt 32 y = BitVec.ofNat 32 (σ.queue.size + 1) := by
    rw [← hY, BitVec.ofInt_toInt]; exact ia_lo32 _ _ hT.rax
  clear hY
  sym =>
  kstep 2
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (v2 / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hT.rbp,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega)]
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact ia_and63 v2 _ hT.rbp
  have hr13 : s1.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 last := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32,
      Track4.Fn.RefineP.pk_sw3264, hT.r14]
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.r8 = m.regs.r8 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbp = m.regs.rbp ∧ s1.regs.r10 = m.regs.r10 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e1
  rw [← e4] at hm1 hab1
  refine ia_rom1363 _ (v2 % 64) (Nat.mod_lt _ (by decide)) (by rw [e3]; exact hD.at_.mach.rom.1)
    hab1 hrsi ?_
  -- 1364: active[v2 / 64] |= bit
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  have hAa : s1.regs.r15.toBitVec + BitVec.ofInt 64 (s1.regs.rdx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (v2 / 64) := by
    rw [e5, hD.act, hrdx, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [e5, hD.act, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [e5, hD.act, hrdx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words
      { V with fr := setF V.fr .s24 y }.aw (v2 / 64)))) ||| bitAt (v2 % 64)) =
      V.aw (v2 / 64) ||| bitAt (v2 % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm3 := aw_store hm1 hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab3 := hab1.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (v2 / 64)) 8
    (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt = dm3 at hm3 hab3 ⊢
  -- 1365: ACTIVE[q] = v2
  have hr10 : s1.regs.r10.toBitVec = cellAddr 4 P.p2 σ.queue.size := by
    rw [e10]; exact hT.r10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm3 hqc).choose_spec ?_
    kaddr; first | exact hr10 | exact hr10.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.p2 σ.queue.size) 4 (v2 : Int) := by
    rw [← hX]; refine ia_st_eq ?_ ?_
    · kaddr; first | exact hr10 | exact hr10.symm
    · rw [e9]; exact st32_val (by omega) _ hT.rbp
  clear hX
  obtain ⟨hm4, hab4⟩ := bw2_st hm3 hab3 hqc hX'.symm rfl
  refine pk_ckpt fun s2 hs2 => ?_
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm4 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.r8 = m.regs.r8 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.r13 = s1.regs.r13 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := f1
  rw [← f4] at hm4 hab4
  have hDM := hD.di_push hv2 y hy _ rfl s2 hm4 hab4 f3 f1 f2 f6 f5 f7 f8
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hDM, by rw [f9]; exact hr13⟩

end

end Track4.Sp.Fn.RefineSg
