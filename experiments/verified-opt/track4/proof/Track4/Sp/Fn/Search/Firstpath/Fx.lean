import Track4.Sp.Fn.Search.Firstpath.BkCall

/-!
# `firstpathnode0`: `ADDELEMENT(fixedpts, tv)` and `cosetindex = tv` (index 163 to 171)

* `seg_fx0`: `r9 = tv / 64`, `edx = tv % 64`, `rsi = ptn`, `rax = fixedpts`, the store
  `cosetindex = tv`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)
open NautyVerified.Spec (SetRep bitAt)

/-- Everything `NautyStatics` holds besides `fixedpts`' first `M` words. -/
def FxQ0 {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      SgAt S.g S.gl ctx) ⋆ (WorkAt S ⋆ TcChainAt S.M chain))))

/-- `FxQ0` and the words of `fixedpts` past the first `M`. -/
def FxQ {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  Owned (8 * (S.capF - S.M)) (cellAddr 8 S.pF S.M) ⋆ FxQ0 S ctx st pre nsp chain

theorem statics_fx_eq {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (R : Mem 64 → Prop) :
    (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
    SetCap S.pF S.M S.capF st.fixedpts ⋆ (FxQ0 S ctx st pre nsp chain ⋆ R) := by
  unfold ArraysAt FxQ0
  ac_rfl

/-- **The statics, with `fixedpts`' words in front**, and put back with any other `fixedpts`. -/
theorem statics_fx {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧ ∃ ws : Nat → BitVec 64, SetRep ws S.M st.fixedpts ∧
      (m =⋆ CellsAt 8 S.pF (words ws) S.M ⋆ (FxQ S ctx st pre nsp chain ⋆ R)) ∧
      ∀ (fx : VSet n) (ws' : Nat → BitVec 64) (R' : Mem 64 → Prop) (m' : Mem 64),
        SetRep ws' S.M fx →
        (m' =⋆ CellsAt 8 S.pF (words ws') S.M ⋆ (FxQ S ctx st pre nsp chain ⋆ R')) →
        m' =⋆ NautyStatics S ctx { st with fixedpts := fx } pre nsp chain ⋆ R' := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure, statics_fx_eq] at h
  obtain ⟨hi, hok, h⟩ := h
  unfold SetCap at h
  rw [sep_ex] at h
  obtain ⟨ws, h⟩ := h
  rw [sep_pure] at h
  obtain ⟨hrep, h⟩ := h
  unfold ArrCap at h
  refine ⟨hi, hok, ws, hrep, fp_conv (by unfold FxQ; ac_rfl) h, ?_⟩
  intro fx ws' R' m' hrep' h'
  unfold NautyStatics
  rw [sep_pure, sep_pure, statics_fx_eq]
  refine ⟨{ hi with }, hok, ?_⟩
  unfold SetCap
  rw [sep_ex]
  refine ⟨ws', ?_⟩
  rw [sep_pure]
  refine ⟨hrep', ?_⟩
  unfold ArrCap
  exact fp_conv (by unfold FxQ; ac_rfl) h'

section F0
attribute [local instance] chunk020_layout

theorem c20a168 : chunk020.toExecutable.addrOf 168 = 0x4032a1 := by decide
theorem c20a170 : chunk020.toExecutable.addrOf 170 = 0x4032ab := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 163 to 171**: the fixed-point word's index and bit position, `fixedpts`, and the store
`cosetindex = tv`. -/
theorem seg_fx0 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 tv)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 171 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.r14 ∧
      t.data.regs.rdx.toBitVec = BitVec.ofNat 64 (tv % 64) ∧
      t.data.regs.r9.toBitVec = BitVec.ofNat 64 (tv / 64) ∧
      t.data.regs.rax.toBitVec = S.pF ∧
      Body E b (NautyStatics S ctx { st with cosetindex := tv } pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 163⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hsi := (NautyStatics.open hm1).1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .fixedpts
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .cosetindex
  sym =>
  kstep 3
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a168]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a170]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have htv' : s.regs.r12.toNat = tv := by
    show s.regs.r12.toBitVec.toNat = tv
    rw [hr12, BitVec.toNat_ofNat]; omega
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hsi' : SInv { st with cosetindex := tv } := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsi.scalars
    exact { hsi with scalars := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, by simp only; omega⟩ }
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with cosetindex := tv } pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    refine storeInt_val (v' := ((tv : Nat) : Int)) ?_ ?_
    · rw [htv', toInt_ofNat32 (by omega)]
    · simp only [address_size, rip_addr, c20a170]
      exact store_at (by decide) (NautyStatics.store hm1 .cosetindex _ hsi'
        (fun fr => ⟨fr, bssOf_setF_cosetindex tv⟩) rfl)
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, fp_conv (by ac_rfl) hm2⟩
  · simp (config := { zetaDelta := true }) only [htv', Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 tv)).toNat >>> 0 = tv by simp; omega, show (63#32) = BitVec.ofNat 32 63 from rfl,
      and63_ofNat32]
    exact Track4.Sp.Fn.Fmptn.setW_ofNat32 (by omega)
  · simp (config := { zetaDelta := true }) only [htv', Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [setWidth_setWidth32, setWidth_setWidth32, sar6_ofNat32 (by omega)]
    exact Track4.Sp.Fn.signExtend_ofNat32 (by omega)
  · rw [show nautyR.width .fixedpts = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _

end F0

/-- The address of `0x411620(,%rdx,8)` for `rdx = j < 64`: nauty.c's `bit[j]`. -/
theorem nautyBit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4265504) = cellAddr 8 nautyBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4265504 = 4265504 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4265504 : Int) = 4265504#64 from rfl]
  bv_omega

section F1
attribute [local instance] chunk020_layout
use_load_rom

/-- **Index 171**: `r11 = bit[tv % 64]` from `.rodata`. -/
theorem seg_fx1 (s : MachineData) (tv : Nat) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (tv % 64))
    (hT : Tabs s) {P : MachineState → Prop}
    (hK : Eventually (step1 chunk020.toExecutable) P
      ⟨{ s with regs := { s.regs with r11 := ⟨bitAt (tv % 64)⟩ } }, chunk020.toExecutable.addrOf 172⟩) :
    Eventually (step1 chunk020.toExecutable) P ⟨s, chunk020.toExecutable.addrOf 171⟩ := by
  replace hK := Track4.Sp.Fn.Fmptn.Hide.mk hK
  have hj : tv % 64 < 64 := Nat.mod_lt _ (by omega)
  have habs := hT.1.2
  have hbit : RomCells 8 nautyBit bitU 64 s.rom := hT.1.1 ▸ sparse_nautyBit
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautyBit_addr hj]
    exact loadInt_none (by decide) (habs (8 * (tv % 64)) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, hrdx, BitVec.setWidth_eq]
    rw [nautyBit_addr hj]
    exact hbit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hK.out

end F1

section F2
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 172 to 177**: `fixedpts[tv / 64] |= bit[tv % 64]`, then `pop %rdi; pop %r8` (the pad and
the pushed `m` of the `breakout` call). -/
theorem seg_fx2 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n) (hED : 152 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 16)
    (hrax : s.regs.rax.toBitVec = S.pF) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (tv / 64))
    (hr11 : s.regs.r11.toBitVec = bitAt (tv % 64))
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 177 ∧
      t.data.regs.rsp.toBitVec = E.a ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.rsi ∧ t.data.regs.r11 = s.regs.r11 ∧
      t.data.regs.r9.toBitVec = BitVec.ofNat 64 (8 * (tv / 64)) ∧
      Body E b (NautyStatics S ctx { st with fixedpts := st.fixedpts.insert tv } pre nsp chain ⋆ Y)
        t.data)
      ⟨s, chunk020.toExecutable.addrOf 172⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨hsi, hS, ws, hws, hm2, hback⟩ := statics_fx hm1
  have hnl := hS.nlt
  have hnM := hS.nM
  have hw : tv / 64 < S.M := by omega
  obtain ⟨F, hl⟩ := CellsAt.load hm2 hw
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show (3 : Nat) < 64 from by decide, show ((3 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  have ha : s.regs.rax.toBitVec + s.regs.r9.toBitVec <<< 3 = cellAddr 8 S.pF (tv / 64) := by
    rw [hrax, hr9, cellAddr, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    omega
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine sep_at hl ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero,
      BitVec.add_comm, ha]
    try simp only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at hl ?_
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero,
      BitVec.add_comm, ha]
    try simp only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i va _ vor _ _
  have hva : va = cellAddr 8 S.pF (tv / 64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.add_comm, ha]
  have hv : vor = ws (tv / 64) ||| bitAt (tv % 64) := by
    simp (config := { zetaDelta := true }) only [words, hr11]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value va vor
  subst hva hv
  have hm3 := CellsAt.addW hm2 hw
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 S.pF (tv / 64)) 8
      (ws (tv / 64) ||| bitAt (tv % 64)).toInt := by
    rw [← hdm]
    refine Track4.Sp.Fn.Breakout.storeInt_congr ?_ rfl
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
    simp only [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt]
  rw [← hdm'] at hm3
  clear hdm hdm'
  have hm4 := hback _ _ _ _ (Track4.Sp.setRep_addW hws htv) hm3
  have hm5 : dm =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx
      { st with fixedpts := st.fixedpts.insert tv } pre nsp chain ⋆ Y)) := fp_conv (by ac_rfl) hm4
  have hm6 := hm5
  rw [body_call E 8 0 (by omega) hED'] at hm6
  obtain ⟨bs1, hl1, h1⟩ := owned_pull hm6
  obtain ⟨bs2, hl2, h2⟩ := owned_pull (fp_conv (Y := Owned 8 (E.a - BitVec.ofNat 64 8) ⋆
    (Owned 8 (E.a - BitVec.ofNat 64 (8 + 8)) ⋆ (Reserve 0 (E.a - BitVec.ofNat 64 (8 + 8)) ⋆
    (Low E 8 0 ⋆ ((frameR E.a).At b ⋆ (NautyStatics S ctx
      { st with fixedpts := st.fixedpts.insert tv } pre nsp chain ⋆ Y))))))
    (by ac_rfl) hm6)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h1 (by simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try bv_omega)
  case h_len => exact hl1
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]; try bv_omega)
  case h_len => exact hl2
  kstep 0
  tactic =>
  refine .done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hm5⟩
  · simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  · dsimp only
    rw [hr9, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    omega

end F2

section F3
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 177 to 185**: the child's arguments (`rdi = lab`, `edx = level + 1`,
`ecx = numcells + 1`, `r8 = tcnode_this`), `bit` and the word offset saved in the slots `s30`
and `s28`, and the branch on `tv == tv1` (to the `firstpathnode0` call at 335, else the
`othernode0` call at 186). -/
theorem seg_fx3 (E : Env) (b : FP → Int) (s : MachineData) (X : Mem 64 → Prop)
    (tv tv1 level ncv : Nat) (htv : tv < 2 ^ 31) (htv1 : tv1 < 2 ^ 31) (hl : level < 2 ^ 30)
    (hnc : ncv < 2 ^ 30)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 tv)
    (hb8 : b .v08 = tv1) (hbnc : b .nc = ncv) (hblv : b .lvl1 = ((level + 1 : Nat) : Int))
    (hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ X)) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if tv = tv1 then 335 else 186) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rdi.toBitVec = BitVec.ofInt 64 (b .labS) ∧
      t.data.regs.r8.toBitVec = BitVec.ofInt 64 (b .tcThis) ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 (level + 1) ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (ncv + 1) ∧
      t.data.dmem =⋆ (frameR E.a).At (setF (setF b .s30 s.regs.r11.toBitVec.toInt) .s28
        s.regs.r9.toBitVec.toInt) ⋆ (Outer E ⋆ X))
      ⟨s, chunk020.toExecutable.addrOf 177⟩ := by
  obtain ⟨F8, h8, -⟩ := v08_4 hm (by rw [hb8]; omega) (by rw [hb8]; omega)
  obtain ⟨Fn, hfn⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm .nc⟩
  obtain ⟨Ft, hft⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm .tcThis⟩
  obtain ⟨F3, hf3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm .s30⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfn (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at h8 (by simp (config := { zetaDelta := true }) only [hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hft (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf3 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 : dm1 =⋆ (frameR E.a).At (setF b .s30 s.regs.r11.toBitVec.toInt) ⋆ (Outer E ⋆ X) := by
    rw [← hA1]
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm .s30 _)
  obtain ⟨F4, hf4⟩ : ∃ F, dm1 =⋆ _ ⋆ F := ⟨_, frame_load hm1 .s28⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf4 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 : dm2 =⋆ (frameR E.a).At (setF (setF b .s30 s.regs.r11.toBitVec.toInt) .s28
      s.regs.r9.toBitVec.toInt) ⋆ (Outer E ⋆ X) := by
    rw [← hA2]
    exact store_at (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
      (frame_store hm1 .s28 _)
  obtain ⟨F5, hf5⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, frame_load hm2 .lvl1⟩
  obtain ⟨F6, hf6⟩ : ∃ F, dm2 =⋆ _ ⋆ F := ⟨_, frame_load hm2 .labS⟩
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf5 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact sep_at hf6 (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 tv1 - BitVec.ofNat 32 tv := by
    have e2 : BitVec.ofNat 32 s.regs.r12.toNat = BitVec.ofNat 32 tv := by
      show BitVec.ofNat 32 s.regs.r12.toBitVec.toNat = _
      rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp (config := { zetaDelta := true }) only [e2, hb8]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  clear_value d1
  subst hd1
  have hdec := cmp_z32 (a := tv1) (c := tv) (by omega) (by omega)
  rw [show decide (tv1 = tv) = decide (tv = tv1) from decide_eq_decide.2 eq_comm] at hdec
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  by_cases h : tv = tv1
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hm2⟩
    · dsimp only
      rw [show FP.labS.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide), setF_ne _ _ (by decide)]
    · dsimp only
      rw [show FP.tcThis.width = 8 from rfl, ofInt_bytes8]
    · dsimp only
      rw [show FP.lvl1.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32, setF_ne _ _ (by decide), setF_ne _ _ (by decide), hblv,
        BitVec.ofInt_natCast]
    · dsimp only
      simp only [address_size, show FP.nc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hbnc,
        BitVec.ofInt_natCast]
      rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 by decide,
        show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofInt_toInt, BitVec.add_zero,
        setWidth_setWidth32]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hm2⟩
    · dsimp only
      rw [show FP.labS.width = 8 from rfl, ofInt_bytes8, setF_ne _ _ (by decide), setF_ne _ _ (by decide)]
    · dsimp only
      rw [show FP.tcThis.width = 8 from rfl, ofInt_bytes8]
    · dsimp only
      rw [show FP.lvl1.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32, setF_ne _ _ (by decide), setF_ne _ _ (by decide), hblv,
        BitVec.ofInt_natCast]
    · dsimp only
      simp only [address_size, show FP.nc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, hbnc,
        BitVec.ofInt_natCast]
      rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 by decide,
        show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.ofInt_toInt, BitVec.add_zero,
        setWidth_setWidth32]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
      omega

end F3

end Track4.Sp.Search.Firstpath
