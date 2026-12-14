import Track4.Sp.Fn.Search.Firstpath.Tail2
import Track4.Sp.Fn.Search.Firstpath.Loop

/-!
# `firstpathnode0`: `MULTIPLY(grpsize1, grpsize2, index)` and the `allsamelevel` test
(index 243 to 257)

The group-size product is floating point (`cvtsi2sd`, `mulsd`, `comisd`, `divsd`). Its operands
and results are `statsblk`'s `grpsize1`/`grpsize2`, which `statsOf` leaves free, so the stores
need no float values: the `comisd` flag is case-split and both paths reach index 257 (or 313)
with the same abstract statics.

* `seg_ta1` (243 to 249): `pxor`, `r13 = lab`, `cvtsi2sd %ebp`, `rax = stats`;
* `seg_ta2` (249): the `.rodata` constant `1e10` at `0x411820` (loaded from data memory if it
  holds those bytes, from read-only memory otherwise);
* `seg_ta3` (250 to 253 or 306): `mulsd (%rax)`, `comisd`, `jae`;
* `seg_tb` (253 to 257 or 313), `seg_tc` (306 to 257 or 313): the `grpsize1` (and `grpsize2`)
  stores and `tcellsize == index`;
* `seg_td` (313 to 257): `if (allsamelevel == level + 1) allsamelevel = level`.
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

/-! ### `statsblk`'s free members -/

/-- `statsOf` leaves `grpsize1` free. -/
theorem statsOf_setF_grpsize1 {n : Nat} (st : Search n) (pre : Bool) (fr : StatsF → Int) (v : Int) :
    setF (statsOf st pre fr) .grpsize1 v = statsOf st pre (setF fr .grpsize1 v) := by
  funext g; cases g <;> rfl

/-- `statsOf` leaves `grpsize2` free. -/
theorem statsOf_setF_grpsize2 {n : Nat} (st : Search n) (pre : Bool) (fr : StatsF → Int) (v : Int) :
    setF (statsOf st pre fr) .grpsize2 v = statsOf st pre (setF fr .grpsize2 v) := by
  funext g; cases g <;> rfl

/-- A free `statsblk` member as a load and a store of any value. -/
theorem stats_free {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} (f : StatsF)
    (hf : ∀ fr v, setF (statsOf st pre fr) f v = statsOf st pre (setF fr f v))
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    (∃ v F, m =⋆ Eq ((Int.toBytes ((statsR S.stats).width f) v).At ((statsR S.stats).addr f)) ⋆ F) ∧
    ∀ v : Int, m.storeInt ((statsR S.stats).addr f) ((statsR S.stats).width f) v =⋆
        NautyStatics S ctx st pre nsp chain ⋆ R := by
  obtain ⟨hi, hok, fr, h'⟩ := NautyStatics.open h
  have e : (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R)) =
      (StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) := by
    unfold NautyRest; ac_rfl
  rw [e] at h'
  refine ⟨?_, fun v => ?_⟩
  · obtain ⟨fr', F, hF⟩ := StatsAt.load h' f
    exact ⟨_, F, hF⟩
  · have hs := StatsAt.store (st' := st) (pre' := pre) h' f v (fun fr => ⟨_, hf fr v⟩)
    refine NautyStatics.close (fr := fr) { hi with } hok ?_
    rw [e]; exact hs

/-! ### The `1e10` constant -/

private theorem loadBytes_of_get_t {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : ∀ i (hi : i < bs.length), m.get? (a + BitVec.ofNat 64 i) = some bs[i]) :
    m.loadBytes a bs.length = some bs := by
  rw [Mem.loadBytes]
  rw [show (List.range bs.length).map (fun i => m.get? (a + BitVec.ofNat 64 i)) = bs.map some by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]; exact h i h1]
  simpa using List.mapM_pure (m := Option) (f := id) (l := bs)

/-- The 8 bytes at `0x411820` (`MULTIPLY`'s `1e10`) are in the sparse image's read-only memory. -/
theorem sparse_rom_1e10 : ∃ v, Mem.loadInt sparseImage.romMem 0x411820#64 8 = some v := by
  have hl := sparsePiece_11000_length
  have hL : ((sparsePiece_11000.drop 0x820).take 8).length = 8 := by simp [hl]
  have key := loadBytes_of_get_t (m := ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000)
      sparsePiece_0000).storeBytes (BitVec.ofNat 64 0x411000)
      (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)))
    (a := 0x411820#64) (bs := (sparsePiece_11000.drop 0x820).take 8) (by
      intro j hj
      have hj' : j < 8 := by omega
      have ha : 0x411820#64 + BitVec.ofNat 64 j =
          BitVec.ofNat 64 0x411000 + BitVec.ofNat 64 (0x820 + j) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [ha, Mem.storeBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union, ← Std.ExtHashMap.get?_eq_getElem?,
        get?_At_idx _ _ _ (by omega) (by simp [hl, sparsePiece_12000_length, sparsePiece_13000_length])]
      rw [List.getElem?_append_left (by omega)]
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem?_eq_getElem (by omega : 0x820 + j < sparsePiece_11000.length)]
      rfl)
  rw [hL] at key
  have e : sparseImage.romSegments = [(0x400000, sparsePiece_0000),
      (0x411000, sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000))] := rfl
  have er : sparseImage.romMem =
      ((∅ : Mem 64).storeBytes (BitVec.ofNat 64 0x400000) sparsePiece_0000).storeBytes
        (BitVec.ofNat 64 0x411000) (sparsePiece_11000 ++ (sparsePiece_12000 ++ sparsePiece_13000)) := by
    simp only [Image.romMem, e, segmentMem, List.foldl]
  exact ⟨_, by rw [Mem.loadInt, er, key, Option.map_some]⟩

/-- A load that data memory or (where data memory has no bytes) read-only memory answers. -/
theorem load_dr (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (v : Int)
    (h_dr : (match Mem.loadInt s.dmem addr w.bytes with
      | some i => some i | none => Mem.loadInt s.rom addr w.bytes) = some v) :
    MachineData.load s addr w ret =
      Kraken.require_access Kraken.Effects.require_read_access addr (UInt64.ofNat w.bytes)
        (fun _ => ret (.ofInt w.bits v) s) := by
  simp only [MachineData.load]
  split at h_dr
  · rename_i i hi; simp only [Option.some.injEq] at h_dr; subst h_dr; simp only [hi]
  · rename_i hi; simp only [hi, h_dr]

theorem dr_exists (s : MachineData) (addr : BitVec 64) (k : Nat)
    (hr : ∃ v, Mem.loadInt s.rom addr k = some v) :
    ∃ v, (match Mem.loadInt s.dmem addr k with
      | some i => some i | none => Mem.loadInt s.rom addr k) = some v := by
  cases Mem.loadInt s.dmem addr k with
  | some i => exact ⟨i, rfl⟩
  | none => exact hr

/-- Swap `load_sep` for `load_dr` as `kstep`'s spec lemma for loads, until the end of the
current section. -/
syntax (name := useLoadDr) "use_load_dr" : command

open Lean Elab Command in
@[command_elab useLoadDr] def elabUseLoadDr : CommandElab := fun _ =>
  modifyEnv fun env => kspecExtension.modifyState env fun s =>
    (s.erase ``load_sep).insert ``load_dr

section TA
attribute [local instance] chunk020_layout

theorem c20a249 : chunk020.toExecutable.addrOf 249 = 0x4033d4 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 243 to 249**: `pxor`, `r13 = lab` (slot `labS`), `cvtsi2sd %ebp`, `rax = stats`. -/
theorem seg_ta1 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 249 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r14 = s.regs.r14 ∧
      t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem ∧ t.data.rom = s.rom ∧
      t.data.regs.rax.toBitVec = S.stats)
      ⟨s, chunk020.toExecutable.addrOf 243⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .stats
  obtain ⟨Fl, hfl⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .labS⟩
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfl (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 3
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a249]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv1⟩

end TA

section TA2
attribute [local instance] chunk020_layout
use_load_dr

theorem c20a250 : chunk020.toExecutable.addrOf 250 = 0x4033dc := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 249**: `movsd 0x411820, %xmm1` (`1e10`). -/
theorem seg_ta2 (s : MachineData) (hT : Tabs s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 250 ∧
      t.data.regs = s.regs ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧ t.data.rom = s.rom)
      ⟨s, chunk020.toExecutable.addrOf 249⟩ := by
  have hr : ∃ v, Mem.loadInt s.rom 0x411820#64 8 = some v := by
    rw [hT.1.1]; exact sparse_rom_1e10
  obtain ⟨v, hv⟩ := dr_exists s 0x411820#64 8 hr
  sym =>
  kstep 1
  case h_dr => tactic =>
    simp only [address_size, rip_addr, c20a250]
    exact hv
  kstep 0
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end TA2

section TA3
attribute [local instance] chunk020_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 250 to 253 or 306**: `mulsd (%rax)` (`grpsize1`), `comisd`, `jae`. -/
theorem seg_ta3 (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hrax : s.regs.rax.toBitVec = S.stats)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      (t.pc = chunk020.toExecutable.addrOf 253 ∨ t.pc = chunk020.toExecutable.addrOf 306) ∧
      t.data.regs = s.regs ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧ t.data.rom = s.rom)
      ⟨s, chunk020.toExecutable.addrOf 250⟩ := by
  obtain ⟨v, F, hv⟩ := (stats_free .grpsize1 (statsOf_setF_grpsize1 st pre) hm).1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hv (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  rename_i stt
  clear_value stt
  obtain ⟨cf, pf, af, zf, sf, of⟩ := stt
  cases cf
  · sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨Or.inr rfl, rfl, rfl, rfl, rfl⟩
  · sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨Or.inl rfl, rfl, rfl, rfl, rfl⟩

end TA3

end Track4.Sp.Search.Firstpath

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- `cmp` of two small numbers is zero exactly when they are equal. -/
theorem cmp_z32t {a c : Nat} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 c == BitVec.zero 32) = decide (a = c) := by
  rw [cond_z32]
  refine decide_eq_decide.2 ⟨fun he => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

section TB
attribute [local instance] chunk020_layout

/-- After the `grpsize1` store: `tcellsize == index` sends index 256 to 313 (else 257). -/
def TbPost (E : Env) (b : FP → Int) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop) (tcsz idx : Nat)
    (s : MachineData) (t : MachineState) : Prop :=
  ((t.pc = chunk020.toExecutable.addrOf 257 ∧ tcsz ≠ idx) ∨
    (t.pc = chunk020.toExecutable.addrOf 313 ∧ tcsz = idx)) ∧
  t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
  t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
  t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r14 = s.regs.r14 ∧
  t.data.regs.r15 = s.regs.r15 ∧ Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 253 to 257 or 313**: `ecx = tcellsize`, `grpsize1` stored, `cmp %ebp,%ecx; je`. -/
theorem seg_tb (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tcsz idx : Nat) (htc : tcsz < 2 ^ 31) (hidx : idx < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hrax : s.regs.rax.toBitVec = S.stats)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 idx) (hb : b .tcsz = tcsz)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable)
      (TbPost E b S ctx st pre nsp chain Y tcsz idx s)
      ⟨s, chunk020.toExecutable.addrOf 253⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tcsz⟩
  have hsf := stats_free .grpsize1 (statsOf_setF_grpsize1 st pre) hm1
  obtain ⟨v, F, hv⟩ := hsf.1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at hv (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have ek : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FP.tcsz.width (b FP.tcsz)))) =
      BitVec.ofNat 64 tcsz := by
    rw [hb, show FP.tcsz.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [ek]
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    exact store_at (a' := (statsR S.stats).addr .grpsize1) (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr) (hsf.2 _)
  have hm3 : dm1 =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) :=
    fp_conv (by ac_rfl) hm2
  sym =>
  kstep 1
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 tcsz - BitVec.ofNat 32 idx := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrbp]
    rw [Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  clear_value d1
  subst hd1
  have hdec := cmp_z32t (a := tcsz) (c := idx) (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  by_cases hn : tcsz = idx
  · simp only [hn, decide_true, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩
  · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    exact .done _ ⟨Or.inl ⟨rfl, hn⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm3⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 306 to 257 or 313**: `divsd`, `ecx = tcellsize`, `grpsize2 += 10`, `grpsize1` stored,
`cmp %ebp,%ecx; jne`. -/
theorem seg_tc (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tcsz idx : Nat) (htc : tcsz < 2 ^ 31) (hidx : idx < 2 ^ 31)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hrax : s.regs.rax.toBitVec = S.stats)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 idx) (hb : b .tcsz = tcsz)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable)
      (TbPost E b S ctx st pre nsp chain Y tcsz idx s)
      ⟨s, chunk020.toExecutable.addrOf 306⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tcsz⟩
  have hsf := stats_free .grpsize1 (statsOf_setF_grpsize1 st pre) hm1
  obtain ⟨v, F, hv⟩ := hsf.1
  have hsf2 := stats_free .grpsize2 (statsOf_setF_grpsize2 st pre) hm1
  obtain ⟨v2, F2, hv2⟩ := hsf2.1
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have ek : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FP.tcsz.width (b FP.tcsz)))) =
      BitVec.ofNat 64 tcsz := by
    rw [hb, show FP.tcsz.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [ek]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hv2 (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at hv2 (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    exact store_at (a' := (statsR S.stats).addr .grpsize2) (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr) (hsf2.2 _)
  have hsf' := stats_free .grpsize1 (statsOf_setF_grpsize1 st pre) hm2
  obtain ⟨v', F', hv'⟩ := hsf'.1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hv' (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm3 : dm2 =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA2]
    exact store_at (a' := (statsR S.stats).addr .grpsize1) (by
      simp (config := { zetaDelta := true }) only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, hrax,
        statsR, StatsF.off]
      daddr) (hsf'.2 _)
  have hm4 : dm2 =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) :=
    fp_conv (by ac_rfl) hm3
  sym =>
  kstep 1
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 tcsz - BitVec.ofNat 32 idx := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', hrbp]
    rw [Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  clear_value d1
  subst hd1
  have hdec := cmp_z32t (a := tcsz) (c := idx) (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  by_cases hn : tcsz = idx
  · simp only [hn, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    exact .done _ ⟨Or.inr ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm4⟩
  · simp only [hn, decide_false, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨rfl, hn⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm4⟩

end TB


end Track4.Sp.Search.Firstpath
