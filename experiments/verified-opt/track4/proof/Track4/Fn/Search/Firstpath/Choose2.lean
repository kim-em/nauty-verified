import Track4.Fn.Search.Firstpath.Choose

/-!
# `firstpathnode0`: after `maketargetcell` (index 83 to 89)

`seg_c2`: `stats->tctotal += tcellsize`, `r9d = tc`, the 64-byte area popped, `ecx = n`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

/-- `tctotal` as a load and a store. -/
theorem stats_tctotal {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64} (k : Nat)
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    (∃ F, m =⋆ Eq ((Int.toBytes 8 (st.tctotal : Int)).At (S.stats + 0x30#64)) ⋆ F) ∧
    ∀ v : Int, Int.toBytes 8 v = Int.toBytes 8 ((st.tctotal + k : Nat) : Int) →
      m.storeInt (S.stats + 0x30#64) 8 v =⋆
        NautyStatics S ctx { st with tctotal := st.tctotal + k } pre nsp chain ⋆ R := by
  obtain ⟨hi, hok, fr, h'⟩ := NautyStatics.open h
  have e : (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆ (NautyRest S ctx st pre chain ⋆ R)) =
      (StatsAt S.stats st pre ⋆ (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
        ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) := by
    unfold NautyRest; ac_rfl
  rw [e] at h'
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨fr', F, hF⟩ := StatsAt.load h' .tctotal
    exact ⟨F, hF⟩
  · have hs := StatsAt.store (st' := { st with tctotal := st.tctotal + k }) (pre' := pre) h'
      .tctotal ((st.tctotal + k : Nat) : Int) (fun fr => ⟨fr, statsOf_setF_tctotal fr _⟩)
    have e2 : Mem.storeInt m (S.stats + 0x30#64) 8 v =
        Mem.storeInt m ((statsR S.stats).addr .tctotal) ((statsR S.stats).width .tctotal)
          ((st.tctotal + k : Nat) : Int) := by
      simp only [Mem.storeInt, hv]; rfl
    rw [e2]
    refine NautyStatics.close (fr := fr) { hi with } hok ?_
    have e3 : (StatsAt S.stats { st with tctotal := st.tctotal + k } pre ⋆
        (nautyR.At (bssOf S n st nsp (chainHead chain) fr) ⋆
          ((ArraysAt S ctx st ⋆ (WorkAt S ⋆ TcChainAt S.M chain)) ⋆ R))) =
        (nautyR.At (bssOf S n { st with tctotal := st.tctotal + k } nsp (chainHead chain) fr) ⋆
          (NautyRest S ctx { st with tctotal := st.tctotal + k } pre chain ⋆ R)) := by
      unfold NautyRest; ac_rfl
    rw [← e3]; exact hs

theorem add_bytes8 (x k : Nat) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (x : Int))) + BitVec.ofNat 64 k).toInt =
      Int.toBytes 8 ((x + k : Nat) : Int) := by
  rw [ofInt_bytes8, BitVec.ofInt_natCast]
  have e : BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat (8 * 8) (x + k) := by
    rw [BitVec.ofNat_add]
  rw [e, ← Int.toBytes_emod 8 (BitVec.ofNat (8 * 8) (x + k)).toInt, ← Int.toBytes_emod 8 ((x + k : Nat) : Int)]
  congr 1
  simp only [Int.take]
  rw [BitVec.toInt_eq_toNat_bmod, show (2 : Int) ^ (8 * 8) = ((2 ^ (8 * 8) : Nat) : Int) by
    rw [Int.natCast_pow]; rfl, Int.bmod_emod, BitVec.toNat_ofNat, Int.natCast_emod]
  simp

theorem add_bytes8' (x k : Nat) :
    Int.toBytes 8 (BitVec.ofNat 64 k + BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (x : Int)))).toInt =
      Int.toBytes 8 ((x + k : Nat) : Int) := by
  rw [BitVec.add_comm]; exact add_bytes8 x k

theorem r9_pos (pos : Int) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 pos)) = BitVec.ofInt 32 pos := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

section C2
attribute [local instance] chunk020_layout

theorem c20a84 : chunk020.toExecutable.addrOf 84 = 0x403105 := by decide
theorem c20a89 : chunk020.toExecutable.addrOf 89 = 0x403123 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **After `maketargetcell`** (index 83 to 89). -/
theorem seg_c2 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (k pos : Nat) (Y : Mem 64 → Prop)
    (hrsp : s.regs.rsp.toBitVec = E.a - BitVec.ofNat 64 64)
    (hk : b .tcsz = k) (hkn : k ≤ n) (hpos : b .tc = pos) (hpn : pos < n)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 89 ∧
      t.data.regs.rsp.toBitVec = E.a ∧
      t.data.df = s.df ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofInt 32 (pos : Int) ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      Body E b (NautyStatics S ctx { st with tctotal := st.tctotal + k } pre nsp chain ⋆ Y) t.data)
      ⟨s, chunk020.toExecutable.addrOf 83⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hnl := hS.nlt
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .stats
  obtain ⟨Fk, hfk⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tcsz⟩
  obtain ⟨Fp, hfp⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, frame_load hm0 .tc⟩
  obtain ⟨F2, h2⟩ := (stats_tctotal k hm1).1
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a84]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .stats)
      (bssOf S n st nsp (chainHead chain) fr1 .stats))) = S.stats := by
    rw [show nautyR.width .stats = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfk (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at hfp (by simp (config := { zetaDelta := true }) only [FP.off, hrsp]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have ek : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FP.tcsz.width (b FP.tcsz)))) =
      BitVec.ofNat 64 k := by
    rw [hk, show FP.tcsz.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
    exact Track4.Fn.signExtend_ofNat32 (by omega)
  have ep : BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FP.tc.width (b FP.tc)))) =
      BitVec.setWidth 64 (BitVec.ofInt 32 (pos : Int)) := by
    rw [hpos, show FP.tc.width = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl]
  simp only [ek, ep]
  sym =>
  kstep 1
  tactic =>
  rename_i rsp1 fl1
  have hr1 : rsp1 = E.a := by
    simp (config := { zetaDelta := true }) only [Track4.Fn.ofNat_toNat_shr0', hrsp]
    bv_omega
  clear_value rsp1
  subst hr1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at h2 (by daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 st1
  have hv1' : Int.toBytes 8 v1.toInt = Int.toBytes 8 ((st.tctotal + k : Nat) : Int) := by
    simp (config := { zetaDelta := true }) only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact add_bytes8' _ _
  clear_value v1
  generalize hA : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm2 : dm1 =⋆ NautyStatics S ctx { st with tctotal := st.tctotal + k } pre nsp chain ⋆
      (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) := by
    rw [← hA]
    exact store_at (a' := S.stats + 0x30#64) (by daddr) ((stats_tctotal k hm1).2 _ hv1')
  obtain ⟨fr4, F4, h4⟩ := NautyStatics.load hm2 .n
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a89]
    exact sep_at h4 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv4 : Int.ofBytes (Int.toBytes (nautyR.width .n)
      (bssOf S n { st with tctotal := st.tctotal + k } nsp (chainHead chain) fr4 .n)) = (n : Int) := by
    rw [show bssOf S n { st with tctotal := st.tctotal + k } nsp (chainHead chain) fr4 .n = (n : Int)
        from rfl,
      show nautyR.width .n = 4 from rfl, ofBytes_toBytes, Int.take,
      Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [hv4]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r9_pos _, rcx_n32' (by omega),
    fp_conv (by ac_rfl) hm2⟩

end C2

end Track4.Search.Firstpath
