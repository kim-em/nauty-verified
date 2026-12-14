import Track4.Sp.Fn.Search.Firstpath.Loop2

/-!
# `firstpathnode0`: the child loop's orbit test (index 147 to 154 or 136)

* `statics_orb_load`: a load of `orbits[i]` from `NautyStatics`.
* `seg_h0` (`L403200`): `r13 = tv`, `edx = m`, `eax = orbits[tv]`; `jne` to index 135 (the label `L4031d8`) when
  `orbits[tv] ≠ tv`, otherwise on to the `breakout` call at 154. Memory is unchanged.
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

section
variable {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

/-- The statics with the `orbits` cells in front. -/
theorem statics_orb (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    ∃ F, m =⋆ CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ F := by
  unfold NautyStatics at h
  rw [sep_pure, sep_pure] at h
  have e : (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) =
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (BssAt S n st nsp (chainHead chain) ⋆
        (StatsAt S.stats st pre ⋆
        (CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
        SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
        (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
        ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
        ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
        ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
        ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
        CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
        AutosAt S.ws S.M S.capD st.autos ⋆
        SgAt S.g S.gl ctx) ⋆ (WorkAt S ⋆ TcChainAt S.M chain))) := by
    unfold ArraysAt; ac_rfl
  rw [e, sep_assoc] at h
  exact ⟨_, h.2.2⟩

/-- **A load of `orbits[i]`.** -/
theorem statics_orb_load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat} (hi : i < n) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (arrInt st.orbits i)).At (cellAddr 4 S.orbits i)) ⋆ F :=
  let ⟨_, hF⟩ := statics_orb h
  CellsAt.load hF hi

end

section H0
attribute [local instance] chunk020_layout

theorem c20a149 : chunk020.toExecutable.addrOf 149 = 0x403257 := by decide
theorem c20a151 : chunk020.toExecutable.addrOf 151 = 0x403260 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The orbit test** (index 147 to 154 when `orbits[tv] = tv`, else 135, the label before 136). -/
theorem seg_h0 (E : Env) (b : FP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (tv : Nat) (htv : tv < n)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 tv)
    (hm : Body E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if st.orbits[tv]! = tv then 154 else 135) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧
      t.data.regs.r13.toBitVec = BitVec.ofNat 64 tv ∧
      t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 S.M ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 st.orbits[tv]!)
      ⟨s, chunk020.toExecutable.addrOf 147⟩ := by
  have hm0 : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  have hm1 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ (Y ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) hm0
  have hS := (NautyStatics.open hm1).2.1
  have hsi := (NautyStatics.open hm1).1
  have hnl := hS.nlt
  have hMl := hS.Mlt
  have hob := hsi.orbitsSmall tv htv
  obtain ⟨fr1, F1, h1⟩ := NautyStatics.load hm1 .orbits
  obtain ⟨fr2, F2, h2⟩ := NautyStatics.load hm1 .m
  obtain ⟨F3, h3⟩ := statics_orb_load hm1 htv
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a149]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a151]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .orbits)
      (bssOf S n st nsp (chainHead chain) fr1 .orbits))) = S.orbits := by
    rw [show nautyR.width .orbits = 8 from rfl, ofInt_bytes8]; exact ofInt_ptr _
  have hr13 : BitVec.signExtend 64 (BitVec.ofNat 32 s.regs.r12.toNat) = BitVec.ofNat 64 tv := by
    have : s.regs.r12.toNat = tv := by
      show s.regs.r12.toBitVec.toNat = tv
      rw [hr12, BitVec.toNat_ofNat]; omega
    rw [this]; apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat32 (by omega),
      toInt_ofNat64 (by omega)]
  simp only [hv1, hr13]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at h3 (by exact idx_addr' rfl (by omega) (by decide))
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  sym =>
  kstep 1
  tactic =>
  rename_i d1 fl1
  have hd1 : d1 = BitVec.ofNat 32 st.orbits[tv]! - BitVec.ofNat 32 tv := by
    have e2 : BitVec.ofNat 32 s.regs.r12.toNat = BitVec.ofNat 32 tv := by
      show BitVec.ofNat 32 s.regs.r12.toBitVec.toNat = _
      rw [hr12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_shr0', arrInt, e2]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, Nat.shiftRight_zero, Nat.shiftRight_zero,
      hr12]
    have h1 : st.orbits[tv]! < 2 ^ 32 := by omega
    have h2 : tv < 2 ^ 32 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : st.orbits[tv]! < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : tv < 2 ^ 64), Nat.mod_eq_of_lt h2]
    try rw [Nat.mod_eq_of_lt h1]
  clear_value d1
  subst hd1
  have hdec := cmp_z32 (a := st.orbits[tv]!) (c := tv) (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [hdec]
  have hrdx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes
      (nautyR.width .m) (bssOf S n st nsp (chainHead chain) fr2 .m))))) = BitVec.ofNat 32 S.M := by
    rw [show bssOf S n st nsp (chainHead chain) fr2 .m = (S.M : Int) from rfl,
      show nautyR.width .m = 4 from rfl, ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32,
      BitVec.ofInt_natCast]
  by_cases ho : st.orbits[tv]! = tv
  · simp only [ho, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrdx, ?_⟩
    simp (config := { zetaDelta := true }) only [arrInt, ho]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32, BitVec.ofInt_natCast]
  · simp only [ho, decide_false, Bool.not_false, ↓reduceIte]
    refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrdx, ?_⟩
    simp (config := { zetaDelta := true }) only [arrInt]
    rw [ofInt_ofBytes_toBytes 32 4 rfl, setWidth_setWidth32, BitVec.ofInt_natCast]

end H0

end Track4.Sp.Search.Firstpath
