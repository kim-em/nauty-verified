import Track4.Sp.Fn.T3Targetcell.SegST3Lib

/-!
# `SegChead`: `.Lsc_C`'s head (`k = FIRST[i]`, `di = d[k]`, `ep = e + v[k]`) (agent ST3)
-/

namespace Track3.SpTargetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (sepList)
open Track3.Refine (at_eq store_eq idx_addrK cond_ge64 cond_g64 cond_l64 cond_le64 cond_z64
  cond_g32 cond_ge32 cond_l32 toInt_ofNat64 toInt_ofNat32 ofInt_ofBytes_toBytes setWidth32_ofNat
  ofNat64_add_one gen_status THide)

set_option maxRecDepth 100000

section
variable [WellFormedLayout t3sProg]
section Ld
variable {P : TP} {s : St} {fr : Nat → Int} {m : Mem 64}
omit [WellFormedLayout t3sProg]

theorem st3_sep_third {A B C R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ R))) :
    m =⋆ C ⋆ (A ⋆ (B ⋆ R)) := by
  rwa [sep_comm_l B, sep_comm_l A] at h

theorem st3_w4p_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.w4)).At 0x4343c8#64) ⋆ F := by
  have := sn_get h
  simp only [SnPtrs, sep_assoc] at this
  rw [sep_comm_l] at this
  exact ⟨_, this⟩

theorem st3_pv_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pv)).At (P.sg + 8#64)) ⋆ F := by
  have := sg_get h
  simp only [SgFields, sep_assoc] at this
  exact ⟨_, this⟩

theorem st3_pd_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pd)).At (P.sg + 24#64)) ⋆ F := by
  have := sg_get h
  simp only [SgFields, sep_assoc] at this
  rw [sep_comm_l] at this
  exact ⟨_, this⟩

theorem st3_pe_load (h : m =⋆ Body P s fr) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (ptrI P.pe)).At (P.sg + 32#64)) ⋆ F := by
  have := sg_get h
  simp only [SgFields, sep_assoc] at this
  exact ⟨_, st3_sep_third this⟩

theorem st3_ptr_val (p : BitVec 64) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (p.toNat : Int))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Ld

set_option maxHeartbeats 1000000 in
/-- `.Lsc_C` to directive 111 (`k = FIRST[i]`, `di = d[k]`, the two stop tests). -/
private theorem st3_cheadA (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best : Nat)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapC P nnt i mx best d) (hC : CInv P nnt s)
    (hi : i < nnt) (hm1 : -1 ≤ mx) (hm2 : mx ≤ P.n)
    (hB : THide (∀ d' : MachineData, At t P s fr d' → MapC P nnt i mx best d' →
      mx < (nnt : Int) → mx < P.dv (s.w4 i).toNat →
      d'.regs.rax.toBitVec = BitVec.ofNat 64 (s.w4 i).toNat →
      d'.regs.rdx.toBitVec = BitVec.ofNat 64 (P.dv (s.w4 i).toNat).toNat →
      Eventually (step1 t3sProg.toExecutable) (fun st => At t P s fr st.data ∧
        (((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ P.dv (s.w4 i).toNat ≤ mx ∧ st.pc = tA kCnext ∧
           MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ P.dv (s.w4 i).toNat ≤ 0 ∧
           st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = 0#64) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ 0 < P.dv (s.w4 i).toNat ∧
           st.pc = tA kN0 ∧
           MapN0 P nnt i mx best (P.vv (s.w4 i).toNat) (P.dv (s.w4 i).toNat).toNat st.data))) ⟨d', tA 111⟩)) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        (((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ P.dv (s.w4 i).toNat ≤ mx ∧ st.pc = tA kCnext ∧
           MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ P.dv (s.w4 i).toNat ≤ 0 ∧
           st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = 0#64) ∨
         (mx < (nnt : Int) ∧ mx < P.dv (s.w4 i).toNat ∧ 0 < P.dv (s.w4 i).toNat ∧
           st.pc = tA kN0 ∧
           MapN0 P nnt i mx best (P.vv (s.w4 i).toNat) (P.dv (s.w4 i).toNat).toNat st.data)))
      ⟨d, tA kC⟩ := by
  have hn := hP.nlt
  have hn2 := hC.nnt2
  have hfi := hC.first i hi
  obtain ⟨k, hk⟩ : ∃ k, (s.w4 i).toNat = k := ⟨_, rfl⟩
  rw [hk] at hB ⊢
  have hkn : k < P.n := by omega
  have hdv := hP.dv k hkn
  have hvv := hP.vv k hkn
  have hnde := hP.nde
  have i1 : i < P.c4 := by have := hP.c4; omega
  have i2 : i < 2 ^ 61 := by omega
  have i3 : k < 2 ^ 60 := by omega
  have hf31 : s.w4 i < 2 ^ 31 := by omega
  obtain ⟨F1, h1⟩ := st3_w4p_load hA.mem
  obtain ⟨F2, h2⟩ := w4_load hA.mem i1
  obtain ⟨F3, h3⟩ := st3_pd_load hA.mem
  obtain ⟨F4, h4⟩ := dv_load hA.mem hkn
  obtain ⟨F5, h5⟩ := st3_pv_load hA.mem
  obtain ⟨F6, h6⟩ := vv_load hA.mem hkn
  obtain ⟨F7, h7⟩ := st3_pe_load hA.mem
  have e1 : (BitVec.ofInt 64 mx).toInt = mx := by
    rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega
  have e2 : (BitVec.ofNat 64 nnt).toInt = (nnt : Int) := toInt_ofNat64 (by omega)
  sym => kstep 1; tactic =>
  rename_i a st
  have hcnd : (st.sf == st.of) = decide ((nnt : Int) ≤ mx) := by
    simp only [st, a]
    rw [cond_ge64]
    tsimp
    rw [hM.r14, hM.r12, e1, e2]
  clear_value a st
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : (nnt : Int) ≤ mx
  · simp only [decide_eq_true hge, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inl ⟨hge, rfl, hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩
  simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h1 ?_
    tsimp
    rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h2 ?_
    tsimp
    rw [hM.r13, st3_addr4 _ _ i2]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_sx_nat hfi.1 hf31, hk]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h3 ?_
    tsimp
    rw [hM.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h4 ?_
    tsimp
    rw [st3_addr4 _ _ (by omega)]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_sx_nat hdv.1 hdv.2.2]
  have e3 : (BitVec.ofNat 64 (P.dv k).toNat).toInt = P.dv k := by
    rw [toInt_ofNat64 (by omega)]; omega
  sym => kstep 1; tactic =>
  rename_i a2 st2
  have hcnd2 : (st2.sf != st2.of || st2.zf) = decide (P.dv k ≤ mx) := by
    simp only [st2, a2]
    simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [cond_le64, e3, hM.r14, e1]
  clear_value a2 st2
  sym => kstep 1; tactic =>
  simp only [hcnd2]
  have hlt : mx < (nnt : Int) := Int.not_le.mp hge
  by_cases hle : P.dv k ≤ mx
  · simp only [decide_eq_true hle, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inr (Or.inl ⟨hlt, hle, rfl,
      hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)⟩
  simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  exact hB.out _ (hA.st3 rfl rfl rfl rfl) (hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (Int.not_le.mp hge) (Int.not_le.mp hle) rfl rfl

set_option maxHeartbeats 1000000 in
/-- Directive 111 on: `ep = e + v[k]`, `hc = 0`, `di > 0`? -/
private theorem st3_cheadB (t : MachineData) (P : TP) (s : St) (fr : Nat → Int) (d : MachineData)
    (nnt i : Nat) (mx : Int) (best k : Nat)
    (hP : Fx P) (hA : At t P s fr d) (hM : MapC P nnt i mx best d) (hkn : k < P.n)
    (hlt : mx < (nnt : Int)) (hle : mx < P.dv k)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 (P.dv k).toNat) :
    Eventually (step1 t3sProg.toExecutable)
      (fun st => At t P s fr st.data ∧
        (((nnt : Int) ≤ mx ∧ st.pc = tA kBest ∧ MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ P.dv k ≤ mx ∧ st.pc = tA kCnext ∧
           MapC P nnt i mx best st.data) ∨
         (mx < (nnt : Int) ∧ mx < P.dv k ∧ P.dv k ≤ 0 ∧
           st.pc = tA kK0 ∧ MapC P nnt i mx best st.data ∧ st.data.regs.rbx.toBitVec = 0#64) ∨
         (mx < (nnt : Int) ∧ mx < P.dv k ∧ 0 < P.dv k ∧
           st.pc = tA kN0 ∧
           MapN0 P nnt i mx best (P.vv k) (P.dv k).toNat st.data)))
      ⟨d, tA 111⟩ := by
  have hn := hP.nlt
  have hdv := hP.dv k hkn
  have hvv := hP.vv k hkn
  have hnde := hP.nde
  have i3 : k < 2 ^ 60 := by omega
  have hvk : P.vv k < 2 ^ 61 := by have := hdv.1; omega
  have e3 : (BitVec.ofNat 64 (P.dv k).toNat).toInt = P.dv k := by
    rw [toInt_ofNat64 (by omega)]; omega
  obtain ⟨F5, h5⟩ := st3_pv_load hA.mem
  obtain ⟨F6, h6⟩ := vv_load hA.mem hkn
  obtain ⟨F7, h7⟩ := st3_pe_load hA.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h5 ?_
    tsimp
    rw [hM.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_ptr_val]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h6 ?_
    tsimp
    rw [hax, idx_addrK 8 k (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq h7 ?_
    tsimp
    rw [hM.rdi]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  rw [st3_ptr_val]
  sym => kstep 1; tactic =>
  tsimp
  rw [st3_addr4 _ _ hvk]
  sym => kstep 1; tactic =>
  rename_i x _
  have hx : x = 0#32 := by simp (config := {zetaDelta := true}) only [BitVec.xor_self]
  clear_value x; subst hx
  sym => kstep 1; tactic =>
  rename_i w _
  have hw : w = BitVec.ofNat 64 (P.dv k).toNat := by
    simp (config := {zetaDelta := true}) only [BitVec.and_self, Nat.shiftRight_zero, hdx,
      Track4.Fn.ofNat_toNat_bv]
  clear_value w; subst hw
  refine gen_status _ _ fun st3 hst3 => ?_
  have hcnd3 : (st3.sf != st3.of || st3.zf) = decide (P.dv k ≤ 0) := by
    rw [← hst3]
    simp only
    rw [Track3.Refine.zero_iff64, BitVec.msb_eq_toInt, e3]
    by_cases h0 : P.dv k ≤ 0
    · have : P.dv k = 0 := by omega
      simp [this]
    · have h1 : ¬ P.dv k < 0 := by omega
      have h2 : ¬ P.dv k = 0 := by omega
      simp [h0, h1, h2]
  sym => kstep 1; tactic =>
  simp only [hcnd3]
  by_cases h0 : P.dv k ≤ 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inr (Or.inr (Or.inl ⟨hlt, hle, h0, rfl,
      hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩))⟩
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ ⟨hA.st3 rfl rfl rfl rfl, Or.inr (Or.inr (Or.inr ⟨hlt, hle,
      Int.not_le.mp h0, rfl, ⟨hM.st3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hdx, rfl⟩⟩))⟩

/-- **`.Lsc_C`'s head**: `SegChead`. -/
theorem segChead_ok : SegChead := by
  intro t P s fr d nnt i mx best hP hA hM hC hi hm1 hm2
  refine st3_cheadA t P s fr d nnt i mx best hP hA hM hC hi hm1 hm2
    (Track3.Refine.THide.mk fun d' hA' hM' hlt hle hax hdx => ?_)
  have hfi := hC.first i hi
  exact st3_cheadB t P s fr d' nnt i mx best _ hP hA' hM' (by omega) hlt hle hax hdx

end

end Track3.SpTargetcell
