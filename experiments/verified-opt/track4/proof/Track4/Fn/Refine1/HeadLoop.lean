import Track4.Fn.Refine1.Head

/-!
# The scan for the splitter cell's end (`L408918`, indices 66 to 74)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- What the scan leaves alone. -/
structure Same (s0 t : MachineData) : Prop where
  dmem : t.dmem = s0.dmem
  rsp : t.regs.rsp = s0.regs.rsp
  df : t.df = s0.df
  rom : t.rom = s0.rom
  rdi : t.regs.rdi = s0.regs.rdi
  rcx : t.regs.rcx = s0.regs.rcx
  r9 : t.regs.r9 = s0.regs.r9
  r15 : t.regs.r15 = s0.regs.r15

theorem Same.trans {s0 s t : MachineData} (h1 : Same s0 s) (h2 : Same s t) : Same s0 t :=
  ⟨h2.dmem.trans h1.dmem, h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rom.trans h1.rom,
    h2.rdi.trans h1.rdi, h2.rcx.trans h1.rcx, h2.r9.trans h1.r9, h2.r15.trans h1.r15⟩

/-- After the scan (index 74): `eax` is the end `j` of the cell from `v`, `esi = j - 1`. -/
def ScanPost {n : Nat} (E : Env n) (st : RefineSt n) (v : Nat) (s0 : MachineData) (A74 : Int64)
    (t : MachineState) : Prop :=
  t.pc = A74 ∧ ∃ j, Hex.GraphIso.Nauty.cellEnd st.ptn E.level v = j ∧ v < j ∧ j < n ∧
    Same s0 t.data ∧ t.data.regs.rax.toBitVec = BitVec.ofNat 64 j ∧
    t.data.regs.rsi.toBitVec = BitVec.ofNat 64 (j - 1)

theorem sw32r (x : Nat) : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

section G
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
theorem scan_loop {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s0 : MachineData) (hm : MemAt E b (Body E st w) s0) (hlv : E.level < 2147483648)
    (hlev : LevelR15 E s0) (hinv : StInv n E.level st) (hn : n ≤ 64) (v : Nat) :
    ∀ (N k : Nat) (s : MachineData), n - k = N → v ≤ k → k < n →
      (∀ i, v ≤ i → i ≤ k → E.level < st.ptn[i]!) → Same s0 s →
      s.regs.rdx.toBitVec = cellAddr 4 E.pp k → s.regs.rax.toBitVec = BitVec.ofNat 64 k →
      Eventually (step1 refine1Prog.toExecutable)
        (ScanPost E st v s0 (refine1Prog.toExecutable.addrOf 74))
        ⟨s, refine1Prog.toExecutable.addrOf 68⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro k s hN hvk hkn hgt hsame hrdx hrax
  -- `ptn[n-1] ≤ level`, so `k + 1 < n`.
  have hk1 : k + 1 < n := by
    have hend := hinv.ok.ptnEnd
    rw [hinv.ok.ptnSize] at hend
    have := hgt k hvk (Nat.le_refl _)
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · exact h
    · have hk : k = n - 1 := by omega
      rw [hk] at this; omega
  have hm' : MemAt E b (Body E st w) s := by unfold MemAt; rw [hsame.dmem]; exact hm
  obtain ⟨F1, h1⟩ := hm'.ptn hk1
  sym =>
  kstep 3
  tactic =>
  rename_i vd _ va _
  have hvd : vd = cellAddr 4 E.pp (k + 1) := by
    simp (config := { zetaDelta := true }) only [hrdx, ofNat_toNat_shr0, BitVec.setWidth_eq, cellAddr]
    bv_omega
  have hva : BitVec.setWidth 64 va = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, ofNat_toNat_shr0, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have : k < 64 := by have := hn; omega
    omega
  clear_value va vd
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    exact hvd.symm
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vx vst
  have hL : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 E.level := by
    rw [← hlev, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hsame.r15]
  have hP : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt st.ptn (k + 1)))) =
      BitVec.ofNat 32 st.ptn[k + 1]! := by
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
  have hPs : st.ptn[k + 1]! < 2 ^ 31 := hinv.ptnSmall _ hk1
  have hvx : vx = BitVec.ofNat 32 st.ptn[k + 1]! - BitVec.ofNat 32 E.level := by
    simp (config := { zetaDelta := true }) only [hL, hP]
  obtain ⟨hf1, hf2, hf3⟩ := sub_flags st.ptn[k + 1]! E.level hPs hlv
  have hsf : vst.sf = decide (st.ptn[k + 1]! < E.level) := by
    simp (config := { zetaDelta := true }) only [hvx]; exact hf1
  have hof : vst.of = false := by
    simp (config := { zetaDelta := true }) only [hvx, hL, hP]; exact hf2
  have hzf : vst.zf = decide (st.ptn[k + 1]! = E.level) := by
    simp (config := { zetaDelta := true }) only [hvx]; exact hf3
  clear_value vst vx
  sym => kstep 1; tactic =>
  simp only [hsf, hof, hzf]
  have hrsi : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat) = BitVec.ofNat 64 k := by
    rw [← UInt64.toNat_toBitVec, hrax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  by_cases hgt1 : E.level < st.ptn[k + 1]!
  · simp only [show decide (st.ptn[k + 1]! = E.level) = false from by simp; omega,
      show decide (st.ptn[k + 1]! < E.level) = false from by simp; omega,
      show (!false && false == false) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt fun s' hs' => ?_
    have hsm : Same s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hd' : s'.regs.rdx.toBitVec = cellAddr 4 E.pp (k + 1) := by subst hs'; exact hvd
    have ha' : s'.regs.rax.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
    clear hs'
    exact ih (n - (k + 1)) (by omega) (k + 1) s' rfl (by omega) hk1
      (fun i h1 h2 => by
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact hgt i h1 (by omega)
        · rw [show i = k + 1 by omega]; exact hgt1)
      (hsame.trans hsm) hd' ha'
  · have hle1 : st.ptn[k + 1]! ≤ E.level := by omega
    by_cases heq : st.ptn[k + 1]! = E.level
    · simp only [heq, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt fun s' hs' => ?_
      have hsm : Same s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have ha' : s'.regs.rax.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
      have hs'' : s'.regs.rsi.toBitVec = BitVec.ofNat 64 (k + 1 - 1) := by subst hs'; exact hrsi
      clear hs'
      exact .done _ ⟨rfl, k + 1, cellEnd_eq (by omega) (by rw [hinv.ok.ptnSize]; exact hk1) hle1
        (fun i h1 h2 => hgt i h1 (by omega)), by omega, hk1, hsame.trans hsm, ha', hs''⟩
    · simp only [show decide (st.ptn[k + 1]! = E.level) = false from by simp; omega,
        show decide (st.ptn[k + 1]! < E.level) = true from by simp; omega,
        show (!false && true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt fun s' hs' => ?_
      have hsm : Same s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have ha' : s'.regs.rax.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
      have hs'' : s'.regs.rsi.toBitVec = BitVec.ofNat 64 (k + 1 - 1) := by subst hs'; exact hrsi
      clear hs'
      exact .done _ ⟨rfl, k + 1, cellEnd_eq (by omega) (by rw [hinv.ok.ptnSize]; exact hk1) hle1
        (fun i h1 h2 => hgt i h1 (by omega)), by omega, hk1, hsame.trans hsm, ha', hs''⟩

set_option maxHeartbeats 10000000 in
/-- The nontrivial splitter: `jge` not taken, the scan for the cell's end. -/
theorem blkN0 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (hd : D65 E st w b v s) (hv : v < n) (hn : n ≤ 64)
    (hpv : E.level < st.ptn[v]!) (hinv : StInv n E.level st) (hlv : E.level < 2147483648) :
    Eventually (step1 refine1Prog.toExecutable)
      (ScanPost E (stA st v) v s (refine1Prog.toExecutable.addrOf 74))
      ⟨s, refine1Prog.toExecutable.addrOf 65⟩ := by
  sym => kstep 1; tactic =>
  simp only [hd.sf, hd.of, show decide (E.level < st.ptn[v]!) = true from by simp; omega,
    show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  sym => kstep 2; tactic =>
  refine ckpt fun s' hs' => ?_
  have hsm : Same s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hd' : s'.regs.rdx.toBitVec = cellAddr 4 E.pp v := by subst hs'; exact hd.rdx
  have ha' : s'.regs.rax.toBitVec = BitVec.ofNat 64 v := by
    subst hs'
    show BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rdi.toNat) = _
    rw [← UInt64.toNat_toBitVec, hd.rdi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear hs'
  have hinvA : StInv n E.level (stA st v) := ⟨⟨hinv.ok.labSize, hinv.ok.labOk, hinv.ok.ptnSize,
    hinv.ok.ptnEnd⟩, hinv.ptnSmall, hinv.ncSmall, hinv.hint, hinv.maxpos, hinv.code⟩
  have h := scan_loop E (stA st v) _ b s hd.at_.mem hlv hd.lev hinvA hn v (n - v) v s' rfl
    (Nat.le_refl _) hv (fun i h1 h2 => by rw [show i = v by omega]; exact hpv) hsm hd' ha'
  exact h

set_option maxHeartbeats 10000000 in
/-- After the scan: `workset0 = 0`, the code `mash(code, split1 + split2)`, to `0x408948`. -/
theorem blkX {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s0 s : MachineData) (v j : Nat) (hd : D65 E st w b v s0) (hsm : Same s0 s) (hn : n ≤ 64)
    (hvj : v < j) (hjn : j < n) (hce : Hex.GraphIso.Nauty.cellEnd st.ptn E.level v = j)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 j)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (j - 1))
    (hinv : StInv n E.level st) (hnc : st.numcells < n) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 81 ∧ NtEntry E (stS st v j) v j t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 74⟩ := by
  have hat : At E (stA st v) (w &&& ~~~bitAt v) b s :=
    hd.at_.congr hsm.dmem hsm.rsp hsm.df hsm.rom
  obtain ⟨F1, h1⟩ := hat.mem.slot .ws0
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt s.dmem _ 8 0 = dm1
  have hdm' : dm1 = Mem.storeInt s.dmem (E.a + BitVec.ofNat 64 FrameF.ws0.off) FrameF.ws0.width 0 := by
    rw [← hdm]
    congr 1
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  have hm1 := hat.mem.setSlot .ws0 0
  have hab1 := hat.base.rom.2.store h1 (Int.toBytes_length _ _) 0
  rw [← hdm'] at hm1 hab1
  clear hdm hdm'
  obtain ⟨F2, h2⟩ := (show MemAt E (setF b .ws0 0) (Body E (stA st v) (w &&& ~~~bitAt v))
    { s with dmem := dm1 } from hm1).slot .code
  sym =>
  kstep 3
  tactic =>
  rename_i vx _
  have hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 st.longcode ^^^ 0x6b1d#64 := by
    rw [hsm.r9]; exact hd.r9
  have hrdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 v := by rw [hsm.rdi]; exact hd.rdi
  have hvx : BitVec.setWidth 64 vx = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j)) := by
    simp (config := { zetaDelta := true }) only [hr9, hrdi, hrax, address_size, ofNat_toNat_u64,
      BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_disp_zero, BitVec.add_zero, ofNat_toNat_shr0,
      ofNat_toNat_bv]
    rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one,
      show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v + BitVec.ofNat 64 j)) =
        BitVec.ofNat 64 (v + j) by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega]
    exact mash_bv _ _ hinv.code (by omega)
  clear_value vx
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hdm : Mem.storeInt dm1 _ 8 _ = dm2
  have hdm' : dm2 = Mem.storeInt dm1 (E.a + BitVec.ofNat 64 FrameF.code.off) FrameF.code.width
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j))).toInt := by
    rw [← hdm, hvx]
    congr 1
    all_goals first
      | (simp only [ofNat_toNat_bv]; done)
      | (kaddr; simp only [Int64.reduceToInt, FrameF.off]; rw [hat.base.rsp]; bv_omega)
  have hm2 := (show MemAt E (setF b .ws0 0) (Body E (stA st v) (w &&& ~~~bitAt v))
    { s with dmem := dm1 } from hm1).setSlot .code
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j))).toInt
  have hab2 := hab1.store h2 (Int.toBytes_length _ _)
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j))).toInt
  rw [← hdm'] at hm2 hab2
  clear hdm hdm'
  sym => kstep 2; tactic =>
  rename_i vz _
  have hz : (vz == BitVec.zero 32) = false := by
    simp (config := { zetaDelta := true }) only [hrdi, hrax, ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat_toNat_bv, ofNat_toNat_u64]
    rw [sw32r, sw32r, (sub_flags v j (by omega) (by omega)).2.2]
    simp only [decide_eq_false_iff_not]; omega
  clear_value vz
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine ckpt fun s3 hs3 => ?_
  have e3 : s3.regs.rsp = s.regs.rsp ∧ s3.df = s.df ∧ s3.rom = s.rom ∧ s3.dmem = dm2 ∧
      s3.regs.rax = s.regs.rax ∧ s3.regs.rcx = s.regs.rcx ∧ s3.regs.rdi = s.regs.rdi ∧
      s3.regs.rsi = s.regs.rsi ∧ s3.regs.r15 = s.regs.r15 := by
    subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs3
  obtain ⟨er, edf, erom, edm, eax, ecx, edi, esi, e15⟩ := e3
  have hsc : Scal (setF (setF b .ws0 0) .code
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j))).toInt) (stS st v j) :=
    (hat.scal.set (st' := stA st v) 0 (by decide) rfl rfl rfl).setCode _ rfl rfl rfl
  have hA : At E (stS st v j) (w &&& ~~~bitAt v) (setF (setF b .ws0 0) .code
      (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (v + j))).toInt) s3 :=
    At.mk' (by rw [er]; exact hat.base.rsp) (by rw [edf]; exact hat.base.df)
      (by rw [erom]; exact hat.base.rom.1) (by rw [edm]; exact hab2)
      ((hat.slots.set 0 (by decide)).set _ (by decide)) hsc hat.act
      (by unfold MemAt; rw [edm]; exact hm2)
  have hlev : LevelR15 E s3 := LevelR15.congr hd.lev (by rw [e15, hsm.r15])
  refine .done _ ⟨by first | trivial | rfl, _, _, hA, hlev, hinv.stS _ _, hnc, hvj, hjn, hce,
    by rw [setF_ne _ _ (by decide), setF_self], by rw [ecx, hsm.rcx]; exact hd.rcx,
    by rw [edi, hrdi, sw32r], by rw [eax, hrax, sw32r], by rw [esi, hrsi, sw32r]⟩

end G
end Track4.Fn.Refine1
