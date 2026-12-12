import Track4.Fn.Refine1.CountLoop
import Track4.Fn.Refine1.NtSetup
import Track4.Fn.Refine1.Place
import Track4.Fn.Refine1.NtWs
import Track4.Fn.Refine1.NtPure

set_option maxRecDepth 100000

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Cell
open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1 Track4.Fn.Refine1.Count

set_option hygiene false in
/-- A frame slot's address: `disp(%rsp)` with `rsp = E.a` (`hrsp`). -/
macro "faddr" : tactic => `(tactic| ((try kaddr); (try simp only [Int64.reduceToInt, FrameF.off]); (try rw [hrsp]); bv_omega))

theorem lv32 (L : Nat) :
    BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofNat 32 L)).toNat).toNat =
      BitVec.ofNat 32 L := by
  apply BitVec.eq_of_toNat_eq; simp

section Blocks
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- The cell loop's head (`L4089c0`, index 108): the cell from `c`; a singleton (`ptn[c] ≤ level`)
to index 360, else the scan for its end (index 123). -/
theorem cellHead {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (w : BitVec 64)
    (b : FrameF → Int) (s : MachineData) (c : Nat) (hok : E.Ok) (hat : At E st w b s)
    (hfx : NtFixed E ws b s) (hc1 : BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 c)
    (hc : c < n) (hinv : StInv n E.level st) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (t.pc = refine1Prog.toExecutable.addrOf 360 ∧ st.ptn[c]! ≤ E.level ∧ ∃ b',
          At E st w b' t.data ∧ NtFixed E ws b' t.data ∧
          BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 c) ∨
        (t.pc = refine1Prog.toExecutable.addrOf 123 ∧ E.level < st.ptn[c]! ∧ ∃ b',
          At E st w b' t.data ∧ NtFixed E ws b' t.data ∧
          BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 c ∧
          BitVec.ofInt 64 (b' .cell1x) = BitVec.ofNat 64 c ∧
          BitVec.ofInt 64 (b' .cell1y) = BitVec.ofNat 64 c ∧
          BitVec.ofInt 64 (b' .off4) = BitVec.ofNat 64 (4 * c) ∧
          t.data.regs.rax.toBitVec = cellAddr 4 E.pp c ∧
          t.data.regs.r13.toBitVec = BitVec.ofNat 64 c ∧
          t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level))
      ⟨s, refine1Prog.toExecutable.addrOf 108⟩ := by
  obtain ⟨⟨hrsp, hdf, hrom, habs⟩, hsl, hsc, hact, hmem⟩ := hat
  have hn := hok.n64
  have hlv := hok.levlt
  have hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w) := hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell1) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .ptn) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .level) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  try simp only [Kraken.Effects.All_require_read_access]
  have hc31 : c < 2 ^ 31 := by omega
  simp only [FrameF.width, ofInt32_bytes, ofInt64_bytes, hc1, hsl.ptn, hfx.level,
    signExtend_ofNat32' hc31]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell1x) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 8 _ = dm1
  have hm1 := slot_st hd1 hm .cell1x rfl (by faddr)
  have habs1 := abs_st hd1 habs (frame_load hm .cell1x) (Int.toBytes_length _ _) (by faddr)
  clear hd1
  clear_lets
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hm1 .cell1y) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ 8 _ = dm2
  have hm2 := slot_st hd2 hm1 .cell1y rfl (by faddr)
  have habs2 := abs_st hd2 habs1 (frame_load hm1 .cell1y) (Int.toBytes_length _ _) (by faddr)
  clear hd2
  clear_lets
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 2 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((2 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [Track4.IO.ite_True', Track4.IO.ite_False']
  sym =>
  kstep 2
  tactic =>
  rename_i vbx _
  have hshl : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 c).toNat).toNat <<< 2 =
      BitVec.ofNat 64 (4 * c) := by
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hvbx : vbx = cellAddr 4 E.pp c := by
    simp (config := { zetaDelta := true }) only [hshl, cellAddr, ofNat_toNat_shr0, BitVec.setWidth_eq]
    exact BitVec.add_comm _ _
  clear_value vbx; subst hvbx
  simp only [hshl]
  have hr13 : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 c).toNat).toNat = BitVec.ofNat 64 c := by
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  simp only [hr13]
  clear_lets
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm2 .off4) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ 8 _ = dm3
  have hm3 := slot_st hd3 hm2 .off4 rfl (by faddr)
  have habs3 := abs_st hd3 habs2 (frame_load hm2 .off4) (Int.toBytes_length _ _) (by faddr)
  clear hd3
  clear_lets
  obtain ⟨Fp, hp⟩ := MemAt.ptn (s := { s with dmem := dm3 }) hm3 hc
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hp (by kaddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  try simp only [Kraken.Effects.All_require_read_access]
  have hP31 : st.ptn[c]! < 2 ^ 31 := hinv.ptnSmall c hc
  obtain ⟨hf1, hf2, hf3⟩ := sub_flags E.level st.ptn[c]! hlv hP31
  simp only [lv32, ofInt32_bytes, arrInt, BitVec.ofInt_natCast, hf1, hf2, hf3]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : st.ptn[c]! ≤ E.level
  · simp only [show decide (E.level < st.ptn[c]!) = false from by simp; omega,
      show (false == false) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt fun s' hs' => ?_
    have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = dm3 ∧
        s'.regs.r14 = s.regs.r14 := by
      subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs'
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    refine .done _ (.inl ⟨by first | trivial | rfl, hle, _,
      At.mk' (by rw [e1]; exact hrsp) (by rw [e2]; exact hdf) (by rw [e3]; exact hrom)
        (by rw [e4]; exact habs3)
        (((hsl.set _ (by decide)).set _ (by decide)).set _ (by decide))
        (((hsc.set (f := .cell1x) _ (by decide) rfl rfl rfl).set (f := .cell1y) _ (by decide) rfl rfl rfl).set
          (f := .off4) _ (by decide) rfl rfl rfl) hact (by unfold MemAt; rw [e4]; exact hm3),
      ⟨?_, ?_, ?_, by rw [e5]; exact hfx.r14⟩, ?_⟩)
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.level
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.wperm
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.ws0
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hc1
  · simp only [show decide (E.level < st.ptn[c]!) = true from by simp; omega,
      show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    refine ckpt fun s' hs' => ?_
    have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = dm3 ∧
        s'.regs.r14 = s.regs.r14 ∧ s'.regs.rax.toBitVec = cellAddr 4 E.pp c ∧
        s'.regs.r13.toBitVec = BitVec.ofNat 64 c ∧
        s'.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level := by
      subst hs'
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
      · show BitVec.ofNat 64 (BitVec.ofNat 64 (cellAddr 4 E.pp c).toNat).toNat = _
        rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
      · simp (config := { zetaDelta := true }) only [setWidth_setWidth32, lv32, ofNat32_toNat,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear hs'
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
    refine .done _ (.inr ⟨by first | trivial | rfl, by omega, _,
      At.mk' (by rw [e1]; exact hrsp) (by rw [e2]; exact hdf) (by rw [e3]; exact hrom)
        (by rw [e4]; exact habs3)
        (((hsl.set _ (by decide)).set _ (by decide)).set _ (by decide))
        (((hsc.set (f := .cell1x) _ (by decide) rfl rfl rfl).set (f := .cell1y) _ (by decide) rfl rfl rfl).set
          (f := .off4) _ (by decide) rfl rfl rfl) hact (by unfold MemAt; rw [e4]; exact hm3),
      ⟨?_, ?_, ?_, by rw [e5]; exact hfx.r14⟩, ?_, ?_, ?_, ?_, e6, e7, e8⟩)
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.level
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.wperm
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hfx.ws0
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_ne _ _ (by decide)]; exact hc1
    · rw [setF_ne _ _ (by decide), setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [setF_ne _ _ (by decide), setF_self, BitVec.ofInt_toInt]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [setF_self, BitVec.ofInt_toInt]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- What the cell's scan leaves alone. -/
structure SameC (s0 t : MachineData) : Prop where
  dmem : t.dmem = s0.dmem
  rsp : t.regs.rsp = s0.regs.rsp
  df : t.df = s0.df
  rom : t.rom = s0.rom
  rdx : t.regs.rdx = s0.regs.rdx
  r14 : t.regs.r14 = s0.regs.r14

theorem SameC.trans {s0 s t : MachineData} (h1 : SameC s0 s) (h2 : SameC s t) : SameC s0 t :=
  ⟨h2.dmem.trans h1.dmem, h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rom.trans h1.rom,
    h2.rdx.trans h1.rdx, h2.r14.trans h1.r14⟩

/-- After the cell's scan (index 129): `r13d` the cell's end `j`, `ecx = j - 1`. -/
def CScanPost {n : Nat} (E : Env n) (st : RefineSt n) (c : Nat) (s0 : MachineData) (A129 : Int64)
    (t : MachineState) : Prop :=
  t.pc = A129 ∧ ∃ j, Hex.GraphIso.Nauty.cellEnd st.ptn E.level c = j ∧ c < j ∧ j < n ∧
    SameC s0 t.data ∧ t.data.regs.r13.toBitVec = BitVec.ofNat 64 j ∧
    t.data.regs.rcx.toBitVec = BitVec.ofNat 64 (j - 1)

set_option maxHeartbeats 10000000 in
/-- The scan for the cell's end (`L4089f8`, index 123). -/
theorem cscan {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s0 : MachineData) (hm : MemAt E b (Body E st w) s0) (hlv : E.level < 2147483648)
    (hlev : s0.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level)
    (hinv : StInv n E.level st) (hn : n ≤ 64) (c : Nat) :
    ∀ (N k : Nat) (s : MachineData), n - k = N → c ≤ k → k < n →
      (∀ i, c ≤ i → i ≤ k → E.level < st.ptn[i]!) → SameC s0 s →
      s.regs.rax.toBitVec = cellAddr 4 E.pp k → s.regs.r13.toBitVec = BitVec.ofNat 64 k →
      Eventually (step1 refine1Prog.toExecutable)
        (CScanPost E st c s0 (refine1Prog.toExecutable.addrOf 129))
        ⟨s, refine1Prog.toExecutable.addrOf 123⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro k s hN hvk hkn hgt hsame hrax hr13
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
    simp (config := { zetaDelta := true }) only [hrax, ofNat_toNat_shr0, BitVec.setWidth_eq, cellAddr]
    bv_omega
  have hva : BitVec.setWidth 64 va = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [hr13, ofNat_toNat_shr0, BitVec.setWidth_eq]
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
  have hL : BitVec.ofNat 32 s.regs.rdx.toNat = BitVec.ofNat 32 E.level := by
    rw [← hlev, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, hsame.rdx]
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
  have hrcx : BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r13.toNat) = BitVec.ofNat 64 k := by
    rw [← UInt64.toNat_toBitVec, hr13]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  by_cases hgt1 : E.level < st.ptn[k + 1]!
  · simp only [show decide (st.ptn[k + 1]! = E.level) = false from by simp; omega,
      show decide (st.ptn[k + 1]! < E.level) = false from by simp; omega,
      show (!false && false == false) = true from rfl, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt fun s' hs' => ?_
    have hsm : SameC s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hd' : s'.regs.rax.toBitVec = cellAddr 4 E.pp (k + 1) := by subst hs'; exact hvd
    have ha' : s'.regs.r13.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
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
      have hsm : SameC s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have ha' : s'.regs.r13.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
      have hs'' : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (k + 1 - 1) := by subst hs'; exact hrcx
      clear hs'
      exact .done _ ⟨rfl, k + 1, cellEnd_eq (by omega) (by rw [hinv.ok.ptnSize]; exact hk1) hle1
        (fun i h1 h2 => hgt i h1 (by omega)), by omega, hk1, hsame.trans hsm, ha', hs''⟩
    · simp only [show decide (st.ptn[k + 1]! = E.level) = false from by simp; omega,
        show decide (st.ptn[k + 1]! < E.level) = true from by simp; omega,
        show (!false && true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine ckpt fun s' hs' => ?_
      have hsm : SameC s s' := by subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have ha' : s'.regs.r13.toBitVec = BitVec.ofNat 64 (k + 1) := by subst hs'; exact hva
      have hs'' : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (k + 1 - 1) := by subst hs'; exact hrcx
      clear hs'
      exact .done _ ⟨rfl, k + 1, cellEnd_eq (by omega) (by rw [hinv.ok.ptnSize]; exact hk1) hle1
        (fun i h1 h2 => hgt i h1 (by omega)), by omega, hk1, hsame.trans hsm, ha', hs''⟩

set_option maxHeartbeats 10000000 in
/-- Indices 129 to 134: `cell2 = j - 1` into its slot, `ebx`; the `je` at 133 (`j = cell1`) is
not taken since `cell1 < j`. -/
theorem blk129 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (w : BitVec 64)
    (b : FrameF → Int) (s : MachineData) (c j : Nat) (hok : E.Ok) (hat : At E st w b s)
    (hfx : NtFixed E ws b s) (hcj : c < j) (hjn : j < n) (hinv : StInv n E.level st)
    (hend : Hex.GraphIso.Nauty.cellEnd st.ptn E.level c = j)
    (hc1 : BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 c)
    (hc1x : BitVec.ofInt 64 (b .cell1x) = BitVec.ofNat 64 c)
    (hc1y : BitVec.ofInt 64 (b .cell1y) = BitVec.ofNat 64 c)
    (ho4 : BitVec.ofInt 64 (b .off4) = BitVec.ofNat 64 (4 * c))
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 j)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (j - 1)) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 134 ∧ NtCellIn E ws st c j t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 129⟩ := by
  obtain ⟨⟨hrsp, hdf, hrom, habs⟩, hsl, hsc, hact, hmem⟩ := hat
  have hn := hok.n64
  have hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w) := hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell1) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  try simp only [Kraken.Effects.All_require_read_access]
  simp only [FrameF.width, ofInt32_bytes, hc1]
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell2) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := slot_st hd1 hm .cell2 rfl (by faddr)
  have habs1 := abs_st hd1 habs (frame_load hm .cell2) (Int.toBytes_length _ _) (by faddr)
  clear hd1
  clear_lets
  sym =>
  kstep 2
  tactic =>
  rename_i vf vst
  have hvf : vf = BitVec.ofNat 32 j - BitVec.ofNat 32 c := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr13,
      setWidth_setWidth32, ofNat32_toNat, BitVec.ofNat_toNat]
    (try rw [← UInt64.toNat_toBitVec]); (try rw [hr13])
    apply BitVec.eq_of_toNat_eq; simp
  clear_value vf; subst hvf
  obtain ⟨-, -, hf3⟩ := sub_flags j c (by omega) (by omega)
  have hzf : vst.zf = false := by
    simp (config := { zetaDelta := true }) only [hf3]; simp; omega
  clear_value vst
  sym => kstep 1; tactic =>
  simp only [hzf, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = dm1 ∧
      s'.regs.r14 = s.regs.r14 ∧ s'.regs.r13 = s.regs.r13 ∧ s'.regs.rcx = s.regs.rcx ∧
      s'.regs.rbx.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rcx.toNat) ∧
      s'.regs.rdi.toBitVec = BitVec.setWidth 64 (BitVec.ofNat 32 c) := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs'
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  have hj1 : BitVec.ofNat 32 s.regs.rcx.toNat = BitVec.ofNat 32 (j - 1) := by
    rw [← UInt64.toNat_toBitVec, hrcx]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  refine .done _ ⟨by first | trivial | rfl, _, _,
    At.mk' (by rw [e1]; exact hrsp) (by rw [e2]; exact hdf) (by rw [e3]; exact hrom)
      (by rw [e4]; exact habs1) (hsl.set _ (by decide))
      (hsc.set (f := .cell2) _ (by decide) rfl rfl rfl) hact (by unfold MemAt; rw [e4]; exact hm1),
    ⟨?_, ?_, ?_, by rw [e5]; exact hfx.r14⟩, ⟨hinv, hinv.ncSmall, hcj, hjn, hend⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setF_ne _ _ (by decide)]; exact hfx.level
  · rw [setF_ne _ _ (by decide)]; exact hfx.wperm
  · rw [setF_ne _ _ (by decide)]; exact hfx.ws0
  · rw [setF_ne _ _ (by decide)]; exact hc1
  · rw [setF_ne _ _ (by decide)]; exact hc1x
  · rw [setF_ne _ _ (by decide)]; exact hc1y
  · rw [setF_ne _ _ (by decide)]; exact ho4
  · rw [setF_self, BitVec.ofInt_toInt]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, ofNat32_toNat, hj1]
  · rw [e6, hr13]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [e8, hj1]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [e7, hrcx]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · rw [e9]; apply BitVec.eq_of_toNat_eq; simp <;> omega
set_option maxHeartbeats 10000000 in
/-- `L408d7e` (index 360): `cell1 := e + 1`; back to the cell loop's head (index 108) when
`e + 1 < n`, else `r15d := level` and index 366. -/
theorem blk360 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (w : BitVec 64)
    (b : FrameF → Int) (s : MachineData) (e : Nat) (hok : E.Ok) (hat : At E st w b s)
    (hfx : NtFixed E ws b s) (hc1 : BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 e)
    (hen : e < n) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (t.pc = refine1Prog.toExecutable.addrOf 108 ∧ e + 1 < n ∧ ∃ b',
          At E st w b' t.data ∧ NtFixed E ws b' t.data ∧
          BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 (e + 1)) ∨
        (t.pc = refine1Prog.toExecutable.addrOf 366 ∧ n ≤ e + 1 ∧ ∃ b',
          At E st w b' t.data ∧ LevelR15 E t.data))
      ⟨s, refine1Prog.toExecutable.addrOf 360⟩ := by
  obtain ⟨⟨hrsp, hdf, hrom, habs⟩, hsl, hsc, hact, hmem⟩ := hat
  have hn := hok.n64
  have hm : s.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ Body E st w) := hmem
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell1) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic => exact sep_at_eq (frame_load hm .cell1) (by faddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [FrameF.width, ofInt32_bytes, hc1, one_add_ofNat32]
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := slot_st hd1 hm .cell1 rfl (by faddr)
  have habs1 := abs_st hd1 habs (frame_load hm .cell1) (Int.toBytes_length _ _) (by faddr)
  clear hd1
  clear_lets
  refine ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = s.regs ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = dm1 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨er, edf, erom, edm⟩ := e1
  rw [← edm] at hm1 habs1
  clear edm
  have hrsp1 : s1.regs.rsp.toBitVec = E.a := by rw [er]; exact hrsp
  clear hm
  have hmA : MemAt E (setF b .cell1 (BitVec.ofNat 32 (e + 1)).toInt) (Body E st w) s1 := hm1
  obtain ⟨bs, F1, hbl, hbv, hn1⟩ := hmA.nArg
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm1 .cell1) (by kaddr; (try simp only [Int64.reduceToInt, FrameF.off]); rw [hrsp1]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hn1 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hrsp1]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [setF_self, FrameF.width, ofInt32_bytes, BitVec.ofInt_toInt, hbv, ofNat32_toNat,
    setWidth_setWidth32, BitVec.ofInt_natCast]
  refine gen_status _ _ fun sf hsf => ?_
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (((e + 1 : Nat) : Int) < n) := by
    rw [← hsf]
    exact (cond_g32 (BitVec.ofNat 32 n) (BitVec.ofNat 32 (e + 1))).trans
      (by rw [toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)])
  clear hsf
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hsl1 := hsl.set (f := .cell1) (BitVec.ofNat 32 (e + 1)).toInt (by decide)
  have hsc1 := hsc.set (f := .cell1) (st' := st) (BitVec.ofNat 32 (e + 1)).toInt (by decide) rfl rfl rfl
  have hfx1 : NtFixed E ws (setF b .cell1 (BitVec.ofNat 32 (e + 1)).toInt) s1 :=
    ⟨by rw [setF_ne _ _ (by decide)]; exact hfx.level, by rw [setF_ne _ _ (by decide)]; exact hfx.wperm,
      by rw [setF_ne _ _ (by decide)]; exact hfx.ws0, by rw [er]; exact hfx.r14⟩
  have hat1 : At E st w (setF b .cell1 (BitVec.ofNat 32 (e + 1)).toInt) s1 :=
    At.mk' hrsp1 (by rw [edf]; exact hdf) (by rw [erom]; exact hrom) habs1 hsl1 hsc1 hact hm1
  clear hm1 habs1 hmA hn1
  by_cases hlt : e + 1 < n
  · simp only [show decide (((e + 1 : Nat) : Int) < n) = true by simp; omega, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ckpt fun s' hs' => ?_
    have e : s'.regs.rsp = s1.regs.rsp ∧ s'.regs.r14 = s1.regs.r14 ∧ s'.df = s1.df ∧
        s'.rom = s1.rom ∧ s'.dmem = s1.dmem := by
      subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs'
    obtain ⟨g1, g5, g2, g3, g4⟩ := e
    refine .done _ (.inl ⟨by first | trivial | rfl, hlt, _, hat1.congr g4 g1 g2 g3,
      ⟨hfx1.level, hfx1.wperm, hfx1.ws0, by rw [g5]; exact hfx1.r14⟩,
      by rw [setF_self, BitVec.ofInt_toInt]⟩)
  · simp only [show decide (((e + 1 : Nat) : Int) < n) = false by simp; omega, Bool.false_eq_true,
      ↓reduceIte]
    have hm2 : s1.dmem =⋆ (frameR E.a).At (setF b .cell1 (BitVec.ofNat 32 (e + 1)).toInt) ⋆
        (Above E ⋆ Body E st w) := hat1.mem
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq (frame_load hm2 .level) (by kaddr; (try simp only [Int64.reduceToInt, FrameF.off]); rw [hrsp1]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    try simp only [Kraken.Effects.All_require_read_access]
    refine ckpt fun s' hs' => ?_
    have e : s'.regs.rsp = s1.regs.rsp ∧ s'.df = s1.df ∧ s'.rom = s1.rom ∧ s'.dmem = s1.dmem ∧
        s'.regs.r15.toBitVec.setWidth 32 = BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4
          (setF b .cell1 (BitVec.ofNat 32 (e + 1)).toInt .level))) := by
      subst hs'; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [FrameF.width, setWidth_setWidth32]
    clear hs'
    obtain ⟨g1, g2, g3, g4, g5⟩ := e
    refine .done _ (.inr ⟨by first | trivial | rfl, by omega, _, hat1.congr g4 g1 g2 g3, ?_⟩)
    unfold LevelR15
    rw [g5, ofInt32_bytes, setF_ne _ _ (by decide)]
    exact hfx.level
end Blocks

theorem bkB_of_mem {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {s : MachineData} (hok : E.Ok) (h : MemAt E b (Body E st w) s) :
    0 ≤ E.nb .bucket ∧ E.nb .bucket + 4 * E.bkN ≤ 2 ^ 47 := by
  unfold MemAt Body BodyS Scratch WorkB at h
  have h1 : s.dmem =⋆ DynBlock 4 (E.nb .bucketSz) (E.nb .bucket) ⋆ (Owned (4 * n) E.pcnt ⋆
      ((frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
        (CellsAt 4 E.pl (arrInt st.lab) n ⋆ (CellsAt 4 E.pp (arrInt st.ptn) n ⋆
          (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆ (naugraphR.At E.nb ⋆
            (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
              (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆
                (Owned 4 E.pcode ⋆ E.Rest)))))))))))) := by
    ecancel
  obtain ⟨m1, m2, -, -, hb1, -⟩ := h1
  exact DynBlock.bound hb1 (by have := hok.bcap; omega)

/-- The cell loop's head (index 108): the next cell from `c`, the live state `stc` with the
pass invariant `NI` (snapshot `st0`, result `R`). -/
def CL {n : Nat} (E : Env n) (ws : VSet n) (st0 R : RefineSt n) (c : Nat) (s : MachineData) :
    Prop :=
  ∃ stc w b, At E stc w b s ∧ NtFixed E ws b s ∧ BitVec.ofInt 32 (b .cell1) = BitVec.ofNat 32 c ∧
    c < n ∧ Nt.NI E.ctx E.level ws st0 R stc c

set_option maxHeartbeats 10000000 in
/-- **The nontrivial pass's cell loop** (indices 108 to 366, dense image). -/
theorem cell_loop {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.r.toNat % 16 = 8) (hok : E.Ok)
    (ws : VSet n) (st0 R : RefineSt n) (h0 : Hex.GraphIso.Nauty.StOk n E.level st0)
    (hn0 : st0.numcells < n) :
    ∀ (N c : Nat) (s : MachineData), n - c = N → CL E ws st0 R c s →
      Eventually (step1 denseProg.toExecutable)
        (fun t => t.pc = A049 366 ∧ AfterPass E R t.data) ⟨s, A049 108⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro c s hN ⟨stc, w, b, hat, hfx, hc1, hc, hni⟩
  have hinv := Nt.ni_inv hni hc hn0
  have after : ∀ (e : Nat) (st' : RefineSt n) (t : MachineData), c ≤ e → e < n →
      Nt.NI E.ctx E.level ws st0 R st' (e + 1) → NtCellOut E ws st' e t →
      Eventually (step1 denseProg.toExecutable)
        (fun t => t.pc = A049 366 ∧ AfterPass E R t.data) ⟨t, A049 360⟩ := by
    intro e st' t hce hen hni' ⟨w', b', hat', hfx', hc1'⟩
    refine eventually_trans _ _ _ _ (lift049 (k := 360)
      (P := fun A t => (t.pc = A 108 ∧ e + 1 < n ∧ ∃ b'', At E st' w' b'' t.data ∧
          NtFixed E ws b'' t.data ∧ BitVec.ofInt 32 (b'' .cell1) = BitVec.ofNat 32 (e + 1)) ∨
        (t.pc = A 366 ∧ n ≤ e + 1 ∧ ∃ b'', At E st' w' b'' t.data ∧ LevelR15 E t.data))
      (blk360 E ws st' w' b' t e hok hat' hfx' hc1' hen)) ?_
    rintro ⟨d, pc⟩ (⟨hpc, hlt, b'', h1, h2, h3⟩ | ⟨hpc, hge, b'', h1, h2⟩)
    · simp only at hpc; subst hpc
      exact ih (n - (e + 1)) (by omega) (e + 1) d rfl ⟨st', w', b'', h1, h2, h3, hlt, hni'⟩
    · simp only at hpc; subst hpc
      rw [Nt.ni_end hni' (by omega)]
      exact .done _ ⟨rfl, w', b'', h1, h2⟩
  refine eventually_trans _ _ _ _ (lift049 (k := 108)
    (P := fun A t => (t.pc = A 360 ∧ stc.ptn[c]! ≤ E.level ∧ ∃ b',
          At E stc w b' t.data ∧ NtFixed E ws b' t.data ∧
          BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 c) ∨
        (t.pc = A 123 ∧ E.level < stc.ptn[c]! ∧ ∃ b',
          At E stc w b' t.data ∧ NtFixed E ws b' t.data ∧
          BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 c ∧
          BitVec.ofInt 64 (b' .cell1x) = BitVec.ofNat 64 c ∧
          BitVec.ofInt 64 (b' .cell1y) = BitVec.ofNat 64 c ∧
          BitVec.ofInt 64 (b' .off4) = BitVec.ofNat 64 (4 * c) ∧
          t.data.regs.rax.toBitVec = cellAddr 4 E.pp c ∧
          t.data.regs.r13.toBitVec = BitVec.ofNat 64 c ∧
          t.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 E.level))
    (cellHead E ws stc w b s c hok hat hfx hc1 hc hinv)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hle, b1, h1, h2, h3⟩ | ⟨hpc, hgt, b1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)
  · simp only at hpc; subst hpc
    have hce : Hex.GraphIso.Nauty.cellEnd stc.ptn E.level c = c :=
      cellEnd_eq (Nat.le_refl _) (by rw [hinv.ok.ptnSize]; exact hc) hle (fun k h1 h2 => by omega)
    have hn' := Nt.ni_next hni hc h0 hok.levlt
    rw [← Nt.ni_cellEnd hni hc h0, hce, Nt.nontrivialCell_self] at hn'
    exact after c stc d (Nat.le_refl _) hc hn' ⟨w, b1, h1, h2, h3⟩
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (lift049 (k := 123)
      (P := fun A t => CScanPost E stc c d (A 129) t)
      (cscan E stc w b1 d h1.mem hok.levlt h9 hinv hok.n64 c (n - c) c d rfl (Nat.le_refl _) hc
        (fun i hi1 hi2 => by rw [show i = c by omega]; exact hgt)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h7 h8)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, j, hj, hcj, hjn, hsame, hr13, hrcx⟩
    simp only at hpc; subst hpc
    have hat2 : At E stc w b1 d2 := h1.congr hsame.dmem hsame.rsp hsame.df hsame.rom
    have hfx2 : NtFixed E ws b1 d2 := ⟨h2.level, h2.wperm, h2.ws0, by rw [hsame.r14]; exact h2.r14⟩
    have hbkB := bkB_of_mem hok hat2.mem
    refine eventually_trans _ _ _ _ (lift049 (k := 129)
      (P := fun A t => t.pc = A 134 ∧ NtCellIn E ws stc c j t.data)
      (blk129 E ws stc w b1 d2 c j hok hat2 hfx2 hcj hjn hinv hj h3 h4 h5 h6 hr13 hrcx)) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc, hin⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (Count.nt_count' E hR hal ws stc c j d3 hok hin) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc, hcnt⟩
    simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (Place.nt_place' E ws stc c j d4 hok hcnt hbkB) ?_
    rintro ⟨d5, pc5⟩ ⟨hpc, hout⟩
    simp only at hpc; subst hpc
    have hn' := Nt.ni_next hni hc h0 hok.levlt
    rw [← Nt.ni_cellEnd hni hc h0, hj] at hn'
    exact after j _ d5 (by omega) hjn hn' hout

set_option maxHeartbeats 10000000 in
/-- **The nontrivial pass** (indices 81 to 366, dense image): the splitter set, its code, the
cell loop; HexGraphIso's `refineNontrivial`. -/
theorem nt_pass {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.r.toNat % 16 = 8) (hok : E.Ok)
    (st : RefineSt n) (v j : Nat) (s : MachineData) (h : NtEntry E st v j s) :
    Eventually (step1 denseProg.toExecutable)
      (fun t => t.pc = A049 366 ∧
        AfterPass E (Hex.GraphIso.Nauty.refineNontrivial E.ctx E.level v j st) t.data)
      ⟨s, A049 81⟩ := by
  obtain ⟨w, b, hat, hlev, hinv, hnc, hvj, hjn, hend, hws0, hrcx, hrdi, hrax, hrsi⟩ := h
  have hn := hok.n64
  refine eventually_trans _ _ _ _ (lift049 (k := 81)
    (P := fun A t => t.pc = A 84 ∧ WsF E s t.data ∧ t.data.regs.rcx = s.regs.rcx ∧
      t.data.regs.rdx.toBitVec = 0#64)
    (blkW0 E st w b s hat)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hw1, hrc1, hrd1⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (lift049 (k := 84)
    (P := fun A t => t.pc = A 91 ∧ WsF E s t.data ∧
      SetRep (fun _ => t.data.regs.rdx.toBitVec) 1 (Hex.GraphIso.Nauty.worksetOf n st.lab v j))
    (ws_loop E st w b s v j hat hinv hok (by omega) hjn (by omega) hrsi _ v d1 rfl
      (Nat.le_refl _) (by omega) hw1 (by rw [hrc1]; exact hrcx)
      (by rw [hrd1, Nat.sub_self]; exact NautyVerified.Spec.setRep_empty (by omega)))) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hw2, hrep⟩
  simp only at hpc; subst hpc
  have hat2 : At E st w b d2 := hat.congr hw2.dmem hw2.rsp hw2.df hw2.rom
  generalize hbS : setF (setF b .ws0 d2.regs.rdx.toBitVec.toInt) .code
    (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash st.longcode (j - v + 1))).toInt = bS
  have hwsS : bS .ws0 = d2.regs.rdx.toBitVec.toInt := by
    rw [← hbS, setF_ne _ _ (by decide), setF_self]
  refine eventually_trans _ _ _ _ (lift049 (k := 91)
    (P := fun A t => t.pc = A 99 ∧ At E (stN st v j) w bS t.data ∧ t.data.regs.r15 = d2.regs.r15)
    (hbS ▸ blkS1 E st w b d2 v j hat2 hinv hvj hjn hn (by rw [hw2.rax]; exact hrax)
      (by rw [hw2.rdi]; exact hrdi))) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, hat3, h15⟩
  simp only at hpc; subst hpc
  have hlev3 : LevelR15 E d3 := hlev.congr (by rw [h15, hw2.r15])
  refine eventually_trans _ _ _ _ (liftN (k := 99)
    (F := fun A t => t.pc = A 108 ∧ ∃ b', At E (stN st v j) w b' t.data ∧
        BitVec.ofInt 32 (b' .level) = BitVec.ofNat 32 E.level ∧
        BitVec.ofInt 64 (b' .wperm) = E.wpp ∧ b' .ws0 = bS .ws0 ∧
        t.data.regs.r14.toBitVec = E.bkp ∧ BitVec.ofInt 32 (b' .cell1) = BitVec.ofNat 32 0)
    (fun hrip => blkS2 E (stN st v j) w bS d3 hrip hat3 hlev3 hok.n0 hn)) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc, b4, hat4, hl4, hwp4, hws4, h14, hc14⟩
  simp only at hpc; subst hpc
  have hni := Nt.ni_start E.ctx E.level v j st hinv
  exact cell_loop E hR hal hok _ (stN st v j) _
    ⟨hinv.ok.labSize, hinv.ok.labOk, hinv.ok.ptnSize, hinv.ok.ptnEnd⟩ hnc (n - 0) 0 d4 rfl
    ⟨stN st v j, w, b4, hat4,
      ⟨hl4, hwp4, by rw [hws4, hwsS, BitVec.ofInt_toInt]; exact hrep, h14⟩, hc14, hok.n0, hni⟩

end Track4.Fn.Refine1.Cell

