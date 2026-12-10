import Kraken.Tactics
import Programs
import Scan

namespace KrakenPilot

abbrev leaf := leafProgram

theorem extractedLeaf : progO2.dropWhile (fun d => !d.isLabel "nextelement") = leaf := rfl

theorem sameLeaf : progOs.dropWhile (fun d => !d.isLabel "nextelement") = leaf := rfl

variable [Kraken.WellFormedLayout leaf]

private abbrev At (pc : Nat) (s : MachineData) (P : MachineState → Prop) :=
  Eventually (step1 leaf.toExecutable) P ⟨s, leaf.toExecutable.addrOf pc⟩

private abbrev Frame (s t : MachineData) : Prop :=
  t.dmem = s.dmem ∧ t.df = s.df ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

private theorem found (s : MachineData) (hn : s.regs.rax.toBitVec ≠ 0) :
    At 21 s fun st => st.pc = leaf.toExecutable.addrOf 26 ∧ Frame s st.data ∧
      st.data.regs.rax.toBitVec.setWidth 32 =
        (s.regs.r8.toBitVec.setWidth 32 <<< 6) + s.regs.rax.toBitVec.clz.setWidth 32 := by
  unfold At
  sym => kstep 3; tactic =>
  rename_i count
  have hc : count = 6 := rfl
  simp only [hc, Nat.reduceLT, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af ofl
  sym => kstep 1; tactic =>
  apply Eventually.done
  have hn' := hn
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, beq_iff_eq, hn', ite_false, and_self, true_and]
  have hcl := BitVec.clz_lt_iff_ne_zero.mpr hn
  rw [show BitVec.ofNat 32 s.regs.r8.toNat = s.regs.r8.toBitVec.setWidth 32 from rfl]
  have undo (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  simp only [undo]
  congr 1
  have small : ∀ k : Fin 64, ((63#64 - BitVec.ofNat 64 k.val).setWidth 32 ^^^ 63#32) =
      (BitVec.ofNat 64 k.val).setWidth 32 := by decide
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    small ⟨s.regs.rax.toBitVec.clz.toNat, hcl⟩


omit [Kraken.WellFormedLayout leaf] in
@[kspec] private theorem loadKnown (s : MachineData) (addr : BitVec 64) (w : Width)
    (ret : w.type → MachineData → Effects) (v : Int)
    (hread : Mem.loadInt s.dmem addr w.bytes = some v) :
    s.load addr w ret = Kraken.require_access .require_read_access addr (UInt64.ofNat w.bytes)
      (fun _ => ret (.ofInt _ v) s) := by
  simp only [MachineData.load, hread]

private theorem retAt (pc : Nat) (hp : pc = 20 ∨ pc = 26) (s : MachineData) (ra : Int64)
    (hr : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)) :
    At pc s (fun st => st.pc = ra ∧ st.data.regs = {s.regs with rsp := s.regs.rsp + 8} ∧
      st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  unfold At
  rcases hp with rfl | rfl <;> (sym =>
    kstep 1
    kstep 0
    tactic =>
      apply Eventually.done
      exact ⟨by simp, rfl, rfl, rfl⟩)

private theorem loadWord (s : MachineData) (x : BitVec 64)
    (hr : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 8) 8 = some (x.toNat : Int)) :
    At 11 s (fun st => st.pc = leaf.toExecutable.addrOf 13 ∧ Frame s st.data ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rax.toBitVec = x) := by
  unfold At
  sym =>
    kstep 1
    case hread =>
      tactic =>
        simpa (config := { zetaDelta := true }) [BitVec.ofInt_mul] using hr
    kstep 0
    tactic =>
      apply Eventually.done
      exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, by simp⟩

private theorem testWord (s : MachineData) :
    At 13 s (fun st => st.pc = leaf.toExecutable.addrOf (if s.regs.rax = 0 then 16 else 21) ∧
      st.data.regs = s.regs ∧ st.data.dmem = s.dmem ∧ st.data.df = s.df) := by
  unfold At
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  by_cases h : s.regs.rax = 0
  · simp only [hv, h]
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩
  · have h' : s.regs.rax.toBitVec ≠ BitVec.zero 64 := fun e => h (UInt64.eq_of_toBitVec_eq e)
    simp only [hv, beq_eq_false_iff_ne.mpr h', Bool.not_false, if_true, if_neg h]
    exact Eventually.done _ ⟨rfl, rfl, rfl, rfl⟩

private theorem advance (s : MachineData) :
    At 16 s (fun st => let u := s.regs.r8.toBitVec.setWidth 32 + 1
      st.pc = leaf.toExecutable.addrOf (if u < s.regs.rsi.toBitVec.setWidth 32 then 11 else 19) ∧
      Frame s st.data ∧ st.data.regs.r8.toBitVec = u.setWidth 64) := by
  unfold At
  sym => kstep 3; tactic =>
  let u := s.regs.r8.toBitVec.setWidth 32 + 1
  let m := s.regs.rsi.toBitVec.setWidth 32
  have hcarry : ((u-m).unsigned != u.unsigned - m.unsigned) = decide (u < m) := by
    have hu := u.isLt
    have hm := m.isLt
    by_cases h : u.toNat < m.toNat <;>
      simp [BitVec.unsigned, BitVec.toNat_sub, BitVec.lt_def, h] <;> omega
  rename_i v1 flag1 v2 flag2
  have hv1 : v1 = u := by simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hread : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 v1).toNat).toNat = u := by
    rw [hv1]
    simp only [BitVec.ofNat_toNat]
    bv_decide
  have hv2 : v2 = u - m := by
    dsimp only [v2]
    simp only [Nat.shiftRight_zero, hread, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1 <;> bv_decide
  split <;> rename_i h <;> apply Eventually.done <;>
    refine ⟨?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, congrArg (BitVec.setWidth 64) hv1⟩
  · rw [hv2, hread] at h
    change ((u-m).unsigned != u.unsigned - m.unsigned) = true at h
    rw [hcarry, decide_eq_true_eq] at h
    exact congrArg leaf.toExecutable.addrOf (if_pos h).symm
  · rw [hv2, hread] at h
    change ¬ ((u-m).unsigned != u.unsigned - m.unsigned) = true at h
    rw [hcarry, decide_eq_true_eq] at h
    exact congrArg leaf.toExecutable.addrOf (if_neg h).symm

private theorem clearIndex (s : MachineData) :
    At 0 s (fun st => st.pc = leaf.toExecutable.addrOf 2 ∧ Frame s st.data ∧
      st.data.regs.r8 = 0 ∧ st.data.regs.rdx = s.regs.rdx) := by
  unfold At
  sym => kstep 1; tactic =>
  exact Eventually.done _ ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    by simp (config := {zetaDelta := true}), rfl⟩

private theorem jumpSign (s : MachineData) (P : MachineState → Prop)
    (h : At (if s.status.sf then 11 else 4) s P) : At 3 s P := by
  unfold At
  apply step_at (d := leaf[3]) rfl
  letI := leaf.toExecutable.labels
  change Kraken.Effects.All _ (if s.status.sf then
    .done ⟨s, Kraken.label! "L7"⟩ else .done ⟨s, leaf.toExecutable.addrOf 4⟩)
  rw [Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := leaf) (k := 11) rfl)]
  cases hz : s.status.sf <;> simpa only [hz, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All, At] using h

private theorem enter (s : MachineData) :
    At 0 s (fun st => st.pc = leaf.toExecutable.addrOf
      (if (s.regs.rdx.toBitVec.setWidth 32).msb then 11 else 4) ∧ Frame s st.data ∧
      st.data.regs.r8 = 0 ∧ st.data.regs.rdx = s.regs.rdx) := by
  refine eventually_trans _ _ _ _ (clearIndex s) ?_
  rintro ⟨t, pc⟩ ⟨rfl, fr, hi, hd⟩
  dsimp only at *
  by_cases h : (s.regs.rdx.toBitVec.setWidth 32).msb = true <;> simp only [h, ↓reduceIte]
  all_goals
    sym => kstep 1; tactic =>
    rename_i v _
    have hv : v = s.regs.rdx.toBitVec.setWidth 32 := by
      simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, BitVec.and_self, hd]
    apply jumpSign
    simp only [hv, h, ↓reduceIte]
    exact Eventually.done _ ⟨rfl, fr, hi, hd⟩

private theorem setup (s : MachineData) :
    At 4 s (fun st => st.pc = leaf.toExecutable.addrOf 8 ∧ Frame s st.data ∧
      st.data.regs.r8.toBitVec = ((s.regs.rdx.toBitVec.setWidth 32 >>> 6).setWidth 64) ∧
      st.data.regs.rcx.toBitVec = ((s.regs.rdx.toBitVec.setWidth 32).setWidth 64) ∧
      st.data.regs.rax.toBitVec = 0x7fffffffffffffff) := by
  unfold At
  sym => kstep 2; tactic =>
  rename_i count
  have hc : count = 6 := rfl
  simp only [hc, Nat.reduceLT, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  intro af ofl
  sym => kstep 2; tactic =>
  apply Eventually.done
  refine ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_, rfl⟩ <;>
    simp (config := {zetaDelta := true}) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] <;> rw [show BitVec.ofNat 32 s.regs.rdx.toNat = s.regs.rdx.toBitVec.setWidth 32 from rfl] <;> bv_decide

private theorem shiftMask (s : MachineData) :
    At 8 s (fun st => st.pc = leaf.toExecutable.addrOf 9 ∧ Frame s st.data ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rax.toBitVec =
        s.regs.rax.toBitVec >>> (s.regs.rcx.toNat % 64)) := by
  unfold At
  sym => kstep 1; tactic =>
  rename_i count
  have hc : count = s.regs.rcx.toNat % 64 := by
    dsimp [count]
    rw [show 63 = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    simp [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd]
  have hlt : count < 64 := hc ▸ Nat.mod_lt _ (by decide)
  split
  · rename_i hz
    apply Eventually.done
    refine ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, ?_⟩
    have hzero : count = 0 := by simpa using hz
    simp [← hc, hzero]
  · simp only [hlt, ↓reduceIte, Kraken.Effects.All]
    intro af
    split <;> simp only [Kraken.Effects.All] <;> try intro ofl
    all_goals
      apply Eventually.done
      exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, by simp [hc]⟩

private theorem readMasked (s : MachineData) (x : BitVec 64)
    (hr : Mem.loadInt s.dmem (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 8) 8 = some (x.toNat : Int)) :
    At 9 s (fun st => st.pc = leaf.toExecutable.addrOf 13 ∧ Frame s st.data ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.rax.toBitVec = x &&& s.regs.rax.toBitVec) := by
  unfold At
  sym =>
    kstep 1
    case hread => tactic => simpa (config := {zetaDelta := true}) [BitVec.ofInt_mul] using hr
    kstep 1
    tactic =>
      exact Eventually.done _ ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl,
        by simp (config := {zetaDelta := true}) [BitVec.and_comm]⟩

private theorem missing (s : MachineData) :
    At 19 s (fun st => st.pc = leaf.toExecutable.addrOf 20 ∧ Frame s st.data ∧
      st.data.regs.rax.toBitVec.setWidth 32 = -1) := by
  unfold At
  sym => kstep 1; tactic =>
  exact Eventually.done _ ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩

private theorem Frame.trans {s t u : MachineData} (a : Frame s t) (b : Frame t u) : Frame s u := by
  unfold Frame at *
  grind

/-- A continuation may use the caller's return address and all saved registers.
    This leaf additionally preserves the entire data memory. -/
structure Returns (t s : MachineData) (r : Int) : Prop where
  value : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 r
  sp : s.regs.rsp = t.regs.rsp + 8
  saved : s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15
  mem : s.dmem = t.dmem
  df : s.df = t.df

private structure Input (t : MachineData) (ra : Int64) (ws : Nat → BitVec 64) (m : Nat) : Prop where
  words : ∀ i < m, Mem.loadInt t.dmem (t.regs.rdi.toBitVec + .ofNat 64 i * 8) 8 =
    some ((ws i).toNat : Int)
  count : t.regs.rsi.toBitVec.setWidth 32 = .ofNat 32 m
  bound : 64*m < 2^31
  retAddr : Mem.loadInt t.dmem t.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int)

private theorem finishRet {s t : MachineData} {ra : Int64} {ws m} (h : Input t ra ws m)
    (fr : Frame t s) {pc : Nat} (hp : pc = 20 ∨ pc = 26) {r : Int}
    (result : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 r) :
    At pc s (fun st => st.pc = ra ∧ Returns t st.data r) := by
  apply eventually_weaken _ _ _ _ _ (retAt pc hp s ra (by simpa only [fr.1, fr.2.2.1] using h.retAddr))
  rintro ⟨u, addr⟩ ⟨rfl, regs, mem, df⟩
  dsimp only at *
  refine ⟨rfl, ⟨by simpa [regs] using result, by simp [regs, fr.2.2.1],
    ?_, mem.trans fr.1, df.trans fr.2.1⟩⟩
  simp only [regs]
  exact fr.2.2.2.2.2

private theorem scanLoop {t : MachineData} {ra ws m} (input : Input t ra ws m)
    (fuel w : Nat) (x : BitVec 64) (endAt : w + fuel = m) (hw : w < m)
    (s : MachineData) (fr : Frame t s) (index : s.regs.r8.toBitVec = .ofNat 64 w)
    (word : s.regs.rax.toBitVec = x) :
    At 13 s (fun st => st.pc = ra ∧ Returns t st.data (scan ws w x fuel)) := by
  have bound := input.bound
  induction fuel generalizing w x s with
  | zero => omega
  | succ k ih =>
    refine eventually_trans _ _ _ _ (testWord s) ?_
    rintro ⟨u, pc⟩ ⟨rfl, regs, mem, df⟩
    dsimp only at *
    have fu : Frame t u := Frame.trans fr (by simp [Frame, regs, mem, df])
    by_cases hx : x = 0
    · rw [hx] at word ⊢
      have hz : s.regs.rax = 0 := UInt64.eq_of_toBitVec_eq word
      rw [if_pos hz]
      refine eventually_trans _ _ _ _ (advance u) ?_
      rintro ⟨v, pc⟩ ⟨rfl, fv, idx⟩
      dsimp only at *
      have hstep : u.regs.r8.toBitVec.setWidth 32 + 1 = BitVec.ofNat 32 (w+1) := by
        rw [regs, index]
        simp [BitVec.ofNat_add]
      have hc : u.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m := by rw [fu.2.2.2.2.1, input.count]
      rw [hstep] at idx
      rw [hstep, hc]
      have iw : v.regs.r8.toBitVec = BitVec.ofNat 64 (w+1) := by
        rw [idx]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have fv := Frame.trans fu fv
      cases k with
      | zero =>
        have hn : ¬ BitVec.ofNat 32 (w+1) < BitVec.ofNat 32 m := by subst m; simp
        rw [if_neg hn]
        refine eventually_trans _ _ _ _ (missing v) ?_
        rintro ⟨z, pc⟩ ⟨rfl, fz, res⟩
        exact finishRet input (Frame.trans fv fz) (.inl rfl) (by simpa [scan] using res)
      | succ k =>
        have lt : BitVec.ofNat 32 (w+1) < BitVec.ofNat 32 m := by
          simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
        rw [if_pos lt]
        have hr := input.words (w+1) (by omega)
        refine eventually_trans _ _ _ _ (loadWord v (ws (w+1)) (by rw [fv.1, fv.2.2.2.1, iw]; exact hr)) ?_
        rintro ⟨z,pc⟩ ⟨rfl, fz, zi, zw⟩
        rw [scan, if_pos rfl]
        exact ih _ _ (by omega) (by omega) z (Frame.trans fv fz) ((congrArg UInt64.toBitVec zi).trans iw) zw
    · have hn : s.regs.rax ≠ 0 := fun z => hx (word.symm.trans (congrArg UInt64.toBitVec z))
      rw [if_neg hn]
      refine eventually_trans _ _ _ _ (found u (by simpa [regs, word] using hx)) ?_
      rintro ⟨z, pc⟩ ⟨rfl, fz, res⟩
      apply finishRet input (Frame.trans fu fz) (.inr rfl)
      simp only [scan, if_neg hx, regs, index, word] at *
      rw [res]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mul_comm]
      omega

open NautyVerified.Proofs.Nextelement in
theorem nextelement_correct (ra : Int64) (ws : Nat → BitVec 64) (m : Nat) (pos : Int)
    (hm : 0 < m) (bound : 64*m < 2^31) (lo : -1 ≤ pos) (hi : pos < 64*m) :
    CallSpec leaf "nextelement" ra
      (fun t => t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m ∧
        (t.regs.rdx.toBitVec.setWidth 32).toInt = pos ∧
        (∀ j < m, Mem.loadInt t.dmem (t.regs.rdi.toBitVec + BitVec.ofNat 64 j * 8) 8 =
          some ((ws j).toNat : Int)) ∧
        Mem.loadInt t.dmem t.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
      (fun t u => ∃ r, NextSpec ws m pos r ∧ Returns t u r) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨count, arg, words, ret⟩
  have input : Input t ra ws m := ⟨words, count, bound, ret⟩
  refine eventually_weaken _ (fun st => st.pc = ra ∧ Returns t st.data (scanFrom ws m pos)) _ _ (fun st ⟨pc, h⟩ =>
    ⟨pc, scanFrom ws m pos, scanFrom_correct ws m pos hm lo hi, h⟩) ?_
  refine eventually_trans _ _ _ _ (enter t) ?_
  rintro ⟨u, pc⟩ ⟨rfl, fu, zero, posreg⟩
  dsimp only at *
  rw [BitVec.msb_eq_toInt, arg]
  by_cases neg : pos < 0
  · simp only [neg, decide_true, ite_true, scanFrom]
    refine eventually_trans _ _ _ _ (loadWord u (ws 0) (by
      simpa [fu.1, fu.2.2.2.1, zero] using words 0 hm)) ?_
    rintro ⟨v,pc⟩ ⟨rfl, fv, idx, x⟩
    exact scanLoop input m 0 _ (by omega) hm v (Frame.trans fu fv)
      ((congrArg UInt64.toBitVec idx).trans (congrArg UInt64.toBitVec zero)) x
  · simp only [neg, decide_false, Bool.false_eq_true, ite_false, scanFrom]
    let q := pos.toNat
    have hq : (q : Int) = pos := Int.toNat_of_nonneg (by omega)
    have hu : (u.regs.rdx.toBitVec.setWidth 32).toNat = q := by
      unfold q
      rw [posreg, ← arg]
      symm
      apply BitVec.toNat_toInt_of_msb
      simp [BitVec.msb_eq_toInt, arg, neg]
    refine eventually_trans _ _ _ _ (setup u) ?_
    rintro ⟨v,pc⟩ ⟨rfl, fv, iv, cv, mask⟩
    dsimp only at *
    have iv' : v.regs.r8.toBitVec = BitVec.ofNat 64 (q/64) := by
      rw [iv]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]
      omega
    have cv' : v.regs.rcx.toNat = q := by
      change v.regs.rcx.toBitVec.toNat = q
      rw [cv]
      simp [BitVec.toNat_setWidth, hu]
      omega
    refine eventually_trans _ _ _ _ (shiftMask v) ?_
    rintro ⟨z,pc⟩ ⟨rfl, fz, iz, mz⟩
    dsimp only at *
    have ft := Frame.trans (Frame.trans fu fv) fz
    have idx : z.regs.r8.toBitVec = BitVec.ofNat 64 (q/64) := by rw [iz, iv']
    have inside : q/64 < m := by omega
    refine eventually_trans _ _ _ _ (readMasked z (ws (q/64)) (by
      rw [ft.1, ft.2.2.2.1, idx]; exact words _ inside)) ?_
    rintro ⟨a,pc⟩ ⟨rfl, fa, ia, xa⟩
    apply scanLoop input (m-q/64) (q/64) _ (by omega) inside a (Frame.trans ft fa)
      ((congrArg UInt64.toBitVec ia).trans idx)
    change a.regs.rax.toBitVec = ws (q / 64) &&& ((0x7fffffffffffffff : BitVec 64) >>> (q % 64))
    simpa only [mz, cv', mask] using xa

#print axioms nextelement_correct

end KrakenPilot
