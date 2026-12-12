import Track4.Fn.Refine.Finish

/-!
# The nontrivial pass: neighbour counts

The popcount loops `L408020` (the cell's first member) and `L4080e0` (the others): over the `m`
words, `cnt += popcount(row[w] & workset[w])` (gcc's `cmovne` only adds a nonzero word, which
does not change the sum). `nt_cardInter_words` turns the sum into `VSet.cardInter`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open NautyVerified.Spec (SetRep bitAt SetwordsMem)
open Hex.GraphIso.Nauty (VSet RefineSt popCount)

/-! ## `popcnt` and `cardInter` -/

theorem nt_cpopNatRec (x : BitVec 64) :
    ∀ k, x.cpopNatRec k 0 = (List.range k).countP fun i => x.getLsbD i
  | 0 => rfl
  | k + 1 => by
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, nt_cpopNatRec x k, List.range_succ,
      List.countP_append]
    cases h : x.getLsbD k <;> simp [h]

theorem nt_cpop (x : BitVec 64) : x.cpop.toNat = popCount x.toNat := by
  have hle : (List.range 64).countP (fun i => x.getLsbD i) ≤ 64 := by
    have := List.countP_le_length (p := fun i => x.getLsbD i) (l := List.range 64)
    simpa using this
  rw [BitVec.cpop, BitVec.toNat_ofNat, nt_cpopNatRec x 64, Nat.mod_eq_of_lt (by omega),
    Hex.GraphIso.Nauty.popCount_eq_bitCount 64 _ x.isLt, Hex.GraphIso.Nauty.bitCount]
  apply List.countP_congr
  intro i _
  simp [BitVec.testBit_toNat]

/-- `popCount` of a word counts its bits from the most significant end. -/
theorem nt_popCount_msb (x : BitVec 64) :
    popCount x.toNat = (List.range 64).countP fun j => x.getMsbD j := by
  rw [Hex.GraphIso.Nauty.popCount_eq_bitCount 64 _ x.isLt, Hex.GraphIso.Nauty.bitCount]
  have h1 : ((List.range 64).countP fun i => x.toNat.testBit i) =
      (List.range 64).countP ((fun j => x.getMsbD j) ∘ fun i => 0 + 64 - 1 - i) := by
    apply List.countP_congr
    intro i hi
    have hi := List.mem_range.mp hi
    simp only [BitVec.testBit_toNat, BitVec.getLsbD_eq_getMsbD, Function.comp, hi, decide_true,
      Bool.true_and]
  rw [h1, ← List.countP_map, ← List.reverse_range', List.countP_reverse, ← List.range_eq_range']

/-- Counting below `64 * M` word by word. -/
theorem nt_countP_words (f : Nat → Bool) :
    ∀ M, (List.range (64 * M)).countP f =
      ((List.range M).map fun w => (List.range 64).countP fun j => f (64 * w + j)).sum
  | 0 => by simp
  | M + 1 => by
    rw [show 64 * (M + 1) = 64 * M + 64 by omega, List.range_add, List.countP_append,
      nt_countP_words f M, List.range_succ (n := M), List.map_append, List.sum_append,
      List.countP_map]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

/-- The common bits of two `M`-word sets, word by word, are `VSet.cardInter`. -/
theorem nt_cardInter_words {n M : Nat} {a b : Nat → BitVec 64} {s t : VSet n}
    (hs : SetRep a M s) (ht : SetRep b M t) :
    ((List.range M).map fun w => popCount (a w &&& b w).toNat).sum = s.cardInter t := by
  rw [Hex.GraphIso.Nauty.VSet.cardInter_eq, Hex.GraphIso.Nauty.VSet.card_eq_countBelow,
    Hex.GraphIso.Nauty.VSet.countBelow]
  have hn := hs.1
  have hsplit : (List.range (64 * M)).countP (s.inter t).mem =
      (List.range n).countP (s.inter t).mem := by
    rw [show 64 * M = n + (64 * M - n) by omega, List.range_add, List.countP_append,
      List.countP_map]
    have h0 : List.countP ((s.inter t).mem ∘ fun x => n + x) (List.range (64 * M - n)) = 0 :=
      List.countP_eq_zero.mpr fun v _ hv => by
        rw [Function.comp_apply] at hv
        exact absurd (Hex.GraphIso.Nauty.VSet.mem_lt hv) (by omega)
    rw [h0, Nat.add_zero]
  rw [← hsplit, nt_countP_words]
  congr 1
  apply List.map_congr_left
  intro w hw
  have hw := List.mem_range.mp hw
  rw [nt_popCount_msb]
  apply List.countP_congr
  intro j hj
  have hj := List.mem_range.mp hj
  have hv : 64 * w + j < 64 * M := by omega
  have e1 : (64 * w + j) / 64 = w := by omega
  have e2 : (64 * w + j) % 64 = j := by omega
  rw [Hex.GraphIso.Nauty.VSet.mem_inter, ← hs.2 _ hv, ← ht.2 _ hv]
  simp only [SetwordsMem, e1, e2, BitVec.getMsbD_and]

/-- The partial sums of the popcount loop. -/
def ntSum (a b : Nat → BitVec 64) (w : Nat) : Nat :=
  ((List.range w).map fun u => popCount (a u &&& b u).toNat).sum

theorem ntSum_succ (a b : Nat → BitVec 64) (w : Nat) :
    ntSum a b (w + 1) = ntSum a b w + popCount (a w &&& b w).toNat := by
  simp [ntSum, List.range_succ]

theorem nt_popCount_le (x : BitVec 64) : popCount x.toNat ≤ 64 := by
  rw [← nt_cpop, BitVec.cpop, BitVec.toNat_ofNat, nt_cpopNatRec x 64]
  have := List.countP_le_length (p := fun i => x.getLsbD i) (l := List.range 64)
  simp only [List.length_range] at this
  exact Nat.le_trans (Nat.mod_le _ _) this

theorem ntSum_le (a b : Nat → BitVec 64) : ∀ w, ntSum a b w ≤ 64 * w
  | 0 => by simp [ntSum]
  | w + 1 => by
    rw [ntSum_succ]; have := ntSum_le a b w; have := nt_popCount_le (a w &&& b w); omega

theorem nt_popCount_zero : popCount 0 = 0 := Hex.GraphIso.Nauty.popCount_zero

/-! ## The loop `L408020` -/

section
variable [WellFormedLayout refineProg]

theorem nt_idx8 (a : BitVec 64) (i w : Nat) :
    cellAddr 8 a i + BitVec.ofNat 64 w * BitVec.ofInt 64 ((8 : Nat) : Int) = cellAddr 8 a (w + i) := by
  simp only [cellAddr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have : ((8 : Nat) : Int) % ((2 ^ 64 : Nat) : Int) = 8 := by decide
  rw [this]
  show _ = _
  have e : Int.toNat 8 = 8 := rfl
  rw [e]
  omega

/-- The registers and memory the popcount loop `L408020` keeps (all but `rax`, `rcx`, `rdx`,
`rbp`). -/
structure Keep1 (s s' : MachineData) : Prop where
  dmem : s'.dmem = s.dmem
  rom : s'.rom = s.rom
  df : s'.df = s.df
  rbx : s'.regs.rbx = s.regs.rbx
  rsi : s'.regs.rsi = s.regs.rsi
  rdi : s'.regs.rdi = s.regs.rdi
  rsp : s'.regs.rsp = s.regs.rsp
  r8 : s'.regs.r8 = s.regs.r8
  r9 : s'.regs.r9 = s.regs.r9
  r10 : s'.regs.r10 = s.regs.r10
  r11 : s'.regs.r11 = s.regs.r11
  r12 : s'.regs.r12 = s.regs.r12
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15

theorem Keep1.refl (s : MachineData) : Keep1 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep1.trans {a b c : MachineData} (h1 : Keep1 a b) (h2 : Keep1 b c) : Keep1 a c :=
  ⟨h2.dmem.trans h1.dmem, h2.rom.trans h1.rom, h2.df.trans h1.df, h2.rbx.trans h1.rbx,
   h2.rsi.trans h1.rsi, h2.rdi.trans h1.rdi, h2.rsp.trans h1.rsp, h2.r8.trans h1.r8,
   h2.r9.trans h1.r9, h2.r10.trans h1.r10, h2.r11.trans h1.r11, h2.r12.trans h1.r12,
   h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15⟩

set_option maxHeartbeats 1000000 in
/-- `L408020`, the loads: `rdx = row[w] & workset[w]`. -/
theorem nt_pop1_ld (P : RP) (V : BV) (v w : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hv : v < P.n) (hw : w < P.M)
    (hrsi : s.regs.rsi.toBitVec = cellAddr 8 P.g (P.M * v))
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 w)
    (hk : ∀ s1 : MachineData, Keep1 s s1 → s1.regs.rax = s.regs.rax → s1.regs.rbp = s.regs.rbp →
      s1.regs.rdx.toBitVec = P.gw (P.M * v + w) &&& V.ws w →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 181⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 177⟩ := by
  have hgi : P.M * v + w < P.M * P.n := by
    have := Nat.mul_le_mul_left P.M (show v + 1 ≤ P.n by omega); rw [Nat.mul_succ] at this; omega
  obtain ⟨Fg, hFg⟩ := g_load hm hgi
  obtain ⟨Fs, hFs⟩ := ws_load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFg ?_
    kaddr
    rw [hrsi, hrax, nt_idx8, Nat.add_comm]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr
    rw [hr13, hrax]
    have := nt_idx8 P.pS 0 w
    rw [Nat.add_zero] at this
    rw [show cellAddr 8 P.pS 0 = P.pS from by simp [cellAddr]] at this
    exact this.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  refine hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
  simp only [words, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, ofNat_toNat_bv]

theorem nt_msb_sub (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a - BitVec.ofNat 32 b).msb = decide (a < b) := by
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  by_cases h : a < b
  · simp only [h, decide_true, decide_eq_true_eq]; omega
  · simp only [h, decide_false, decide_eq_false_iff_not, Nat.not_le]; omega

theorem nt_add_cpop (x : BitVec 64) (S : Nat) (hS : S < 2 ^ 31) :
    BitVec.setWidth 32 x.cpop + BitVec.ofNat 32 S = BitVec.ofNat 32 (S + popCount x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := nt_popCount_le x
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, nt_cpop]
  omega

set_option maxHeartbeats 1000000 in
/-- `L40802b`: `cnt += popcount(rdx)` (when nonzero), `w++`, and the loop test. -/
theorem nt_pop1_it (P : RP) (s : MachineData) (Q : MachineState → Prop) (x : BitVec 64)
    (w S : Nat) (hw : w < P.M) (hMlt : P.M < 33554432) (hS : S < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = x) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 w)
    (hrbp : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 S)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, Keep1 s s1 → s1.regs.rax.toBitVec = BitVec.ofNat 64 (w + 1) →
      s1.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (S + popCount x.toNat) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if w + 1 < P.M then 177 else 188)⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 181⟩ := by
  sym =>
  kstep 6
  tactic =>
  rename_i vpop zf1 vadd st1 vtest af1 vcmov vrax st2 vcmp st3
  have h1 : vadd = BitVec.ofNat 32 (S + popCount x.toNat) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp]
    rw [BitVec.add_comm, nt_add_cpop x S hS]
  have h3 : vcmov = BitVec.ofNat 32 (S + popCount x.toNat) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbp]
    split
    · rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.add_comm,
        nt_add_cpop x S hS]
    · rename_i h
      have hx : x = 0#64 := by rw [BitVec.and_self] at h; simpa [BitVec.zero] using h
      subst hx
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, nt_popCount_zero, Nat.add_zero]
  have h4 : vrax = BitVec.ofNat 64 (w + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  have h5 : vcmp = BitVec.ofNat 32 (P.M - 1) - BitVec.ofNat 32 (w + 1) := by
    simp (config := { zetaDelta := true }) only [hr15, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h4]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  have h6 : st3.sf = vcmp.msb := rfl
  clear_value vpop zf1 vadd st1 vtest vcmov vrax st2 vcmp st3
  subst h1 h3 h4 h5
  rw [nt_msb_sub _ _ (by omega) (by omega)] at h6
  sym =>
  kstep 1
  tactic =>
  simp only [h6]
  have hb : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (S + popCount x.toNat))) =
      BitVec.ofNat 32 (S + popCount x.toNat) := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  by_cases hc : w + 1 < P.M
  · have h' : ¬ (P.M - 1 < w + 1) := by omega
    simp only [h', decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [hc, ↓reduceIte] at hk
    exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hb
  · have h' : P.M - 1 < w + 1 := by omega
    simp only [h', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [hc, ↓reduceIte] at hk
    exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hb

/-- **The popcount loop `L408020`** over the first member `v`'s row: from word `w` with the
partial sum in `ebp`, to `L408041` with the full sum. -/
theorem nt_pop1 (P : RP) (V : BV) (v : Nat) (s0 : MachineData) (Q : MachineState → Prop)
    (hm : s0.dmem =⋆ Body P V) (hv : v < P.n) (hMlt : P.M < 33554432)
    (hrsi : s0.regs.rsi.toBitVec = cellAddr 8 P.g (P.M * v))
    (hr13 : s0.regs.r13.toBitVec = P.pS)
    (hr15 : s0.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, Keep1 s0 s1 → s1.regs.rbp.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (ntSum (fun u => P.gw (P.M * v + u)) V.ws P.M) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 188⟩) :
    ∀ d w (s : MachineData), P.M - w = d → w < P.M → Keep1 s0 s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 w →
      s.regs.rbp.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (ntSum (fun u => P.gw (P.M * v + u)) V.ws w) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 177⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro w s hd hw hks hrax hrbp
  refine nt_pop1_ld P V v w s Q (hks.dmem ▸ hm) hv hw (by rw [hks.rsi, hrsi]) (by rw [hks.r13, hr13])
    hrax fun s1 hk1 hax hbp hdx => ?_
  have hS := ntSum_le (fun u => P.gw (P.M * v + u)) V.ws w
  refine nt_pop1_it P s1 Q _ w (ntSum (fun u => P.gw (P.M * v + u)) V.ws w) hw hMlt (by omega) hdx
    (by rw [hax]; exact hrax) (by rw [hbp]; exact hrbp)
    (by rw [hk1.r15, hks.r15, hr15]) fun s2 hk2 hax2 hbp2 => ?_
  rw [← ntSum_succ] at hbp2
  have hk02 := (hks.trans hk1).trans hk2
  by_cases hc : w + 1 < P.M
  · simp only [hc, ↓reduceIte]
    exact ih (P.M - (w + 1)) (by omega) (w + 1) s2 rfl hc hk02 hax2 hbp2
  · simp only [hc, ↓reduceIte]
    have : w + 1 = P.M := by omega
    rw [this] at hbp2
    exact hk s2 hk02 hbp2

/-- The registers and memory the popcount loop `L4080e0` keeps (all but `rax`, `rsi`, `rdx`,
`rbx`). -/
structure Keep2 (s s' : MachineData) : Prop where
  dmem : s'.dmem = s.dmem
  rom : s'.rom = s.rom
  df : s'.df = s.df
  rcx : s'.regs.rcx = s.regs.rcx
  rbp : s'.regs.rbp = s.regs.rbp
  rdi : s'.regs.rdi = s.regs.rdi
  rsp : s'.regs.rsp = s.regs.rsp
  r8 : s'.regs.r8 = s.regs.r8
  r9 : s'.regs.r9 = s.regs.r9
  r10 : s'.regs.r10 = s.regs.r10
  r11 : s'.regs.r11 = s.regs.r11
  r12 : s'.regs.r12 = s.regs.r12
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  r15 : s'.regs.r15 = s.regs.r15

theorem Keep2.refl (s : MachineData) : Keep2 s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keep2.trans {a b c : MachineData} (h1 : Keep2 a b) (h2 : Keep2 b c) : Keep2 a c :=
  ⟨h2.dmem.trans h1.dmem, h2.rom.trans h1.rom, h2.df.trans h1.df, h2.rcx.trans h1.rcx,
   h2.rbp.trans h1.rbp, h2.rdi.trans h1.rdi, h2.rsp.trans h1.rsp, h2.r8.trans h1.r8,
   h2.r9.trans h1.r9, h2.r10.trans h1.r10, h2.r11.trans h1.r11, h2.r12.trans h1.r12,
   h2.r13.trans h1.r13, h2.r14.trans h1.r14, h2.r15.trans h1.r15⟩

set_option maxHeartbeats 1000000 in
/-- `L4080e0`, the loads: `rdx = row[w] & workset[w]`. -/
theorem nt_pop2_ld (P : RP) (V : BV) (v w : Nat) (s : MachineData)
    (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (hv : v < P.n) (hw : w < P.M)
    (hrdi : s.regs.rdi.toBitVec = cellAddr 8 P.g (P.M * v))
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 w)
    (hk : ∀ s1 : MachineData, Keep2 s s1 → s1.regs.rax = s.regs.rax → s1.regs.rbx = s.regs.rbx →
      s1.regs.rdx.toBitVec = P.gw (P.M * v + w) &&& V.ws w →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 230⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 226⟩ := by
  have hgi : P.M * v + w < P.M * P.n := by
    have := Nat.mul_le_mul_left P.M (show v + 1 ≤ P.n by omega); rw [Nat.mul_succ] at this; omega
  obtain ⟨Fg, hFg⟩ := g_load hm hgi
  obtain ⟨Fs, hFs⟩ := ws_load hm hw
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFg ?_
    kaddr
    rw [hrdi, hrax, nt_idx8, Nat.add_comm]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFs ?_
    kaddr
    rw [hr13, hrax]
    have := nt_idx8 P.pS 0 w
    rw [Nat.add_zero] at this
    rw [show cellAddr 8 P.pS 0 = P.pS from by simp [cellAddr]] at this
    exact this.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  refine hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ?_
  simp only [words, ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_toInt, ofNat_toNat_bv]

set_option maxHeartbeats 1000000 in
/-- `L4080eb`: `cnt += popcount(rdx)` (when nonzero), `w++`, and the loop test. -/
theorem nt_pop2_it (P : RP) (s : MachineData) (Q : MachineState → Prop) (x : BitVec 64)
    (w S : Nat) (hw : w < P.M) (hMlt : P.M < 33554432) (hS : S < 2 ^ 31)
    (hrdx : s.regs.rdx.toBitVec = x) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 w)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 S)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, Keep2 s s1 → s1.regs.rax.toBitVec = BitVec.ofNat 64 (w + 1) →
      s1.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 (S + popCount x.toNat) →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s1, refineProg.toExecutable.addrOf (if w + 1 < P.M then 226 else 237)⟩) :
    Eventually (step1 refineProg.toExecutable) Q
      ⟨s, refineProg.toExecutable.addrOf 230⟩ := by
  sym =>
  kstep 6
  tactic =>
  rename_i vpop zf1 vadd st1 vtest af1 vcmov vrax st2 vcmp st3
  have h1 : vadd = BitVec.ofNat 32 (S + popCount x.toNat) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx]
    rw [BitVec.add_comm, nt_add_cpop x S hS]
  have h3 : vcmov = BitVec.ofNat 32 (S + popCount x.toNat) := by
    simp (config := { zetaDelta := true }) only [hrdx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrbx]
    split
    · rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.add_comm,
        nt_add_cpop x S hS]
    · rename_i h
      have hx : x = 0#64 := by rw [BitVec.and_self] at h; simpa [BitVec.zero] using h
      subst hx
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, nt_popCount_zero, Nat.add_zero]
  have h4 : vrax = BitVec.ofNat 64 (w + 1) := by
    simp (config := { zetaDelta := true }) only [hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.add_comm, ← BitVec.ofNat_add]
  have h5 : vcmp = BitVec.ofNat 32 (P.M - 1) - BitVec.ofNat 32 (w + 1) := by
    simp (config := { zetaDelta := true }) only [hr15, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, h4]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  have h6 : st3.sf = vcmp.msb := rfl
  clear_value vpop zf1 vadd st1 vtest vcmov vrax st2 vcmp st3
  subst h1 h3 h4 h5
  rw [nt_msb_sub _ _ (by omega) (by omega)] at h6
  sym =>
  kstep 1
  tactic =>
  simp only [h6]
  have hb : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (S + popCount x.toNat))) =
      BitVec.ofNat 32 (S + popCount x.toNat) := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  by_cases hc : w + 1 < P.M
  · have h' : ¬ (P.M - 1 < w + 1) := by omega
    simp only [h', decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [hc, ↓reduceIte] at hk
    exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hb
  · have h' : P.M - 1 < w + 1 := by omega
    simp only [h', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    simp only [hc, ↓reduceIte] at hk
    exact hk _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hb

/-- **The popcount loop `L4080e0`** over a member `v`'s row: from word `w` with the
partial sum in `ebx`, to `L408101` with the full sum. -/
theorem nt_pop2 (P : RP) (V : BV) (v : Nat) (s0 : MachineData) (Q : MachineState → Prop)
    (hm : s0.dmem =⋆ Body P V) (hv : v < P.n) (hMlt : P.M < 33554432)
    (hrdi : s0.regs.rdi.toBitVec = cellAddr 8 P.g (P.M * v))
    (hr13 : s0.regs.r13.toBitVec = P.pS)
    (hr15 : s0.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hk : ∀ s1 : MachineData, Keep2 s0 s1 → s1.regs.rbx.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (ntSum (fun u => P.gw (P.M * v + u)) V.ws P.M) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 237⟩) :
    ∀ d w (s : MachineData), P.M - w = d → w < P.M → Keep2 s0 s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 w →
      s.regs.rbx.toBitVec.setWidth 32 =
        BitVec.ofNat 32 (ntSum (fun u => P.gw (P.M * v + u)) V.ws w) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 226⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro w s hd hw hks hrax hrbx
  refine nt_pop2_ld P V v w s Q (hks.dmem ▸ hm) hv hw (by rw [hks.rdi, hrdi]) (by rw [hks.r13, hr13])
    hrax fun s1 hk1 hax hbx hdx => ?_
  have hS := ntSum_le (fun u => P.gw (P.M * v + u)) V.ws w
  refine nt_pop2_it P s1 Q _ w (ntSum (fun u => P.gw (P.M * v + u)) V.ws w) hw hMlt (by omega) hdx
    (by rw [hax]; exact hrax) (by rw [hbx]; exact hrbx)
    (by rw [hk1.r15, hks.r15, hr15]) fun s2 hk2 hax2 hbx2 => ?_
  rw [← ntSum_succ] at hbx2
  have hk02 := (hks.trans hk1).trans hk2
  by_cases hc : w + 1 < P.M
  · simp only [hc, ↓reduceIte]
    exact ih (P.M - (w + 1)) (by omega) (w + 1) s2 rfl hc hk02 hax2 hbx2
  · simp only [hc, ↓reduceIte]
    have : w + 1 = P.M := by omega
    rw [this] at hbx2
    exact hk s2 hk02 hbx2

end

end Track4.Fn.RefineP
