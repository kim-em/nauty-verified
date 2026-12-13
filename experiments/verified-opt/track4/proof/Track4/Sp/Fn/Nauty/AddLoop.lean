import Track4.Sp.Fn.Nauty.Top4
import Track4.Sp.Fn.Nauty.ActPure

/-!
# `nauty()`: indices 937 to 970, the `ADDELEMENT` loop

After `EMPTYSET(active, m)` (`memset`): the spilled `ecx`, `r8d`, `r9d` are reloaded,
`rdx = bit[0]`, and `for (i = 0; i < n; ++i) { ADDELEMENT(active, i); while (ptn[i]) ++i; }`
over `ptn = initPtn n NAUTY_INFINITY ends` runs one pass per cell (ActPure.lean): pass `j` starts
at `(nb_actPre ends j).2`, sets its bit, scans to the cell's end `ends[j]` and loads
`bit[(ends[j] + 1) % 64]` from nauty.c's `bit[]` (`0x411620`, read-only). It exits to
`0x4045e9` (index 473) with `active` representing `initActive n ends`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse Track4.Sp.Search
open NautyVerified.Spec (bitAt SetRep)
open NautyVerified.Spec.SearchInf (nautyInfinity)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The registers the loop keeps. -/
structure AeK (s d : MachineData) : Prop where
  rsp : d.regs.rsp = s.regs.rsp
  df : d.df = s.df
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r8 : d.regs.r8 = s.regs.r8
  r9 : d.regs.r9 = s.regs.r9
  r12 : d.regs.r12 = s.regs.r12
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15
  rom : d.rom = s.rom

theorem AeK.trans {s d e : MachineData} (h1 : AeK s d) (h2 : AeK d e) : AeK s e :=
  ⟨h2.rsp.trans h1.rsp, h2.df.trans h1.df, h2.rbx.trans h1.rbx, h2.rbp.trans h1.rbp,
    h2.r8.trans h1.r8, h2.r9.trans h1.r9, h2.r12.trans h1.r12, h2.r13.trans h1.r13,
    h2.r14.trans h1.r14, h2.r15.trans h1.r15, h2.rom.trans h1.rom⟩

theorem AeK.rfl' (s : MachineData) : AeK s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `ptn` the loop scans. -/
abbrev aePtn (n : Nat) (ends : List Nat) : Array Nat :=
  Hex.GraphIso.Nauty.initPtn n nautyInfinity ends

/-- The loop's memory: `active`'s words `ws`, `ptn`, the rest. -/
abbrev AeMem (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (ws : Nat → BitVec 64) : Mem 64 → Prop :=
  CellsAt 8 pa (words ws) M ⋆ (CellsAt 4 pp (arrInt (aePtn n ends)) n ⋆ F)

/-- The state at the loop head (`0x404d98`, index 945) before pass `j`. -/
structure AeAt (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop) (j : Nat)
    (s : MachineData) : Prop where
  hj : j < ends.length
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (nb_actPre (n := n) ends j).2
  rdx : s.regs.rdx.toBitVec = bitAt ((nb_actPre (n := n) ends j).2 % 64)
  mem : ∃ ws, SetRep ws M (nb_actPre (n := n) ends j).1 ∧ s.dmem =⋆ AeMem n M ends pp pa F ws
  abs : Absent nautyBit 512 s.dmem

/-- The loop's exit (`0x4045e9`, index 473). -/
def AeDone (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 : MachineData) (st : MachineState) : Prop :=
  st.pc = A 473 ∧ AeK s0 st.data ∧
    (∃ ws, SetRep ws M (Hex.GraphIso.Nauty.initActive n ends) ∧
      st.data.dmem =⋆ AeMem n M ends pp pa F ws) ∧ Absent nautyBit 512 st.data.dmem

/-- After pass `j`'s `ADDELEMENT`: `active` holds `(nb_actPre ends (j + 1)).1`. -/
def AeMid (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop) (j : Nat)
    (s : MachineData) : Prop :=
  (∃ ws, SetRep ws M (nb_actPre (n := n) ends (j + 1)).1 ∧ s.dmem =⋆ AeMem n M ends pp pa F ws) ∧
    Absent nautyBit 512 s.dmem

/-- The facts about the loop's entry state `s0` (and the sizes) every block needs. -/
structure AeFix (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (s0 : MachineData) : Prop where
  rbx : s0.regs.rbx.toBitVec = pp
  r13 : s0.regs.r13.toBitVec = pa
  r8 : s0.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n
  rom : RomCells 8 nautyBit bitU 64 s0.rom
  n0 : 0 < n
  n31 : n < 2 ^ 31
  nM : n ≤ 64 * M
  pp : pp.toNat + 4 * n ≤ 2 ^ 47
  pa : pa.toNat + 8 * M ≤ 2 ^ 47
  sort : ends.Pairwise (· < ·)
  lt : ∀ e ∈ ends, e < n
  last : n - 1 ∈ ends

private theorem ae_bit_addr {j : Nat} (hj : j < 64) :
    BitVec.ofInt 64 0 + BitVec.ofInt 64 ((BitVec.ofNat 64 j).toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4265504) = cellAddr 8 nautyBit j := by
  rw [toInt_ofNat64 (by omega), show Int64.toInt 4265504 = 4265504 from by decide]
  have e : ((j : Int) * ((8 : Nat) : Int)) = ((8 * j : Nat) : Int) := by
    push_cast; exact Int.mul_comm _ _
  rw [e, BitVec.ofInt_natCast, cellAddr]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add,
    show BitVec.ofInt 64 (4265504 : Int) = 4265504#64 from rfl]
  bv_omega

theorem ae_sw32 (n : Nat) (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth] <;> omega

theorem ae_bitAt0 : (0x8000000000000000#64 : BitVec 64) = bitAt 0 := by decide

section
attribute [local instance] chunk025_layout
use_load_rom

set_option maxHeartbeats 1000000 in
/-- Index 969: `mov bit(,%rax,8), %rdx` (nauty.c's `bit[]`, read-only), `jmp` to the head. -/
theorem ae_bit (s : MachineData) (x : Nat) (hx : x < 64)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 x)
    (hbit : RomCells 8 nautyBit bitU 64 s.rom) (habs : Absent nautyBit 512 s.dmem)
    (Q : MachineState → Prop)
    (K : ∀ s', AeK s s' → s'.regs.rcx = s.regs.rcx → s'.dmem = s.dmem →
      s'.regs.rdx.toBitVec = bitAt x → Eventually (step1 chunk025.toExecutable) Q ⟨s', A 945⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 969⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax, BitVec.setWidth_eq]
    rw [ae_bit_addr hx]
    exact loadInt_none (by decide) (habs (8 * x) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64, hrax, BitVec.setWidth_eq]
    rw [ae_bit_addr hx]
    exact hbit _ hx
  kstep 1
  tactic =>
  exact K _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (ofInt_bitU _)

end

section
attribute [local instance] chunk025_layout

set_option maxHeartbeats 1000000 in
/-- **Indices 937 to 945**: reload `ecx = 0`, `r8d = n`, `r9d = m`; `rdx = bit[0]`; `n > 0`. -/
theorem ae0 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (G : Mem 64 → Prop)
    (sp : BitVec 64) (M n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ G))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hM : M < 2 ^ 31) (hn0 : 0 < n) (hn : n < 2 ^ 31) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 945 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15 ∧ st.data.rom = s.rom ∧
      st.data.regs.rcx.toBitVec.setWidth 32 = 0#32 ∧
      st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      st.data.regs.rdx.toBitVec = bitAt 0 ∧ st.data.dmem = s.dmem) ⟨s, A 937⟩ := by
  have hf := sep_swap hm
  have h1 := slot_ld4 hf .l08 rfl (o := fv .l08) (v := ((0 : Nat) : Int)) (by simp [fvM, setF])
  have h2 := slot_ld4 hf .l10 rfl (o := fv .l10) (v := (n : Int)) (by simp [fvM, setF])
  have h3 := slot_ld4 hf .l28 rfl (o := fv .l28) (v := (M : Int)) (by simp [fvM, setF])
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by naddrs hsp)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [lo32_val 0 (by omega), lo32_val n hn, lo32_val M hM]
  sym =>
  kstep 3
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    exact ae_sw32 n (by omega)
  clear_value vt; subst hvt
  have hz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.zero] at this; omega
  have hms : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp only [hz, hms]
  sym =>
  kstep 1
  tactic =>
  simp only [hz, hms, Bool.false_eq_true, Bool.or_false, Bool.false_or, bne_self_eq_false,
    Bool.bne_false, ↓reduceIte, Bool.not_false, ite_false]
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ae_bitAt0, rfl⟩
  all_goals first | exact ae_sw32 _ (by omega) | exact ae_sw32 0 (by omega)

theorem ae_u32 (x : UInt64) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 1000000 in
/-- Index 963 (`0x404dc6`): `++i` past the end `ends[j]` of cell `j`; the last cell exits to
`0x4045e9`, otherwise `rdx = bit[i % 64]` (`ae_bit`) and back to the head for pass `j + 1`. -/
theorem ae_tail (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 s : MachineData) (j : Nat) (hfx : AeFix n M ends pp pa s0) (hj : j < ends.length)
    (hk : AeK s0 s) (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 ends[j])
    (hmid : AeMid n M ends pp pa F j s)
    (K : ∀ s', j + 1 < ends.length → AeK s0 s' → AeAt n M ends pp pa F (j + 1) s' →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s', A 945⟩) :
    Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s, A 963⟩ := by
  have he : ends[j] < n := hfx.lt _ (List.getElem_mem hj)
  have hn := hfx.n31
  have hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n := by rw [hk.r8]; exact hfx.r8
  sym =>
  kstep 2
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 32 (ends[j] + 1) := by
    simp (config := { zetaDelta := true }) only [va, ae_u32, hrcx, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact one_add_ofNat32 _
  clear_value va; subst hva
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hc : (st.sf == st.of) = decide (n ≤ ends[j] + 1) := by
    simp (config := { zetaDelta := true }) only [st, v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, setWidth_setWidth32]
    rw [cond_ge32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
    simp <;> omega
  clear_value st v
  obtain ⟨hmem, habs⟩ := hmid
  sym =>
  kstep 1
  tactic =>
  by_cases hlast : j + 1 = ends.length
  · have hge : n ≤ ends[j] + 1 := by
      have := mt (nb_end_last hfx.sort hfx.lt hfx.last hj).1 (by omega); omega
    simp only [hc, hge, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ ⟨rfl, hk.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, habs⟩
    rw [← nb_actPre_all, ← hlast]; exact hmem
  · have hlt' : ends[j] + 1 < n := (nb_end_last hfx.sort hfx.lt hfx.last hj).2 (by omega)
    have hge : ¬ n ≤ ends[j] + 1 := by omega
    simp only [hc, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    rename_i vx _
    have hvx : vx = BitVec.ofNat 32 ((ends[j] + 1) % 64) := by
      simp (config := { zetaDelta := true }) only [vx, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, setWidth_setWidth32]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show ends[j] + 1 < 2 ^ 32 by omega),
        show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    clear_value vx; subst hvx
    have hx : (ends[j] + 1) % 64 < 64 := Nat.mod_lt _ (by omega)
    refine ae_bit _ ((ends[j] + 1) % 64) hx ?_ ?_ ?_ _ ?_
    · show BitVec.setWidth 64 (BitVec.ofNat 32 _) = _
      apply BitVec.eq_of_toNat_eq; simp; omega
    · show RomCells 8 nautyBit bitU 64 s.rom
      rw [hk.rom]; exact hfx.rom
    · exact habs
    · intro s' k' hc' hd' hdx'
      have hs := nb_actPre_snd (n := n) ends hj
      refine K s' (by omega) ⟨k'.rsp.trans hk.rsp, k'.df.trans hk.df, k'.rbx.trans hk.rbx,
        k'.rbp.trans hk.rbp, k'.r8.trans hk.r8, k'.r9.trans hk.r9, k'.r12.trans hk.r12,
        k'.r13.trans hk.r13, k'.r14.trans hk.r14, k'.r15.trans hk.r15, k'.rom.trans hk.rom⟩
        ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hc', hs]; exact setWidth_setWidth32 _
      · rw [hdx', hs]
      · rw [hd']; exact hmem
      · rw [hd']; exact habs

theorem ae_sar6 (c : Nat) (hc : c < 2 ^ 31) :
    (BitVec.ofNat 32 c).sshiftRight 6 = BitVec.ofNat 32 (c / 64) := by
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem ae_sx (x : Nat) (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ae_lo_add1 (x : BitVec 64) (c : Nat) (hx : x.setWidth 32 = BitVec.ofNat 32 c)
    (hc : c + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (x + BitVec.ofInt 64 (Int64.toInt 1))))) = BitVec.ofNat 64 (c + 1) := by
  have h1 : BitVec.setWidth 32 (x + BitVec.ofInt 64 (Int64.toInt 1)) = BitVec.ofNat 32 (c + 1) := by
    have e : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide
    rw [e]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hx
    simp [BitVec.toNat_setWidth, BitVec.toNat_add] at this ⊢
    omega
  rw [h1, setWidth_setWidth32, BitVec.signExtend_eq_setWidth_of_msb_false
    (by rw [BitVec.msb_eq_decide]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 1000000 in
/-- Index 954 (`0x404dae`): `eax = i + 1` (sign-extended), into the scan at index 957. -/
theorem ae_in0 (s : MachineData) (c : Nat) (hc : c + 1 < 2 ^ 31)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c) (Q : MachineState → Prop)
    (K : ∀ s', AeK s s' → s'.dmem = s.dmem →
      s'.regs.rax.toBitVec = BitVec.ofNat 64 (c + 1) →
      Eventually (step1 chunk025.toExecutable) Q ⟨s', A 957⟩) :
    Eventually (step1 chunk025.toExecutable) Q ⟨s, A 954⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, ofInt_zero64, BitVec.add_zero]
  sym =>
  kstep 2
  tactic =>
  rename_i a
  have hb : BitVec.setWidth 32 a = BitVec.ofNat 32 (c + 1) := by
    simp (config := { zetaDelta := true }) only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    have e : BitVec.ofInt 64 (Int64.toInt 1) = 1#64 := by decide
    try rw [e]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hrcx
    simp [BitVec.toNat_setWidth, BitVec.toNat_add] at this ⊢
    omega
  clear_value a
  simp only [hb, ae_sx _ hc]
  exact K _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

theorem ae_ptn_val {n : Nat} {ends : List Nat} {i : Nat} (hi : i < n) :
    arrInt (aePtn n ends) i = (((aePtn n ends)[i]! : Nat) : Int) ∧ (aePtn n ends)[i]! < 2 ^ 31 := by
  refine ⟨rfl, ?_⟩
  rw [nb_initPtn_get hi]; split <;> decide

theorem ae_addr_m4 (pp : BitVec 64) (i : Nat) (hi : i < 2 ^ 31) :
    cellAddr 4 pp i = pp + BitVec.ofInt 64 ((BitVec.ofNat 64 (i + 1)).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (-4 : Int64).toInt := by
  rw [idx_addrK 4 (i + 1) (by omega), show BitVec.ofInt 64 (-4 : Int64).toInt = -4#64 by decide,
    cellAddr]
  bv_omega

set_option maxHeartbeats 1000000 in
/-- One step of the scan at index 957 (`0x404db8`): `ecx = i`, `ptn[i]`; nonzero (inside the
cell) loops with `i + 1`, zero (`i = ends[j]`) falls through to `ae_tail`. -/
theorem ae_inner1 (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 s : MachineData) (j i : Nat) (hfx : AeFix n M ends pp pa s0) (hj : j < ends.length)
    (hci : (nb_actPre (n := n) ends j).2 < i) (hie : i ≤ ends[j]) (hk : AeK s0 s)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 i) (hmid : AeMid n M ends pp pa F j s)
    (K : ∀ s', j + 1 < ends.length → AeK s0 s' → AeAt n M ends pp pa F (j + 1) s' →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s', A 945⟩)
    (Kn : ∀ s', i < ends[j] → AeK s0 s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) →
      AeMid n M ends pp pa F j s' →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s', A 957⟩) :
    Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s, A 957⟩ := by
  have he : ends[j] < n := hfx.lt _ (List.getElem_mem hj)
  have hn := hfx.n31
  have hi : i < n := by omega
  have hrbx : s.regs.rbx.toBitVec = pp := by rw [hk.rbx]; exact hfx.rbx
  obtain ⟨⟨ws, hrep, hm⟩, habs⟩ := hmid
  obtain ⟨F1, hc⟩ := CellsAt.load (sep_swap hm) hi
  obtain ⟨hv, hvl⟩ := ae_ptn_val (ends := ends) hi
  rw [hv] at hc
  have hscan := nb_cell_scan (a := nautyInfinity) (by decide) hfx.sort hfx.lt hj (i := i) (by omega)
  sym =>
  kstep 3
  tactic =>
  rename_i va _
  have hva : va = BitVec.ofNat 64 (i + 1) := by
    simp (config := { zetaDelta := true }) only [va, hrax, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact one_add_ofNat64 _
  clear_value va; subst hva
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.ofInt_toInt,
      BitVec.setWidth_eq, ofInt_zero64, BitVec.ofNat_toNat, hrbx]
    exact ae_addr_m4 pp i (by omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [lo32_val _ hvl]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (aePtn n ends)[i]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    exact ae_sw32 _ (Nat.lt_trans hvl (by decide))
  clear_value vt; subst hvt
  have hcx : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)) =
      BitVec.ofNat 32 i := by
    rw [setWidth_setWidth32, ae_u32, hrax]; exact ae_sw32 i (by omega)
  by_cases hend : i = ends[j]
  · have h0 : (aePtn n ends)[i]! = 0 := hscan.2 hend
    simp only [h0]
    simp only [show (BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ae_tail n M ends pp pa F s0 _ j hfx hj ?_ ?_ ⟨⟨ws, hrep, hm⟩, habs⟩ K
    · exact ⟨hk.rsp, hk.df, hk.rbx, hk.rbp, hk.r8, hk.r9, hk.r12, hk.r13, hk.r14, hk.r15, hk.rom⟩
    · rw [← hend]; exact hcx
  · have hne : (aePtn n ends)[i]! ≠ 0 := hscan.1 (by omega)
    have hz : (BitVec.ofNat 32 (aePtn n ends)[i]! == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hvl (by decide))] at this
      exact hne (this.trans rfl)
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.not_false, ↓reduceIte]
    exact Kn _ (by omega) ⟨hk.rsp, hk.df, hk.rbx, hk.rbp, hk.r8, hk.r9, hk.r12, hk.r13, hk.r14,
      hk.r15, hk.rom⟩ rfl ⟨⟨ws, hrep, hm⟩, habs⟩

/-- The scan from `i` (index 957) to the end of cell `j`. -/
theorem ae_inner (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 : MachineData) (j : Nat) (hfx : AeFix n M ends pp pa s0) (hj : j < ends.length)
    (K : ∀ s', j + 1 < ends.length → AeK s0 s' → AeAt n M ends pp pa F (j + 1) s' →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s', A 945⟩) :
    ∀ k i s, ends[j] - i = k → (nb_actPre (n := n) ends j).2 < i → i ≤ ends[j] → AeK s0 s →
      s.regs.rax.toBitVec = BitVec.ofNat 64 i → AeMid n M ends pp pa F j s →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s, A 957⟩ := by
  intro k
  induction k with
  | zero =>
    intro i s hk hci hie hK hrax hmid
    exact ae_inner1 n M ends pp pa F s0 s j i hfx hj hci hie hK hrax hmid K
      (fun _ h _ _ _ => absurd h (by omega))
  | succ k ih =>
    intro i s hk hci hie hK hrax hmid
    exact ae_inner1 n M ends pp pa F s0 s j i hfx hj hci hie hK hrax hmid K
      (fun s' h1 h2 h3 h4 => ih (i + 1) s' (by omega) (by omega) (by omega) h2 h3 h4)

set_option maxHeartbeats 1000000 in
/-- **One pass from the head** (index 945) for cell `j` starting at `c`: `ADDELEMENT(active, c)`,
`ptn[c]`; a one-point cell (`c = ends[j]`) goes to `ae_tail`, otherwise the scan `ae_inner`. -/
theorem ae_body (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 s : MachineData) (j : Nat) (hfx : AeFix n M ends pp pa s0) (hk : AeK s0 s)
    (hL : AeAt n M ends pp pa F j s)
    (K : ∀ s', j + 1 < ends.length → AeK s0 s' → AeAt n M ends pp pa F (j + 1) s' →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s', A 945⟩) :
    Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s, A 945⟩ := by
  obtain ⟨hj, hrcx, hrdx, ⟨ws, hrep, hm⟩, habs⟩ := hL
  have he : ends[j] < n := hfx.lt _ (List.getElem_mem hj)
  have hn := hfx.n31
  have hcle := nb_start_le (n := n) hfx.sort hj
  generalize hcd : (nb_actPre (n := n) ends j).2 = c at hrcx hrdx hcle
  have hcn : c < n := by omega
  have hw : c / 64 < M := by have := hfx.nM; omega
  have hr13 : s.regs.r13.toBitVec = pa := by rw [hk.r13]; exact hfx.r13
  have hrbx : s.regs.rbx.toBitVec = pp := by rw [hk.rbx]; exact hfx.rbx
  obtain ⟨F1, hl⟩ := CellsAt.load hm hw
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Nat.reduceLT, beq_self_eq_true,
    ae_u32, hrcx, BitVec.ofNat_toNat, BitVec.setWidth_eq, setWidth_setWidth32, ae_sar6 c (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i a
  have ha : a = BitVec.setWidth 64 (BitVec.ofNat 32 (c / 64)) := by
    simp (config := { zetaDelta := true }) only [a, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear_value a; subst ha
  simp only [setWidth_setWidth32, ae_sx _ (show c / 64 < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, hr13, BitVec.ofNat_toNat]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq hl ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, hr13, BitVec.ofNat_toNat]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vor _ _
  have hv : vor = ws (c / 64) ||| bitAt (c % 64) := by
    simp (config := { zetaDelta := true }) only [vor, words, hrdx]
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vor; subst hv
  have hm2 := CellsAt.addW hm hw
  have habs2 := Absent.store habs hl (Int.toBytes_length _ _) (ws (c / 64) ||| bitAt (c % 64)).toInt
  generalize hdm : Mem.storeInt s.dmem _ 8 _ = dm
  have hdm' : dm = Mem.storeInt s.dmem (cellAddr 8 pa (c / 64)) 8
      (ws (c / 64) ||| bitAt (c % 64)).toInt := by
    rw [← hdm]
    refine nb_storeInt_congr ?_ rfl
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, hr13, BitVec.ofNat_toNat]
    rw [idx_addrK 8 _ (by omega), cellAddr]
  rw [← hdm'] at hm2 habs2
  clear hdm hdm' hl
  have hcn' : c < n := hcn
  obtain ⟨F2, hc⟩ := CellsAt.load (sep_swap hm2) hcn'
  obtain ⟨hpv, hvl⟩ := ae_ptn_val (ends := ends) hcn'
  rw [hpv] at hc
  have hrep2 : SetRep (addW ws c) M (nb_actPre (n := n) ends (j + 1)).1 := by
    rw [nb_actPre_succ ends hj]; simp only [nb_actStep, hcd]; exact setRep_addW hrep hcn
  have hscan := nb_cell_scan (a := nautyInfinity) (by decide) hfx.sort hfx.lt hj (i := c)
    (by omega)
  sym =>
  kstep 1
  tactic =>
  simp only [ae_u32, hrcx, ae_sx c (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hc ?_
    simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_u64, BitVec.setWidth_eq,
      BitVec.ofInt_toInt, ofInt_disp_zero, BitVec.add_zero, hrbx, BitVec.ofNat_toNat]
    rw [idx_addrK 4 _ (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [lo32_val _ hvl]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 (aePtn n ends)[c]! := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    exact ae_sw32 _ (Nat.lt_trans hvl (by decide))
  clear_value vt; subst hvt
  by_cases hend : c = ends[j]
  · have h0 : (aePtn n ends)[c]! = 0 := hscan.2 hend
    simp only [h0]
    simp only [show (BitVec.ofNat 32 0 == BitVec.zero 32) = true from rfl]
    sym =>
    kstep 1
    tactic =>
    simp only [↓reduceIte]
    refine ae_tail n M ends pp pa F s0 _ j hfx hj ?_ ?_ ⟨⟨addW ws c, hrep2, hm2⟩, habs2⟩ K
    · exact ⟨hk.rsp, hk.df, hk.rbx, hk.rbp, hk.r8, hk.r9, hk.r12, hk.r13, hk.r14, hk.r15, hk.rom⟩
    · rw [← hend]; exact hrcx
  · have hne : (aePtn n ends)[c]! ≠ 0 := hscan.1 (by omega)
    have hz : (BitVec.ofNat 32 (aePtn n ends)[c]! == BitVec.zero 32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hvl (by decide))] at this
      exact hne (this.trans rfl)
    simp only [hz]
    sym =>
    kstep 1
    tactic =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine ae_in0 _ c (by omega) ?_ _ fun s' k' hd' hrax' => ?_
    · exact hrcx
    refine ae_inner n M ends pp pa F s0 j hfx hj K (ends[j] - (c + 1)) (c + 1) s' rfl (by omega)
      (by omega) ⟨k'.rsp.trans hk.rsp, k'.df.trans hk.df, k'.rbx.trans hk.rbx,
        k'.rbp.trans hk.rbp, k'.r8.trans hk.r8, k'.r9.trans hk.r9, k'.r12.trans hk.r12,
        k'.r13.trans hk.r13, k'.r14.trans hk.r14, k'.r15.trans hk.r15, k'.rom.trans hk.rom⟩ hrax' ?_
    rw [AeMid, hd']
    exact ⟨⟨addW ws c, hrep2, hm2⟩, habs2⟩

/-- **The `ADDELEMENT` loop** from the head (index 945) before pass `j` to its exit. -/
theorem ae_loop (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (s0 : MachineData) (hfx : AeFix n M ends pp pa s0) :
    ∀ k j s, ends.length - j = k → AeK s0 s → AeAt n M ends pp pa F j s →
      Eventually (step1 chunk025.toExecutable) (AeDone n M ends pp pa F s0) ⟨s, A 945⟩ := by
  intro k
  induction k with
  | zero => intro j s hk _ hL; exact absurd hL.hj (by omega)
  | succ k ih =>
    intro j s hk hK hL
    exact ae_body n M ends pp pa F s0 s j hfx hK hL fun s' h1 h2 h3 => ih (j + 1) s' (by omega) h2 h3

/-- **Indices 937 to 473** (`0x404d70` to `0x4045e9`): the reloads and the `ADDELEMENT` loop.
`hm` and `hma` are two views of the same memory (the frame for the reloads, the arrays for the
loop). Afterwards `active` represents `initActive n ends`. -/
theorem ae_seg (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (G : Mem 64 → Prop)
    (sp : BitVec 64) (n M : Nat) (ends : List Nat) (pp pa : BitVec 64) (F : Mem 64 → Prop)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At (fvM fv M n) ⋆ G))
    (hma : s.dmem =⋆ AeMem n M ends pp pa F (fun _ => 0#64))
    (hsp : s.regs.rsp.toBitVec = sp - 136) (hrbx : s.regs.rbx.toBitVec = pp)
    (hr13 : s.regs.r13.toBitVec = pa) (hrom : RomCells 8 nautyBit bitU 64 s.rom)
    (habs : Absent nautyBit 512 s.dmem)
    (hM : M < 2 ^ 31) (hn0 : 0 < n) (hn : n < 2 ^ 31) (hnM : n ≤ 64 * M)
    (hpp : pp.toNat + 4 * n ≤ 2 ^ 47) (hpa : pa.toNat + 8 * M ≤ 2 ^ 47)
    (hsort : ends.Pairwise (· < ·)) (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 473 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.regs.rbx = s.regs.rbx ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r13 = s.regs.r13 ∧ st.data.regs.r14 = s.regs.r14 ∧
      st.data.regs.r15 = s.regs.r15 ∧ st.data.rom = s.rom ∧
      st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n ∧
      st.data.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
      (∃ ws, SetRep ws M (Hex.GraphIso.Nauty.initActive n ends) ∧
        st.data.dmem =⋆ AeMem n M ends pp pa F ws) ∧ Absent nautyBit 512 st.data.dmem)
      ⟨s, A 937⟩ := by
  refine eventually_trans _ _ _ _ (ae0 s b fv G sp M n hm hsp hM hn0 hn)
    fun σ ⟨hpc, k1, k2, k3, k4, k5, k6, k7, k8, k9, hcx, hr8, hr9, hdx, hdm⟩ => ?_
  obtain ⟨s1, pc1⟩ := σ
  simp only at hpc k1 k2 k3 k4 k5 k6 k7 k8 k9 hcx hr8 hr9 hdx hdm
  subst hpc
  have hfx : AeFix n M ends pp pa s1 := ⟨by rw [k3]; exact hrbx, by rw [k6]; exact hr13, hr8,
    by rw [k9]; exact hrom, hn0, hn, hnM, hpp, hpa, hsort, hlt, hlast⟩
  have hj0 : 0 < ends.length := List.length_pos_of_mem hlast
  refine eventually_weaken _ _ _ _ (fun st ⟨hp, hk, hws, hab⟩ => ⟨hp, hk.rsp.trans k1,
      hk.df.trans k2, hk.rbx.trans k3, hk.rbp.trans k4, hk.r12.trans k5, hk.r13.trans k6,
      hk.r14.trans k7, hk.r15.trans k8, hk.rom.trans k9, by rw [hk.r8]; exact hr8,
      by rw [hk.r9]; exact hr9, hws, hab⟩)
    (ae_loop n M ends pp pa F s1 hfx ends.length 0 s1 (by omega) (AeK.rfl' _)
      ⟨hj0, ?_, ?_, ⟨fun _ => 0#64, ?_, ?_⟩, ?_⟩)
  · rw [nb_actPre_zero]; exact hcx
  · rw [nb_actPre_zero]; exact hdx
  · rw [nb_actPre_zero]; exact NautyVerified.Spec.setRep_empty hnM
  · rw [hdm]; exact hma
  · rw [hdm]; exact habs

end

end Track4.Sp.Fn.NautyBody
