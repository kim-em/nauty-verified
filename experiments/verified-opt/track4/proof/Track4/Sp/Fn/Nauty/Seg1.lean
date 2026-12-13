import Track4.Sp.Fn.Nauty.Frame

/-!
# `nauty()`, segment 1: the prologue, the argument copies and the dispatch copy

From the entry (chunk 25, index 0) to the size checks.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sp.IO (rip_addr)

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

open Track4.Sp.NautyState Track4.Sp.NautyTop Track4.Sparse

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem cell8_low4 {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 v).At a) ⋆ F) :
    m =⋆ Eq ((Int.toBytes 4 v).At a) ⋆ (Eq ((Int.toBytes 4 (v / 256 ^ 4)).At
      (a + BitVec.ofNat 64 4)) ⋆ F) := by
  rw [show (8 : Nat) = 4 + 4 from rfl, nb_toBytes_add,
    Mem.At_append_sep _ _ _ (by simp [Int.toBytes_length]), Int.toBytes_length, sep_assoc] at h
  exact h

theorem sep_swap {P Q Z : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (Q ⋆ Z)) :
    m =⋆ Q ⋆ (P ⋆ Z) := by rw [sep_comm_l]; exact h

theorem n_ofInt_i64 (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [Int64.toInt, BitVec.ofInt_toInt]

/-- Normalise and prove a `kstep` address equation. -/
macro "naddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul,
  ofInt_zero64, ofNat_toNat_bv, ofInt_disp_zero, BitVec.add_zero,
  n_ofInt_i64, Int64.toBitVec_ofNat, FrF.off, Nat.shiftRight_zero, BitVec.ofNat_toNat] <;> bv_omega))

/-- The frame slots during the body, relative to the entry frame `fv0`: the saved registers,
the return address and the arguments unchanged, and the copies of `g`, `orbits`, `ws` and
`worksize`. -/
structure Sl (t : MachineData) (fv0 fv : FrF → Int) : Prop where
  rbx : fv .sRbx = t.regs.rbx.toBitVec.toInt
  rbp : fv .sRbp = t.regs.rbp.toBitVec.toInt
  r12 : fv .sR12 = t.regs.r12.toBitVec.toInt
  r13 : fv .sR13 = t.regs.r13.toBitVec.toInt
  r14 : fv .sR14 = t.regs.r14.toBitVec.toInt
  r15 : fv .sR15 = t.regs.r15.toBitVec.toInt
  ret : fv .ret = fv0 .ret
  aSb : fv .aSb = fv0 .aSb
  aWs : fv .aWs = fv0 .aWs
  aWsz : fv .aWsz = fv0 .aWsz
  aM : fv .aM = fv0 .aM
  aN : fv .aN = fv0 .aN
  aPc : fv .aPc = fv0 .aPc
  l18 : fv .l18 = t.regs.rdi.toBitVec.toInt
  l28 : fv .l28 = t.regs.r8.toBitVec.toInt
  l30 : BitVec.ofInt 64 (fv .l30) = BitVec.ofInt 64 (fv0 .aWs)
  l24 : BitVec.ofInt 32 (fv .l24) = BitVec.ofInt 32 (fv0 .aWsz)

theorem setWidth_ofInt32 (x : Int) : (BitVec.ofInt 64 x).setWidth 32 = BitVec.ofInt 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have h1 := Int.emod_emod_of_dvd x (show ((2 ^ 32 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) by decide)
  have h2 := Int.emod_nonneg x (show ((2 ^ 64 : Nat) : Int) ≠ 0 by decide)
  have h3 := Int.emod_nonneg x (show ((2 ^ 32 : Nat) : Int) ≠ 0 by decide)
  have h4 := Int.emod_nonneg (x % ((2 ^ 64 : Nat) : Int)) (show ((2 ^ 32 : Nat) : Int) ≠ 0 by decide)
  omega

theorem ofNat_emod64 (v : Int) :
    BitVec.ofNat 64 ((v % 18446744073709551616).toNat % 18446744073709551616) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have := Int.emod_nonneg v (show (18446744073709551616 : Int) ≠ 0 by decide)
  have := Int.emod_lt_of_pos v (show (0 : Int) < 18446744073709551616 by decide)
  omega

theorem ofNat_emod32 (v : Int) :
    BitVec.ofNat 32 ((v % 4294967296).toNat % 4294967296) = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have := Int.emod_nonneg v (show (4294967296 : Int) ≠ 0 by decide)
  have := Int.emod_lt_of_pos v (show (0 : Int) < 4294967296 by decide)
  omega

theorem ofNat_emod32' (v : Int) :
    BitVec.ofNat 32 ((v % 4294967296).toNat % 18446744073709551616) = BitVec.ofInt 32 v := by
  rw [← ofNat_emod32 v]
  have := Int.emod_nonneg v (show (4294967296 : Int) ≠ 0 by decide)
  have := Int.emod_lt_of_pos v (show (0 : Int) < 4294967296 by decide)
  congr 1; omega

theorem ofInt_bmod64 (v : Int) :
    BitVec.ofInt 64 (v.bmod 18446744073709551616) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  exact Int.bmod_bmod

theorem ofInt_bmod32 (v : Int) :
    BitVec.ofInt 32 (v.bmod 4294967296) = BitVec.ofInt 32 v := by
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  exact Int.bmod_bmod

/-- The simp set that evaluates frame-slot loads after `setF` stores. -/
macro "nsimp" : tactic => `(tactic| simp [setF, FrF.width, ofInt_ofBytes_toBytes 64 8 rfl,
  ofInt_ofBytes_toBytes 32 4 rfl, ofNat_emod64, ofNat_emod32, ofNat_emod32', setWidth_ofInt32, ofInt_bmod64, ofInt_bmod32])

/-- An aligned SSE store (`movaps`) into memory the separation-logic hypothesis owns (copy of
`Fn/Doref/Frame.lean`'s `storeAvx_sep_al`). -/
theorem nb_storeAvx_sep_al (s : MachineData) (addr : BitVec 64) (w : AvxWidth) (v : w.type)
    (ret : MachineData → Effects) (bs : List UInt8) (R : DataMem → Prop)
    (h_mem : s.dmem =⋆ Eq (bs.At addr) ⋆ R)
    (h_len : bs.length = w.bytes) (h_al : isAligned w.bytes addr = true) :
    have mem' := Mem.storeInt s.dmem addr w.bytes v.toInt
    MachineData.storeAvx s addr v ret true =
      Kraken.require_access Kraken.Effects.require_write_access addr (UInt64.ofNat w.bytes) (fun _ =>
        ret { s with dmem := mem' }) := by
  have h_load : Mem.loadInt s.dmem addr w.bytes = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs addr w.bytes R s.dmem h_mem h_len (by cases w <;> decide)
  simp [MachineData.storeAvx, h_load, h_al]

/-- The 16 bytes a `movdqu` load then `movaps` store moves. -/
theorem nb_bytes16 (z : BitVec 512) (bs : List UInt8) (h : bs.length = 16) :
    Int.toBytes 16 (BitVec.ofNat 128
      (BitVec.replaceLow z (BitVec.ofInt 128 (Int.ofBytes bs))).toNat).toInt = bs := by
  rw [Calloc.replaceLow_low128, ← Int.toBytes_emod, BitVec.toInt_ofInt]
  have : ((Int.ofBytes bs).bmod (2 ^ 128)).take (8 * 16) = (Int.ofBytes bs).take (8 * 16) := by
    simp only [Int.take]
    first
      | exact Int.bmod_emod
      | (rw [Int.bmod_def]; split <;> simp [Int.sub_emod])
  rw [this, Int.toBytes_emod, Int.toBytes_ofBytes 16 bs (by omega),
    List.take_of_length_le (by omega)]

/-- A 16-byte store into two adjacent 8-byte fields of nauty.c's statics. -/
theorem nr_pair_st {b : NautyF → Int} {F : Mem 64 → Prop} {m m' : Mem 64} {f g : NautyF}
    (h : m =⋆ nautyR.At b ⋆ F) (hfg : f ≠ g) (hwf : nautyR.width f = 8)
    (hwg : nautyR.width g = 8) (ha : nautyR.addr g = nautyR.addr f + 8#64)
    {x : BitVec 64} {w : Int} (hm' : m.storeInt x 16 w = m') (hx : x = nautyR.addr f)
    {a c : Int} (hv : Int.toBytes 16 w = Int.toBytes 8 a ++ Int.toBytes 8 c) :
    m' =⋆ nautyR.At (setF (setF b f a) g c) ⋆ F := by
  subst hm' hx
  exact pair_store nautyR h hfg hwf hwg ha w a c hv

/-- An 8-byte store into a field of nauty.c's statics. -/
theorem nr_st {b : NautyF → Int} {F : Mem 64 → Prop} {m m' : Mem 64} (f : NautyF)
    (h : m =⋆ nautyR.At b ⋆ F) {x : BitVec 64} {k : Nat} {v : Int}
    (hm' : m.storeInt x k v = m') (hx : x = nautyR.addr f) (hk : nautyR.width f = k) :
    m' =⋆ nautyR.At (setF b f v) ⋆ F := by
  subst hm' hx hk; exact nautyR.store h f v

theorem pull3 {X Y P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ X ⋆ (Y ⋆ (P ⋆ W))) :
    m =⋆ P ⋆ (X ⋆ (Y ⋆ W)) := by
  rw [sep_comm_l Y, sep_comm_l X] at h; exact h

/-- nauty.c's statics after the dispatch copy (`dispatch = *options->dispatch`, then
`dispatch.refine = dispatch.refine1` when `m == 1`). -/
def dispB (M : Nat) (b : NautyF → Int) : NautyF → Int := fun f => match f with
  | .dIsautom => isautomA | .dTestcanlab => testcanlabA | .dUpdatecan => updatecanA
  | .dRefine => if M = 1 then refine1A else refineA | .dRefine1 => refine1A
  | .dCheapautom => cheapautomA | .dTargetcell => targetcellA | .dFreedyn => nausparseFreedynA
  | .dCheck => nausparseCheckA | .dInit => initA | .dCleanup => 0 | f => b f

theorem dispB_one (b b6 : NautyF → Int) (hb : ∀ f, b6 f = dispB 0 b f) (v : Int)
    (hv : v = refine1A) : ∀ f, setF b6 .dRefine v f = dispB 1 b f := by
  intro f
  by_cases h : f = .dRefine
  · subst h; simp [setF, dispB, hv]
  · rw [setF_ne _ _ h, hb]; cases f <;> simp_all [dispB]

theorem dispB_ne (b b6 : NautyF → Int) (hb : ∀ f, b6 f = dispB 0 b f) {M : Nat} (hM1 : M ≠ 1) :
    ∀ f, b6 f = dispB M b f := by
  intro f; rw [hb]; cases f <;> simp [dispB, hM1]

section
attribute [local instance] chunk025_layout
-- `Fn/Shortprune.lean` (imported through `Targetcell`) duplicates `Fn/KStep.lean`'s AVX `kspec`s.
use_sp_nauty_avx
attribute [local kspec] nb_storeAvx_sep_al

noncomputable abbrev A (k : Nat) : Int64 := chunk025.toExecutable.addrOf k

/-- Indices 0 to 21: the pushes, the argument copies, `options->dispatch` (not `NULL`). -/
theorem seg_a (t : MachineData) (fv : FrF → Int) (ov : OptF → Int) (Z : Mem 64 → Prop)
    (hm : t.dmem =⋆ (frR (t.regs.rsp.toBitVec - 136)).At fv ⋆ (optR.At ov ⋆ Z))
    (hr9 : t.regs.r9.toBitVec = optA) (hdisp : ov .dispatch = ptr dispA) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 21 ∧
      ∃ fv', (st.data.dmem =⋆ (frR (t.regs.rsp.toBitVec - 136)).At fv' ⋆ (optR.At ov ⋆ Z)) ∧
        Sl t fv fv' ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 136 ∧
        st.data.df = t.df ∧ st.data.rom = t.rom ∧
        st.data.regs.rax.toBitVec = BitVec.ofInt 64 (ov .dispatch) ∧
        st.data.regs.rbp = t.regs.rsi ∧ st.data.regs.rbx = t.regs.rbx ∧
        st.data.regs.rcx = t.regs.rcx ∧ st.data.regs.rdx = t.regs.rdx ∧
        st.data.regs.r9 = t.regs.r9 ∧ st.data.regs.r13 = t.regs.r13 ∧
        st.data.regs.r14 = t.regs.r14 ∧
        st.data.regs.r12.toBitVec = BitVec.ofInt 64 (fv .aSb) ∧
        st.data.regs.rsi.toBitVec.setWidth 32 = BitVec.ofInt 32 (fv .aM) ∧
        st.data.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32 (fv .aN) ∧
        st.data.regs.r15.toBitVec = BitVec.ofInt 64 (fv .aPc)) ⟨t, A 0⟩ := by
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm .sR15) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a0
  have hm0 := slot_st hm .sR15 rfl (k := 8) (v := t.regs.r15.toBitVec.toInt) (x := a0) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm0 at hm0 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm0 .sR14) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a1
  have hm1 := slot_st hm0 .sR14 rfl (k := 8) (v := t.regs.r14.toBitVec.toInt) (x := a1) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm1 .sR13) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have hm2 := slot_st hm1 .sR13 rfl (k := 8) (v := t.regs.r13.toBitVec.toInt) (x := a2) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm2 .sR12) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have hm3 := slot_st hm2 .sR12 rfl (k := 8) (v := t.regs.r12.toBitVec.toInt) (x := a3) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm3 .sRbp) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have hm4 := slot_st hm3 .sRbp rfl (k := 8) (v := t.regs.rbp.toBitVec.toInt) (x := a4) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq (frame_load hm4 .sRbx) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have hm5 := slot_st hm4 .sRbx rfl (k := 8) (v := t.regs.rbx.toBitVec.toInt) (x := a5) (by naddr) rfl
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i vsp _
  have hvsp : vsp = t.regs.rsp.toBitVec - 136 := by naddr
  clear_value vsp; subst hvsp
  generalize hfv5 : setF (setF (setF (setF (setF (setF fv FrF.sR15 _) FrF.sR14 _) FrF.sR13 _)
    FrF.sR12 _) FrF.sRbp _) FrF.sRbx _ = fv5 at hm5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm5 .aWs) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm5 .l28) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd6 : Mem.storeInt dm5 _ _ _ = dm6
  have hm6 := slot_st hm5 .l28 hd6 (by naddr) rfl
  clear hd6
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm6 .l18) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd7 : Mem.storeInt dm6 _ _ _ = dm7
  have hm7 := slot_st hm6 .l18 hd7 (by naddr) rfl
  clear hd7
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm7 .aSb) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm7 .l30) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd8 : Mem.storeInt dm7 _ _ _ = dm8
  have hm8 := slot_st hm7 .l30 hd8 (by naddr) rfl
  clear hd8
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (cell8_low4 (frame_load hm8 .aWsz)) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (cell8_low4 (frame_load hm8 .aM)) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (cell8_low4 (frame_load hm8 .aN)) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm8 .l24) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd9 : Mem.storeInt dm8 _ _ _ = dm9
  have hm9 := slot_st hm8 .l24 hd9 (by naddr) rfl
  clear hd9
  have ho := optR.load (sep_swap hm9) .dispatch
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho (by simp only [optR, OptF.off, hr9]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hm9 .aPc) (by naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.dispatch)
    (ov OptF.dispatch))) = dispA by rw [hdisp]; decide]
  sym =>
  kstep 2
  tactic =>
  subst hfv5
  refine .done _ ⟨rfl, _, hm9, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> nsimp
  · exact (by rw [hdisp]; decide : (4276384#64 : BitVec 64) = BitVec.ofInt 64 (ov .dispatch))
  all_goals nsimp

/-- `st` is `s` up to `rax` and the flags. -/
structure SameX (s st : MachineData) : Prop where
  rbx : st.regs.rbx = s.regs.rbx
  rcx : st.regs.rcx = s.regs.rcx
  rdx : st.regs.rdx = s.regs.rdx
  rsi : st.regs.rsi = s.regs.rsi
  rdi : st.regs.rdi = s.regs.rdi
  rbp : st.regs.rbp = s.regs.rbp
  rsp : st.regs.rsp = s.regs.rsp
  r8 : st.regs.r8 = s.regs.r8
  r9 : st.regs.r9 = s.regs.r9
  r12 : st.regs.r12 = s.regs.r12
  r13 : st.regs.r13 = s.regs.r13
  r14 : st.regs.r14 = s.regs.r14
  r15 : st.regs.r15 = s.regs.r15
  dmem : st.dmem = s.dmem
  df : st.df = s.df
  rom : st.rom = s.rom

/-- Indices 41 to 172: the dispatch vector's `NULL` tests (the `fwrite`/`exit` at
`0x4040c9`/`0x4040d3` are not reached: the slots hold the sparse entries) and the size checks
(`m > 0x1dcd651`, `n > 0x77359400`, `64 m < n`: the `fprintf` tails at `0x4049b8`/`0x404058` are
not reached since `M ≤ 1024`, `n ≤ 64 M`), `n ≠ 0`. -/
theorem seg_c (s : MachineData) (b : NautyF → Int) (X : Mem 64 → Prop) (M n : Nat)
    (hm : s.dmem =⋆ nautyR.At b ⋆ X) (hU : b .dUpdatecan = updatecanA)
    (hT : b .dTargetcell = targetcellA) (hC : b .dCheapautom = cheapautomA)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hM : M ≤ 1024) (hn0 : 0 < n) (hn : n ≤ 64 * M) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 172 ∧ SameX s st.data)
      ⟨s, A 41⟩ := by
  have h1 := nautyR.load hm .dUpdatecan
  rw [hU] at h1
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i st0
  have hz : st0.zf = false := by
    simp (config := { zetaDelta := true }) only [st0, show nautyR.width .dUpdatecan = 8 from rfl]
    decide
  clear_value st0
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have h2 := nautyR.load hm .dTargetcell
  rw [hT] at h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hz
  rename_i st0
  have hz : st0.zf = false := by
    simp (config := { zetaDelta := true }) only [st0, show nautyR.width .dTargetcell = 8 from rfl]
    decide
  clear_value st0
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  have h3 := nautyR.load hm .dCheapautom
  rw [hC] at h3
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    simp only [address_size, rip_addr]; decide
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hz
  rename_i st0
  have hz : st0.zf = false := by
    simp (config := { zetaDelta := true }) only [st0, show nautyR.width .dCheapautom = 8 from rfl]
    decide
  clear_value st0
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i st0
  clear hz
  have hg : (!st0.zf && st0.sf == st0.of) = false := by
    simp (config := { zetaDelta := true }) only [st0, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hsi]
    rw [show (31250001 : Int) = (31250001#32).toInt by decide, cond_g32,
      toInt_ofNat32 (x := M) (by omega)]
    simp only [decide_eq_false_iff_not]
    have hk : (31250001#32).toInt = 31250001 := by decide
    omega
  clear_value st0
  sym =>
  kstep 1
  tactic =>
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  clear hg
  rename_i st1
  have hg : (!st1.zf && st1.sf == st1.of) = false := by
    simp (config := { zetaDelta := true }) only [st1, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8]
    rw [show (2000000000 : Int) = (2000000000#32).toInt by decide, cond_g32,
      toInt_ofNat32 (x := n) (by omega)]
    simp only [decide_eq_false_iff_not]
    have hk : (2000000000#32).toInt = 2000000000 := by decide
    omega
  clear_value st1
  sym =>
  kstep 1
  tactic =>
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true }) only [cnt]
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, show ((6 : Nat) == 1) = false from rfl,
    show (6 : Nat) < 32 from by decide, Bool.false_eq_true, ↓reduceIte]
  have hsiN : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = M := by
    have := congrArg BitVec.toNat hsi
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  have hr8N : s.regs.r8.toBitVec.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat hr8
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  have hax : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64
      (BitVec.ofNat 32 s.regs.rsi.toNat)).toNat).toNat <<< 6 = BitVec.ofNat 32 (64 * M) := by
    apply BitVec.eq_of_toNat_eq
    have h' : s.regs.rsi.toNat % 2 ^ 32 = M := by rw [← UInt64.toNat_toBitVec]; exact hsiN
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      Nat.shiftLeft_eq]
    omega
  rw [hax]
  sym =>
  kstep 1
  tactic =>
  rename_i st3
  have hl : (st3.sf != st3.of) = false := by
    simp (config := { zetaDelta := true }) only [st3, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8]
    have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (64 * M))) =
        BitVec.ofNat 32 (64 * M) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e, cond_l32, toInt_ofNat32 (x := 64 * M) (by omega), toInt_ofNat32 (x := n) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  clear_value st3
  sym =>
  kstep 1
  tactic =>
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 n := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hr8, BitVec.and_self]
  clear_value vt; subst hvt
  have hnz : (BitVec.ofNat 32 n == BitVec.zero 32) = false := by
    rw [zero_iff32, toInt_ofNat32 (by omega)]; simp; omega
  sym =>
  kstep 1
  tactic =>
  simp only [hnz, Bool.not_false, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩⟩
set_option maxHeartbeats 400000 in
/-- Indices 21 to 154: the dispatch copy (`movdqu`/`movaps` pairs, slot 10 by `mov`) and
`options->userrefproc == NULL`. -/
theorem seg_b (s : MachineData) (fv : FrF → Int) (ov : OptF → Int) (b : NautyF → Int)
    (Z : Mem 64 → Prop)
    (hm : s.dmem =⋆ (frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆ (nautyR.At b ⋆
      (DispAt ⋆ Z))))
    (hrax : s.regs.rax.toBitVec = dispA) (hr9 : s.regs.r9.toBitVec = optA)
    (hurp : ov .userrefproc = 0) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 154 ∧
      (∃ b', (st.data.dmem =⋆ nautyR.At b' ⋆ ((frR (s.regs.rsp.toBitVec)).At fv ⋆
        (optR.At ov ⋆ (DispAt ⋆ Z)))) ∧ ∀ f, b' f = dispB 0 b f) ∧
      st.data.regs.rbp = s.regs.rbp ∧ st.data.regs.rsi = s.regs.rsi ∧
      st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r12 = s.regs.r12 ∧
      st.data.regs.r15 = s.regs.r15 ∧ st.data.regs.rsp = s.regs.rsp ∧
      st.data.regs.rbx.toBitVec = s.regs.rdx.toBitVec ∧
      st.data.regs.r13.toBitVec = s.regs.rcx.toBitVec ∧
      st.data.regs.r14.toBitVec = s.regs.r9.toBitVec ∧
      st.data.df = s.df ∧ st.data.rom = s.rom) ⟨s, A 21⟩ := by
  have hd : s.dmem =⋆ DispAt ⋆ ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆
      (nautyR.At b ⋆ Z))) := by
    have e : ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆ (nautyR.At b ⋆ (DispAt ⋆ Z)))) =
      (DispAt ⋆ ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆ (nautyR.At b ⋆ Z)))) := by
      ac_rfl
    rw [← e]; exact hm
  unfold DispAt at hd
  obtain ⟨F0, hp0⟩ := nb_pair_load hd (i := 0) (by decide)
  obtain ⟨F1, hp1⟩ := nb_pair_load hd (i := 2) (by decide)
  obtain ⟨F2, hp2⟩ := nb_pair_load hd (i := 4) (by decide)
  obtain ⟨F3, hp3⟩ := nb_pair_load hd (i := 6) (by decide)
  obtain ⟨F4, hp4⟩ := nb_pair_load hd (i := 8) (by decide)
  obtain ⟨F5, hp5⟩ := CellsAt.load hd (i := 10) (by decide)
  have hn : s.dmem =⋆ nautyR.At b ⋆ ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆
      (DispAt ⋆ Z))) := by
    have e : ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆ (nautyR.At b ⋆ (DispAt ⋆ Z)))) =
      (nautyR.At b ⋆ ((frR (s.regs.rsp.toBitVec)).At fv ⋆ (optR.At ov ⋆ (DispAt ⋆ Z)))) := by
      ac_rfl
    rw [← e]; exact hm
  have hq0 := pair_load nautyR hn (f := .dIsautom) (g := .dTestcanlab) (by decide) rfl rfl (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hp0 (by simp [hrax, cellAddr])
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 1
  case h_mem => tactic => exact sep_at_eq hp1 (by simp [hrax, cellAddr] <;> naddr)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 3
  case h_mem => tactic => exact sep_at_eq hp2 (by simp [hrax, cellAddr] <;> naddr)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 1
  case h_mem => tactic => exact sep_at_eq hp3 (by simp [hrax, cellAddr] <;> naddr)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 2
  case h_mem => tactic => exact sep_at_eq hp4 (by simp [hrax, cellAddr] <;> naddr)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  kstep 1
  case h_mem => tactic => exact sep_at_eq hp5 (by simp [hrax, cellAddr] <;> naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq0 (by simp only [address_size, rip_addr]; decide)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  case h_al => tactic => decide
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dn1
  have hn1 := nr_pair_st hn (f := .dIsautom) (g := .dTestcanlab) (by decide) rfl rfl (by decide) hd1
    (by simp only [address_size, rip_addr]; decide)
    (nb_bytes16 _ _ (by simp [Int.toBytes_length]))
  clear hd1
  have hq1 := pair_load nautyR hn1 (f := .dUpdatecan) (g := .dRefine) (by decide) rfl rfl (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq1 (by simp only [address_size, rip_addr]; decide)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  case h_al => tactic => decide
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dn1 _ _ _ = dn2
  have hn2 := nr_pair_st hn1 (f := .dUpdatecan) (g := .dRefine) (by decide) rfl rfl (by decide) hd2
    (by simp only [address_size, rip_addr]; decide)
    (nb_bytes16 _ _ (by simp [Int.toBytes_length]))
  clear hd2
  have hq2 := nautyR.load hn2 .dCleanup
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq2 (by simp only [address_size, rip_addr]; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dn2 _ _ _ = dn3
  have hn3 := nr_st .dCleanup hn2 hd3 (by simp only [address_size, rip_addr]; decide) rfl
  clear hd3
  have ho := optR.load (pull3 hn3) .userrefproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho (by simp only [optR, OptF.off, hr9]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hq4 := pair_load nautyR hn3 (f := .dRefine1) (g := .dCheapautom) (by decide) rfl rfl (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq4 (by simp only [address_size, rip_addr]; decide)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  case h_al => tactic => decide
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt dn3 _ _ _ = dn4
  have hn4 := nr_pair_st hn3 (f := .dRefine1) (g := .dCheapautom) (by decide) rfl rfl (by decide) hd4
    (by simp only [address_size, rip_addr]; decide)
    (nb_bytes16 _ _ (by simp [Int.toBytes_length]))
  clear hd4
  have hq5 := pair_load nautyR hn4 (f := .dTargetcell) (g := .dFreedyn) (by decide) rfl rfl (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq5 (by simp only [address_size, rip_addr]; decide)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  case h_al => tactic => decide
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dn4 _ _ _ = dn5
  have hn5 := nr_pair_st hn4 (f := .dTargetcell) (g := .dFreedyn) (by decide) rfl rfl (by decide) hd5
    (by simp only [address_size, rip_addr]; decide)
    (nb_bytes16 _ _ (by simp [Int.toBytes_length]))
  clear hd5
  have hq6 := pair_load nautyR hn5 (f := .dCheck) (g := .dInit) (by decide) rfl rfl (by decide)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hq6 (by simp only [address_size, rip_addr]; decide)
  case h_len => tactic => simp only [List.length_append, Int.toBytes_length]
  case h_al => tactic => decide
  kstep 0
  tactic =>
  generalize hd6 : Mem.storeInt dn5 _ _ _ = dn6
  have hn6 := nr_pair_st hn5 (f := .dCheck) (g := .dInit) (by decide) rfl rfl (by decide) hd6
    (by simp only [address_size, rip_addr]; decide)
    (nb_bytes16 _ _ (by simp [Int.toBytes_length]))
  clear hd6
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.userrefproc)
    (ov OptF.userrefproc))) = 0#64 by rw [hurp]; decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#64 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#64) == BitVec.zero 64) = true from rfl, ↓reduceIte]
  generalize hb6 : setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF b _ _) _ _)
    _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _ = b6 at hn6
  have hb6' : ∀ f, b6 f = dispB 0 b f := by
    intro f; subst hb6; cases f <;> simp [setF, dispB, dispVals] <;> decide
  exact .done _ ⟨rfl, ⟨_, hn6, hb6'⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option maxHeartbeats 400000 in
/-- Indices 154 to 41: `dispatch.refine1 != NULL` and `m == 1` give `dispatch.refine =
dispatch.refine1`; otherwise `dispatch.refine != NULL` (the `fwrite`/`exit` at
`0x4040c9`/`0x4040d3` are not reached). -/
theorem seg_b2 (s : MachineData) (b b6 : NautyF → Int) (W : Mem 64 → Prop) (M : Nat)
    (hm : s.dmem =⋆ nautyR.At b6 ⋆ W) (hb : ∀ f, b6 f = dispB 0 b f) (hM : M < 2 ^ 31)
    (hsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 M) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 41 ∧
      (∃ b', (st.data.dmem =⋆ nautyR.At b' ⋆ W) ∧ ∀ f, b' f = dispB M b f) ∧
      st.data.regs.rbx = s.regs.rbx ∧ st.data.regs.rbp = s.regs.rbp ∧
      st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r8 = s.regs.r8 ∧
      st.data.regs.r12 = s.regs.r12 ∧ st.data.regs.r13 = s.regs.r13 ∧
      st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ st.data.rom = s.rom) ⟨s, A 154⟩ := by
  have hq := nautyR.load hm .dRefine1
  rw [hb .dRefine1] at hq
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hq (by simp only [address_size, rip_addr]; decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofInt 64 refine1A := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self, dispB, show nautyR.width .dRefine1 = 8 from rfl,
      ofInt_ofBytes_toBytes 64 8 rfl]
  clear_value vt; subst hvt
  simp only [show (BitVec.ofInt 64 refine1A == BitVec.zero 64) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.Sp.IO.ite_False']
  sym =>
  kstep 1
  tactic =>
  rename_i st0
  have hz : st0.zf = decide (M = 1) := by
    simp (config := { zetaDelta := true }) only [st0, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hsi]
    rw [cond_z32]
    by_cases h : M = 1
    · subst h; decide
    · have : BitVec.ofNat 32 M ≠ 1#32 := fun e => h (by
        have := congrArg BitVec.toNat e; simp at this; omega)
      simp [this, h]
  clear_value st0
  sym =>
  kstep 1
  tactic =>
  by_cases hM1 : M = 1
  · simp only [hz, hM1, decide_true, ↓reduceIte]
    have hq2 := nautyR.load hm .dRefine
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at_eq hq2 (by simp only [address_size, rip_addr]; decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hd : Mem.storeInt s.dmem _ _ _ = dm1
    have hm1 := nr_st .dRefine hm hd (by simp only [address_size, rip_addr]; decide) rfl
    sym =>
    kstep 1
    tactic =>
    refine .done _ ⟨rfl, ⟨_, hm1, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hM1
    exact dispB_one b b6 hb _ (by simp [dispB, ofInt_ofBytes_toBytes 64 8 rfl]; decide)
  · simp only [hz, show decide (M = 1) = false by simp [hM1], Bool.false_eq_true, ↓reduceIte]
    have hq2 := nautyR.load hm .dRefine
    rw [hb .dRefine] at hq2
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at_eq hq2 (by simp only [address_size, rip_addr]; decide)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    rename_i st1
    have hz1 : st1.zf = false := by
      simp (config := { zetaDelta := true }) only [st1, dispB,
        show nautyR.width .dRefine = 8 from rfl]
      decide
    clear_value st1
    sym =>
    kstep 1
    tactic =>
    simp only [hz1, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨rfl, ⟨_, hm, dispB_ne b b6 hb hM1⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

end

end Track4.Sp.Fn.NautyBody
