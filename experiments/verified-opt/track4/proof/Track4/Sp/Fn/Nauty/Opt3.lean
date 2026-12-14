import Track4.Sp.Fn.Nauty.OptLem

/-!
# `nauty()`: indices 366 to 403

The remaining option copies: `linelength`; `digraph = 0`, so `tc_level = options->tc_level`
(the `0x4049f0` arm); `outfile` (`stdout` if `NULL`: `cmove` always reads `stdout`); the user
hooks; `mininvarlevel = 0` and `maxinvarlevel = 1` are not negative (the negation arms at
`0x404a00` and `0x404ba0` are not reached); `invararg`. `canong != NULL`, so the
`getcanon && canong == NULL` error tail at `0x404e20` is not reached.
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

theorem pull4 {A B C P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ A ⋆ (B ⋆ (C ⋆ (P ⋆ W)))) :
    m =⋆ P ⋆ (A ⋆ (B ⋆ (C ⋆ W))) := by
  rw [sep_comm_l C, sep_comm_l B, sep_comm_l A] at h; exact h

theorem push4 {A B C P W : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ P ⋆ (A ⋆ (B ⋆ (C ⋆ W)))) :
    m =⋆ A ⋆ (B ⋆ (C ⋆ (P ⋆ W))) := by
  rw [sep_comm_l C, sep_comm_l B, sep_comm_l A]; exact h

/-- An 8-byte store into a field of nauty.c's statics, forgetting the value. -/
theorem nr_st_any {b : NautyF → Int} {F : Mem 64 → Prop} {m m' : Mem 64} (f : NautyF)
    (h : m =⋆ nautyR.At b ⋆ F) {x : BitVec 64} {k : Nat} {v : Int}
    (hm' : m.storeInt x k v = m') (hx : x = nautyR.addr f) (hk : nautyR.width f = k) :
    ∃ w, m' =⋆ nautyR.At (setF b f w) ⋆ F := ⟨v, nr_st f h hm' hx hk⟩

/-- An 8-byte option copied through a 64-bit register. -/
theorem opt_st64' (f : OptF) (c : Int) (hw : optR.width f = 8) (h0 : 0 ≤ c) (h1 : c < 2 ^ 63) :
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64
      (Int.ofBytes (Int.toBytes (optR.width f) c))).toNat).toNat).toInt = c := by
  rw [hw, ofInt_ofBytes_toBytes 64 8 rfl]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [show BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), toInt_ofNat64 (by omega)]

/-- nauty.c's statics after the option copies of indices 366 to 403. -/
def e2bB (b : NautyF → Int) (outv : Int) : NautyF → Int :=
  setF (setF (setF (setF (setF (setF (setF (setF (setF (setF (setF b .linelength 78) .tcLevel 100)
    .outfile outv) .usernodeproc 0) .userautomproc emitGeneratorA) .userlevelproc 0)
    .usercanonproc 0) .invarproc 0) .mininvarlevel 0) .maxinvarlevel 1) .invararg 0

section
attribute [local instance] chunk025_layout
use_sp_nauty_avx

set_option maxHeartbeats 1000000 in
/-- Indices 366 to 379. -/
theorem e2b1 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆
      (Owned 8 stdoutA ⋆ Q))))
    (hr14 : s.regs.r14.toBitVec = optA) (hrax : s.regs.rax.toBitVec.setWidth 32 = 0#32) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 379 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rdx.toBitVec.setWidth 32 = 1#32 ∧ ∃ outv,
      (st.data.dmem =⋆ nautyR.At (setF (setF (setF b .linelength 78) .tcLevel 100) .outfile outv) ⋆ ((frR (sp - 136)).At fv ⋆
        (optR.At (optVals outf fr) ⋆ (Owned 8 stdoutA ⋆ Q)))))
      ⟨s, A 366⟩ := by
  obtain ⟨bs, hbs, hm0⟩ := Owned.elim (pull4 hm)
  have hm := push4 hm0
  clear hm0
  have ho1 := optR.load (pull3 hm) .linelength
  rw [show optVals outf fr OptF.linelength = 78 from rfl] at ho1
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq ho1 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h1 := nautyR.load hm .linelength
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h1 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ _ _ = dm1
  have hn1 := nr_st .linelength hm hd1 (by aval) rfl
  clear hd1
  sym =>
  kstep 3
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrax, BitVec.and_self]
  clear_value vt; subst hvt
  simp only [show ((0#32) == BitVec.zero 32) = true from rfl, ↓reduceIte]
  have ho2 := optR.load (pull3 hn1) .tcLevel
  rw [show optVals outf fr OptF.tcLevel = 100 from rfl] at ho2
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq ho2 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have ho3 := optR.load (pull3 hn1) .outfile
  rw [show optVals outf fr OptF.outfile = outf from rfl] at ho3
  sym =>
  kstep 3
  case h_mem => tactic => exact sep_at_eq ho3 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h2 := nautyR.load hn1 .tcLevel
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h2 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt dm1 _ _ _ = dm2
  have hn2 := nr_st .tcLevel hn1 hd2 (by aval) rfl
  clear hd2
  have ho4 := optR.load (pull3 hn2) .maxinvarlevel
  rw [show optVals outf fr OptF.maxinvarlevel = 1 from rfl] at ho4
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho4 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hso := sep_at_eq (pull4 hn2) (show stdoutA = stdoutA from rfl)
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq hso (by simp only [address_size, rip_addr]; decide)
  case h_len => exact hbs
  kstep 0
  tactic =>
  have h3 := nautyR.load hn2 .outfile
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h3 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd3 : Mem.storeInt dm2 _ _ _ = dm3
  obtain ⟨outv, hn3⟩ := nr_st_any .outfile hn2 hd3 (by aval) rfl
  clear hd3
  rw [opt_st32 .linelength 78 rfl (by decide) (by decide),
    opt_st32 .tcLevel 100 rfl (by decide) (by decide)] at hn3
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by dsimp only; decide, outv,
    push4 (Owned.intro (pull4 hn3) hbs)⟩

set_option maxHeartbeats 1000000 in
/-- Indices 379 to 389: the five 8-byte hook copies. -/
theorem e2b2a (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))
    (hr14 : s.regs.r14.toBitVec = optA) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 389 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ st.data.regs.rdx = s.regs.rdx ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF (setF (setF (setF b .usernodeproc 0)
        .userautomproc emitGeneratorA) .userlevelproc 0) .usercanonproc 0) .invarproc 0) ⋆
        ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))) ⟨s, A 379⟩ := by
  have ho5 := optR.load (pull3 hm) .usernodeproc
  rw [show optVals outf fr OptF.usernodeproc = 0 from rfl] at ho5
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho5 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.usernodeproc) 0)) = 0#64 by decide]
  have h4 := nautyR.load hm .usernodeproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h4 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd4 : Mem.storeInt s.dmem _ _ _ = dm4
  have hn4 := nr_st .usernodeproc hm hd4 (by aval) rfl
  clear hd4
  have ho6 := optR.load (pull3 hn4) .userautomproc
  rw [show optVals outf fr OptF.userautomproc = emitGeneratorA from rfl] at ho6
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho6 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.userautomproc) emitGeneratorA)) = 0x402030#64 by decide]
  have h5 := nautyR.load hn4 .userautomproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h5 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd5 : Mem.storeInt dm4 _ _ _ = dm5
  have hn5 := nr_st .userautomproc hn4 hd5 (by aval) rfl
  clear hd5
  have ho7 := optR.load (pull3 hn5) .userlevelproc
  rw [show optVals outf fr OptF.userlevelproc = 0 from rfl] at ho7
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho7 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.userlevelproc) 0)) = 0#64 by decide]
  have h6 := nautyR.load hn5 .userlevelproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h6 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd6 : Mem.storeInt dm5 _ _ _ = dm6
  have hn6 := nr_st .userlevelproc hn5 hd6 (by aval) rfl
  clear hd6
  have ho8 := optR.load (pull3 hn6) .usercanonproc
  rw [show optVals outf fr OptF.usercanonproc = 0 from rfl] at ho8
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho8 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.usercanonproc) 0)) = 0#64 by decide]
  have h7 := nautyR.load hn6 .usercanonproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h7 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd7 : Mem.storeInt dm6 _ _ _ = dm7
  have hn7 := nr_st .usercanonproc hn6 hd7 (by aval) rfl
  clear hd7
  have ho9 := optR.load (pull3 hn7) .invarproc
  rw [show optVals outf fr OptF.invarproc = 0 from rfl] at ho9
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho9 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (optR.width OptF.invarproc) 0)) = 0#64 by decide]
  have h8 := nautyR.load hn7 .invarproc
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h8 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd8 : Mem.storeInt dm7 _ _ _ = dm8
  have hn8 := nr_st .invarproc hn7 hd8 (by aval) rfl
  clear hd8
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hn8⟩

set_option maxHeartbeats 1000000 in
/-- Indices 389 to 403: the invariant levels and `invararg`; `canong != NULL`. -/
theorem e2b2b (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp pc : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))
    (hr14 : s.regs.r14.toBitVec = optA) (hrdx : s.regs.rdx.toBitVec.setWidth 32 = 1#32)
    (hr15 : s.regs.r15.toBitVec = pc) (hpc : pc ≠ 0) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 403 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF (setF b .mininvarlevel 0) .maxinvarlevel 1) .invararg 0) ⋆
        ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))) ⟨s, A 389⟩ := by
  have ho10 := optR.load (pull3 hm) .mininvarlevel
  rw [show optVals outf fr OptF.mininvarlevel = 0 from rfl] at ho10
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq ho10 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [show BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (optR.width OptF.mininvarlevel) 0)))
    = 0#64 by decide]
  sym =>
  kstep 2
  tactic =>
  rename_i vt _
  have hvt : vt = 0#32 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.and_self]
    try decide
  simp only [hvt, BitVec.msb_zero, Bool.false_eq_true, ↓reduceIte]
  have h9 := nautyR.load hm .mininvarlevel
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h9 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd9 : Mem.storeInt s.dmem _ _ _ = dm9
  have hn9 := nr_st .mininvarlevel hm hd9 (by aval) rfl
  clear hd9
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = 1#32 := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrdx, BitVec.and_self]
  clear_value vt; subst hvt
  try simp only [show (1#32).msb = false from rfl, show ((1#32) == BitVec.zero 32) = false from rfl]
  sym =>
  kstep 1
  tactic =>
  simp only [show (1#32).msb = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have ho11 := optR.load (pull3 hn9) .invararg
  rw [show optVals outf fr OptF.invararg = 0 from rfl] at ho11
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq ho11 (by simp only [optR, OptF.off, hr14]; naddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have h10 := nautyR.load hn9 .maxinvarlevel
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h10 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd10 : Mem.storeInt dm9 _ _ _ = dm10
  have hn10 := nr_st .maxinvarlevel hn9 hd10 (by aval) rfl
  clear hd10
  have h11 := nautyR.load hn10 .invararg
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq h11 (by aval)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd11 : Mem.storeInt dm10 _ _ _ = dm11
  have hn11 := nr_st .invararg hn10 hd11 (by aval) rfl
  clear hd11
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = pc := by
    simp (config := { zetaDelta := true }) only [vt, BitVec.setWidth_eq, hr15, BitVec.and_self,
      Nat.shiftRight_zero, BitVec.ofNat_toNat]
  clear_value vt; subst hvt
  have hpz : (vt == BitVec.zero 64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; exact hpc
  try simp only [hpz]
  sym =>
  kstep 1
  tactic =>
  simp only [hpz, Bool.not_false, ↓reduceIte]
  have hmx : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = 1 := by
    rw [show BitVec.ofNat 32 s.regs.rdx.toNat = s.regs.rdx.toBitVec.setWidth 32 by
      apply BitVec.eq_of_toNat_eq; simp, hrdx]; rfl
  rw [hmx, opt_st32 .invararg 0 rfl (by decide) (by decide)] at hn11
  exact .done _ ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hn11⟩

/-- Indices 379 to 403. -/
theorem e2b2 (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp pc : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))
    (hr14 : s.regs.r14.toBitVec = optA) (hrdx : s.regs.rdx.toBitVec.setWidth 32 = 1#32)
    (hr15 : s.regs.r15.toBitVec = pc) (hpc : pc ≠ 0) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 403 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧
      (st.data.dmem =⋆ nautyR.At (setF (setF (setF (setF (setF (setF (setF (setF b .usernodeproc 0)
        .userautomproc emitGeneratorA) .userlevelproc 0) .usercanonproc 0) .invarproc 0)
        .mininvarlevel 0) .maxinvarlevel 1) .invararg 0) ⋆
        ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆ Q)))) ⟨s, A 379⟩ := by
  refine eventually_trans _ _ _ _ (e2b2a s b fv outf fr Q sp hm hr14) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, ⟨a1, a2, a3, a4, a5, a6⟩, hrom1, hrdx1, hm1⟩
  simp only at hpc1; subst hpc1
  refine eventually_weaken _ _ _ _ ?_ (e2b2b s1 _ fv outf fr Q sp pc hm1 (by rw [a5]; exact hr14)
    (by rw [hrdx1]; exact hrdx) (by rw [a6]; exact hr15) hpc)
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, ⟨b1, b2, b3, b4, b5, b6⟩, hrom2, hm2⟩
  simp only at hpc2 hsp2 hdf2 b1 b2 b3 b4 b5 b6 hrom2 ⊢
  exact ⟨hpc2, hsp2.trans hsp1, hdf2.trans hdf1, ⟨b1.trans a1, b2.trans a2, b3.trans a3,
    b4.trans a4, b5.trans a5, b6.trans a6⟩, hrom2.trans hrom1, hm2⟩

/-- **Indices 366 to 403.** -/
theorem e2b (s : MachineData) (b : NautyF → Int) (fv : FrF → Int) (outf : Int)
    (fr : OptF → Int) (Q : Mem 64 → Prop) (sp pc : BitVec 64)
    (hm : s.dmem =⋆ nautyR.At b ⋆ ((frR (sp - 136)).At fv ⋆ (optR.At (optVals outf fr) ⋆
      (Owned 8 stdoutA ⋆ Q))))
    (hr14 : s.regs.r14.toBitVec = optA) (hrax : s.regs.rax.toBitVec.setWidth 32 = 0#32)
    (hr15 : s.regs.r15.toBitVec = pc) (hpc : pc ≠ 0) :
    Eventually (step1 chunk025.toExecutable) (fun st => st.pc = A 403 ∧
      st.data.regs.rsp = s.regs.rsp ∧ st.data.df = s.df ∧ SavedRegs s st.data ∧
      st.data.rom = s.rom ∧ ∃ outv,
      (st.data.dmem =⋆ nautyR.At (e2bB b outv) ⋆ ((frR (sp - 136)).At fv ⋆
        (optR.At (optVals outf fr) ⋆ (Owned 8 stdoutA ⋆ Q)))))
      ⟨s, A 366⟩ := by
  refine eventually_trans _ _ _ _ (e2b1 s b fv outf fr Q sp hm hr14 hrax) ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hsp1, hdf1, ⟨a1, a2, a3, a4, a5, a6⟩, hrom1, hrdx, outv, hm1⟩
  simp only at hpc1; subst hpc1
  refine eventually_weaken _ _ _ _ ?_ (e2b2 s1 _ fv outf fr _ sp pc hm1 (by rw [a5]; exact hr14) hrdx
    (by rw [a6]; exact hr15) hpc)
  rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, ⟨b1, b2, b3, b4, b5, b6⟩, hrom2, hm2⟩
  simp only at hpc2 hsp2 hdf2 b1 b2 b3 b4 b5 b6 hrom2 ⊢
  exact ⟨hpc2, hsp2.trans hsp1, hdf2.trans hdf1, ⟨b1.trans a1, b2.trans a2, b3.trans a3,
    b4.trans a4, b5.trans a5, b6.trans a6⟩, hrom2.trans hrom1, outv, hm2⟩


end

end Track4.Sp.Fn.NautyBody
