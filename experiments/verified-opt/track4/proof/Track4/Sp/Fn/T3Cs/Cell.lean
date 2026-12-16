import Track4.Sp.Fn.T3Cs.Entry

/-!
# `t3s_cs`, part 4: the CELLSTART init's blocks (any layout)

* `sl0`-`sl3` (29-45): the x4 singleton scan's lanes (`movslq lab[i+d]`, `cmpl ptn[i+d]`, `jg`,
  the store `CELLSTART[lab[i+d]] = n`), each to `.Lcs_nt` (69) or the next lane; `sl_tail`
  (46-51): `i += 4`, `i + 4 ≤ n` back to 29, else `i < n` to the scalar scan (52), else done (60).
* `ss1` (52-59): the scalar singleton scan, gcc's 157-163/152-156 with a 64-bit index.
* `snt` (69-71): `CELLSTART[lab[j]] = j`, `rcx = j`, to `.Lcs_p` (72).
* `sph` (72-77, 94-98): `ptn[p] ≤ level` ends the cell (105); `p + 4 ≥ n` the scalar step (gcc's
  do-while: `p + 1` is in the cell, `ptnLast`), else the x4 cell lanes (78).
* `pl0`-`pl2` (78-89, 99-104), `pl3` (90-93): the cell lanes (`movslq lab[p+d+1]`, the store
  `CELLSTART[lab[p+d+1]] = i`, `cmpl ptn[p+d+1]`, `jle`), each to `.Lcs_pe` (105) or the next;
  the last one `p += 4` back to 72.
* `spe` (105-110): `j = p + 1 < n` back to `.Lcs_top` (25), else `ecx = n`, `jmp 0x40ad0b`.

Every read is at an index below `n`: the singleton lanes run only when `i + 4 ≤ n`, the cell
lanes only when `p + 4 < n`, and the scalar steps read `i < n` / `p + 1 < n` as gcc does.
-/

namespace Track4.Sp.Fn.T3Cs

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Track4.IO (rip_addr bv_ne_zero)
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- Close a `BitVec 64` equation of sums of literals and `ofNat`s by `toNat` arithmetic. -/
macro "bvn" : tactic => `(tactic| first | rfl |
  (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

section
variable [WellFormedLayout csProg]

set_option maxHeartbeats 4000000 in
/-- Singleton lane 0 (29-33): `rax = lab[i + 0]`; `ptn[i + 0] > level` to `.Lcs_nt` (69, through
0 `addq $1,%rdx`), else `CELLSTART[lab[i + 0]] = n` and on to 34. -/
theorem sl0 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : CB t P lab ptn active numcells V q starts i 0 s) (hb : i + 4 ≤ P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 69 ∧
          ∃ V', NT t P lab ptn active numcells V' q starts (i + 0) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 34 ∧ ∃ V', CB t P lab ptn active numcells V' q
          (starts.set! lab[i + 0]! P.n) i (0 + 1) m.data))
      ⟨s, csProg.toExecutable.addrOf 29⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hi : i + 0 < P.n := by omega
  have hli := hR.labSmall (i + 0) hi
  have hpi := hR.ptnSmall (i + 0) hi
  have hrdx := hH.rdx
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (i + 0)))) =
      BitVec.ofNat 32 ptn[i + 0]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (i + 0))))) =
      BitVec.ofNat 64 lab[i + 0]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[i + 0]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[i + 0]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    sym =>
    kstep 0
    tactic =>
    refine .done _ (Or.inl ⟨rfl, V, ⟨⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩, hC.at_.fr, hm⟩,
      hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hH.k.rdi⟩,
      ?_, by omega, hH.w1, hH.ix, hH.ssz⟩, rfl, hi, hgt⟩⟩)
    cnorm [hrdx] <;> bvn
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : ptn[i + 0]! ≤ P.level := by omega
    have hl1 : lab[i + 0]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hrdx, by omega,
      by rw [show i + (0 + 1) = i + 0 + 1 by omega]; exact hw1,
      by rw [show i + (0 + 1) = i + 0 + 1 by omega]; exact hix, by simp [hH.ssz]⟩⟩)

set_option maxHeartbeats 4000000 in
/-- Singleton lane 1 (34-37): `rax = lab[i + 1]`; `ptn[i + 1] > level` to `.Lcs_nt` (69, through
1 `addq $1,%rdx`), else `CELLSTART[lab[i + 1]] = n` and on to 38. -/
theorem sl1 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : CB t P lab ptn active numcells V q starts i 1 s) (hb : i + 4 ≤ P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 69 ∧
          ∃ V', NT t P lab ptn active numcells V' q starts (i + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 38 ∧ ∃ V', CB t P lab ptn active numcells V' q
          (starts.set! lab[i + 1]! P.n) i (1 + 1) m.data))
      ⟨s, csProg.toExecutable.addrOf 34⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hi : i + 1 < P.n := by omega
  have hli := hR.labSmall (i + 1) hi
  have hpi := hR.ptnSmall (i + 1) hi
  have hrdx := hH.rdx
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (i + 1)))) =
      BitVec.ofNat 32 ptn[i + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (i + 1))))) =
      BitVec.ofNat 64 lab[i + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[i + 1]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[i + 1]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inl ⟨rfl, V, ⟨⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩, hC.at_.fr, hm⟩,
      hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hH.k.rdi⟩,
      ?_, by omega, hH.w1, hH.ix, hH.ssz⟩, rfl, hi, hgt⟩⟩)
    cnorm [hrdx] <;> bvn
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : ptn[i + 1]! ≤ P.level := by omega
    have hl1 : lab[i + 1]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hrdx, by omega,
      by rw [show i + (1 + 1) = i + 1 + 1 by omega]; exact hw1,
      by rw [show i + (1 + 1) = i + 1 + 1 by omega]; exact hix, by simp [hH.ssz]⟩⟩)

set_option maxHeartbeats 4000000 in
/-- Singleton lane 2 (38-41): `rax = lab[i + 2]`; `ptn[i + 2] > level` to `.Lcs_nt` (69, through
2 `addq $1,%rdx`), else `CELLSTART[lab[i + 2]] = n` and on to 42. -/
theorem sl2 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : CB t P lab ptn active numcells V q starts i 2 s) (hb : i + 4 ≤ P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 69 ∧
          ∃ V', NT t P lab ptn active numcells V' q starts (i + 2) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 42 ∧ ∃ V', CB t P lab ptn active numcells V' q
          (starts.set! lab[i + 2]! P.n) i (2 + 1) m.data))
      ⟨s, csProg.toExecutable.addrOf 38⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hi : i + 2 < P.n := by omega
  have hli := hR.labSmall (i + 2) hi
  have hpi := hR.ptnSmall (i + 2) hi
  have hrdx := hH.rdx
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (i + 2)))) =
      BitVec.ofNat 32 ptn[i + 2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (i + 2))))) =
      BitVec.ofNat 64 lab[i + 2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[i + 2]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[i + 2]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ (Or.inl ⟨rfl, V, ⟨⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩, hC.at_.fr, hm⟩,
      hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hH.k.rdi⟩,
      ?_, by omega, hH.w1, hH.ix, hH.ssz⟩, rfl, hi, hgt⟩⟩)
    cnorm [hrdx] <;> bvn
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : ptn[i + 2]! ≤ P.level := by omega
    have hl1 : lab[i + 2]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hrdx, by omega,
      by rw [show i + (2 + 1) = i + 2 + 1 by omega]; exact hw1,
      by rw [show i + (2 + 1) = i + 2 + 1 by omega]; exact hix, by simp [hH.ssz]⟩⟩)

set_option maxHeartbeats 4000000 in
/-- Singleton lane 3 (42-45): `rax = lab[i + 3]`; `ptn[i + 3] > level` to `.Lcs_nt` (69, through
3 `addq $1,%rdx`), else `CELLSTART[lab[i + 3]] = n` and on to 46. -/
theorem sl3 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : CB t P lab ptn active numcells V q starts i 3 s) (hb : i + 4 ≤ P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 69 ∧
          ∃ V', NT t P lab ptn active numcells V' q starts (i + 3) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 46 ∧ ∃ V', CB t P lab ptn active numcells V' q
          (starts.set! lab[i + 3]! P.n) i (3 + 1) m.data))
      ⟨s, csProg.toExecutable.addrOf 42⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hi : i + 3 < P.n := by omega
  have hli := hR.labSmall (i + 3) hi
  have hpi := hR.ptnSmall (i + 3) hi
  have hrdx := hH.rdx
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 12) = 12#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 12) = 12#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (i + 3)))) =
      BitVec.ofNat 32 ptn[i + 3]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (i + 3))))) =
      BitVec.ofNat 64 lab[i + 3]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[i + 3]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[i + 3]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    sym =>
    kstep 3
    tactic =>
    refine .done _ (Or.inl ⟨rfl, V, ⟨⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩, hC.at_.fr, hm⟩,
      hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hH.k.rdi⟩,
      ?_, by omega, hH.w1, hH.ix, hH.ssz⟩, rfl, hi, hgt⟩⟩)
    cnorm [hrdx] <;> bvn
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : ptn[i + 3]! ≤ P.level := by omega
    have hl1 : lab[i + 3]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hrdx, by omega,
      by rw [show i + (3 + 1) = i + 3 + 1 by omega]; exact hw1,
      by rw [show i + (3 + 1) = i + 3 + 1 by omega]; exact hix, by simp [hH.ssz]⟩⟩)

set_option maxHeartbeats 4000000 in
/-- Cell lane 0 (78-81): `CELLSTART[lab[p + 1]] = i`; `ptn[p + 1] ≤ level` to `.Lcs_pe` (105, through
1 `addq $1,%rcx`), else on to 82. -/
theorem pl0 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : PG t P lab ptn active numcells V q starts i p 0 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 105 ∧ ∃ V', PE t P lab ptn active numcells V' q
          (cellFold lab starts i (p + 1 + 1 - i)) (p + 1 + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 82 ∧
          ∃ V', PG t P lab ptn active numcells V' q starts i p 1 m.data))
      ⟨s, csProg.toExecutable.addrOf 78⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hp4 := hH.p4
  have hip := hH.ip
  have hj : p + 1 < P.n := by omega
  have hlj := hR.labSmall _ hj
  have hpj := hR.ptnSmall _ hj
  have hl1 : lab[p + 1]! < P.c1 := by have := hF.c1; omega
  have hrcx := hH.rcx
  obtain ⟨F1, hF1⟩ := lab_load hm hj
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (p + 1))))) =
      BitVec.ofNat 64 lab[p + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hj, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hH.rdx]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    rw [toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  have hsz : (cellFold lab starts i (p + 0 + 1 - i)).size = P.n := by
    rw [cellFold_size, hH.ssz]
  have hw1 := w1_step hH.w1 hsz hlj i
  rw [show p + 0 + 1 = p + 1 by omega, ← fold_snoc lab starts i (p + 1) (by have := hH.ip; omega)] at hw1
  have hcf : cellFold lab starts i (p + 1 + 1 - i) =
      (List.range' i (p + 1 + 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts := rfl
  obtain ⟨F2, hF2⟩ := ptn_load hm1 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 4) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (p + 1)))) =
      BitVec.ofNat 32 ptn[p + 1]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hj, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  simp only [hpa, hlv]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (ptn[p + 1]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_le32, toInt_ofNat32 hpj, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : ptn[p + 1]! ≤ P.level
  · simp only [hcnd, hle, decide_true, ↓reduceIte]
    have hix := ix_cell hH.ix (show i < p + 1 by have := hH.ip; omega) hj hR.ptnSize
      (fun x h1 h2 => hH.hlt x h1 (by omega)) hle
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inl ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, ?_, by omega, by omega,
      by first | exact hw1 | (rw [hcf]; exact hw1), hix, by rw [cellFold_size, hH.ssz]⟩⟩)
    cnorm [hrcx] <;> first | rfl |
      (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · simp only [hcnd, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hH.rdx, hrcx, hH.ip,
      hp4, fun x h1 h2 => ?_, by first | exact hw1 | (rw [hcf]; exact hw1),
      hH.ix, hH.ssz⟩⟩)
    rcases Nat.lt_or_ge x (p + 1) with h | h
    · exact hH.hlt x h1 (by omega)
    · rw [show x = p + 1 by omega]; omega

set_option maxHeartbeats 4000000 in
/-- Cell lane 1 (82-85): `CELLSTART[lab[p + 2]] = i`; `ptn[p + 2] ≤ level` to `.Lcs_pe` (105, through
2 `addq $1,%rcx`), else on to 86. -/
theorem pl1 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : PG t P lab ptn active numcells V q starts i p 1 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 105 ∧ ∃ V', PE t P lab ptn active numcells V' q
          (cellFold lab starts i (p + 2 + 1 - i)) (p + 2 + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 86 ∧
          ∃ V', PG t P lab ptn active numcells V' q starts i p 2 m.data))
      ⟨s, csProg.toExecutable.addrOf 82⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hp4 := hH.p4
  have hip := hH.ip
  have hj : p + 2 < P.n := by omega
  have hlj := hR.labSmall _ hj
  have hpj := hR.ptnSmall _ hj
  have hl1 : lab[p + 2]! < P.c1 := by have := hF.c1; omega
  have hrcx := hH.rcx
  obtain ⟨F1, hF1⟩ := lab_load hm hj
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (p + 2))))) =
      BitVec.ofNat 64 lab[p + 2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hj, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hH.rdx]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    rw [toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  have hsz : (cellFold lab starts i (p + 1 + 1 - i)).size = P.n := by
    rw [cellFold_size, hH.ssz]
  have hw1 := w1_step hH.w1 hsz hlj i
  rw [show p + 1 + 1 = p + 2 by omega, ← fold_snoc lab starts i (p + 2) (by have := hH.ip; omega)] at hw1
  have hcf : cellFold lab starts i (p + 2 + 1 - i) =
      (List.range' i (p + 2 + 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts := rfl
  obtain ⟨F2, hF2⟩ := ptn_load hm1 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (p + 2)))) =
      BitVec.ofNat 32 ptn[p + 2]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hj, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  simp only [hpa, hlv]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (ptn[p + 2]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_le32, toInt_ofNat32 hpj, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : ptn[p + 2]! ≤ P.level
  · simp only [hcnd, hle, decide_true, ↓reduceIte]
    have hix := ix_cell hH.ix (show i < p + 2 by have := hH.ip; omega) hj hR.ptnSize
      (fun x h1 h2 => hH.hlt x h1 (by omega)) hle
    sym =>
    kstep 2
    tactic =>
    refine .done _ (Or.inl ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, ?_, by omega, by omega,
      by first | exact hw1 | (rw [hcf]; exact hw1), hix, by rw [cellFold_size, hH.ssz]⟩⟩)
    cnorm [hrcx] <;> first | rfl |
      (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · simp only [hcnd, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hH.rdx, hrcx, hH.ip,
      hp4, fun x h1 h2 => ?_, by first | exact hw1 | (rw [hcf]; exact hw1),
      hH.ix, hH.ssz⟩⟩)
    rcases Nat.lt_or_ge x (p + 2) with h | h
    · exact hH.hlt x h1 (by omega)
    · rw [show x = p + 2 by omega]; omega

set_option maxHeartbeats 4000000 in
/-- Cell lane 2 (86-89): `CELLSTART[lab[p + 3]] = i`; `ptn[p + 3] ≤ level` to `.Lcs_pe` (105, through
3 `addq $1,%rcx`), else on to 90. -/
theorem pl2 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : PG t P lab ptn active numcells V q starts i p 2 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 105 ∧ ∃ V', PE t P lab ptn active numcells V' q
          (cellFold lab starts i (p + 3 + 1 - i)) (p + 3 + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 90 ∧
          ∃ V', PG t P lab ptn active numcells V' q starts i p 3 m.data))
      ⟨s, csProg.toExecutable.addrOf 86⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hp4 := hH.p4
  have hip := hH.ip
  have hj : p + 3 < P.n := by omega
  have hlj := hR.labSmall _ hj
  have hpj := hR.ptnSmall _ hj
  have hl1 : lab[p + 3]! < P.c1 := by have := hF.c1; omega
  have hrcx := hH.rcx
  obtain ⟨F1, hF1⟩ := lab_load hm hj
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (p + 3))))) =
      BitVec.ofNat 64 lab[p + 3]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hj, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 12) = 12#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hH.rdx]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    rw [toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  have hsz : (cellFold lab starts i (p + 2 + 1 - i)).size = P.n := by
    rw [cellFold_size, hH.ssz]
  have hw1 := w1_step hH.w1 hsz hlj i
  rw [show p + 2 + 1 = p + 3 by omega, ← fold_snoc lab starts i (p + 3) (by have := hH.ip; omega)] at hw1
  have hcf : cellFold lab starts i (p + 3 + 1 - i) =
      (List.range' i (p + 3 + 1 - i)).foldl (fun s x => s.set! lab[x]! i) starts := rfl
  obtain ⟨F2, hF2⟩ := ptn_load hm1 hj
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 12) = 12#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn (p + 3)))) =
      BitVec.ofNat 32 ptn[p + 3]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hj, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  simp only [hpa, hlv]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (ptn[p + 3]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_le32, toInt_ofNat32 hpj, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : ptn[p + 3]! ≤ P.level
  · simp only [hcnd, hle, decide_true, ↓reduceIte]
    have hix := ix_cell hH.ix (show i < p + 3 by have := hH.ip; omega) hj hR.ptnSize
      (fun x h1 h2 => hH.hlt x h1 (by omega)) hle
    sym =>
    kstep 3
    tactic =>
    refine .done _ (Or.inl ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, ?_, by omega, by omega,
      by first | exact hw1 | (rw [hcf]; exact hw1), hix, by rw [cellFold_size, hH.ssz]⟩⟩)
    cnorm [hrcx] <;> first | rfl |
      (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · simp only [hcnd, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine .done _ (Or.inr ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
      by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
      by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hH.rdx, hrcx, hH.ip,
      hp4, fun x h1 h2 => ?_, by first | exact hw1 | (rw [hcf]; exact hw1),
      hH.ix, hH.ssz⟩⟩)
    rcases Nat.lt_or_ge x (p + 3) with h | h
    · exact hH.hlt x h1 (by omega)
    · rw [show x = p + 3 by omega]; omega

set_option maxHeartbeats 4000000 in
/-- 46-51: `i += 4`; `i + 4 ≤ n` back to 29, else `i < n` to 52, else the scan is done (60). -/
theorem sl_tail (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hH : CB t P lab ptn active numcells V q starts i 4 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 29 ∧ i + 4 + 4 ≤ P.n ∧
          CB t P lab ptn active numcells V q starts (i + 4) 0 m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 52 ∧ i + 4 < P.n ∧
          CB t P lab ptn active numcells V q starts (i + 4) 0 m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 60 ∧ S175 t P lab ptn active numcells V q m.data))
      ⟨s, csProg.toExecutable.addrOf 46⟩ := by
  have hC := hH.k.c
  have hn1 := hF.nm.nlt
  have hrdx := hH.rdx
  have hrdi := hH.k.rdi
  have hle := hH.le
  have hi64 : (BitVec.ofNat 64 i).toNat = i := by simp only [BitVec.toNat_ofNat]; omega
  sym =>
  kstep 3
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (i + 4 + 4 ≤ P.n) := by
    rw [← hsf]
    cnorm [hrdx, hrdi, hi64]
    rw [cond_le64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [Int.ofNat_le, decide_eq_decide]
    all_goals omega
  have hB : ∀ (s' : MachineData), s'.regs.rdx.toBitVec = BitVec.ofNat 64 (i + 4) →
      s'.regs.rdi = s.regs.rdi → s'.regs.r11 = s.regs.r11 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.regs.rsi = s.regs.rsi → s'.regs.r12 = s.regs.r12 →
      s'.regs.rsp = s.regs.rsp → s'.df = s.df → s'.dmem = s.dmem → s'.rom = s.rom →
      CB t P lab ptn active numcells V q starts (i + 4) 0 s' := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    exact ⟨⟨⟨⟨⟨e8 ▸ hC.at_.mach.rsp, e9 ▸ hC.at_.mach.df, by
      exact ⟨e11 ▸ hC.at_.mach.rom.1, e10 ▸ hC.at_.mach.rom.2⟩⟩, hC.at_.fr, e10 ▸ hC.at_.mem⟩,
      hC.sv, e3 ▸ hC.r11, e4 ▸ hC.r14, e5 ▸ hC.r15, e6 ▸ hC.rsi, e2 ▸ hC.rdi, hC.s08, hC.s24,
      hC.q, e7 ▸ hC.r12⟩, e2 ▸ hrdi⟩, e1, hle, hH.w1, hH.ix, hH.ssz⟩
  sym =>
  kstep 1
  tactic =>
  by_cases h8 : i + 4 + 4 ≤ P.n
  · simp only [hcnd, h8, decide_true, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, by first | exact h8 | trivial, hB _ (by cnorm [hrdx, hi64] <;> bvn) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · simp only [hcnd, h8, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : (sf2.sf == sf2.of) = decide (P.n ≤ i + 4) := by
      rw [← hsf2]
      cnorm [hrdx, hrdi, hi64]
      rw [cond_ge64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
      simp only [Int.ofNat_le, decide_eq_decide]
      all_goals omega
    sym =>
    kstep 1
    tactic =>
    by_cases hend : P.n ≤ i + 4
    · simp only [hcnd2, hend, decide_true, ↓reduceIte]
      have e : i + 4 = P.n := by omega
      refine .done _ (Or.inr (Or.inr ⟨rfl, s175_of (hC.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (e ▸ hH.w1) (e ▸ hH.ix)⟩))
    · simp only [hcnd2, hend, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inl ⟨rfl, by first | omega | trivial,
        hB _ (by cnorm [hrdx, hi64] <;> bvn) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩))

set_option maxHeartbeats 4000000 in
/-- 52-59 (`.Lcs_s1`): the scalar singleton step at `i < n`: `ptn[i] > level` to 69, else
`CELLSTART[lab[i]] = n`, `i += 1`, `i < n` back to 52, else done (60). -/
theorem ss1 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : CB t P lab ptn active numcells V q starts i 0 s) (hi : i < P.n) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 69 ∧
          ∃ V', NT t P lab ptn active numcells V' q starts i m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 52 ∧ i + 1 < P.n ∧ ∃ V', CB t P lab ptn active
          numcells V' q (starts.set! lab[i]! P.n) (i + 1) 0 m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 60 ∧
          ∃ V', S175 t P lab ptn active numcells V' q m.data))
      ⟨s, csProg.toExecutable.addrOf 52⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hn1 := hF.nm.nlt
  have hli := hR.labSmall i hi
  have hpi := hR.ptnSmall i hi
  have hrdx := hH.rdx
  have hrdi := hH.k.rdi
  have hi64 : (BitVec.ofNat 64 i).toNat = i := by simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨F1, hF1⟩ := lab_load hm hi
  obtain ⟨F2, hF2⟩ := ptn_load hm hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrdx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn i))) = BitVec.ofNat 32 ptn[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn i hi, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab i)))) =
      BitVec.ofNat 64 lab[i]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab i hi, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  simp only [hpa, hlv, hla]
  have hlev := hF.levlt
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (!sf.zf && (sf.sf == sf.of)) = decide (P.level < ptn[i]!) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_g32, toInt_ofNat32 hpi, toInt_ofNat32 hlev]
    simp only [Int.ofNat_lt]
  sym =>
  kstep 1
  tactic =>
  by_cases hgt : P.level < ptn[i]!
  · simp only [hcnd, hgt, decide_true, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, V, ⟨⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩, hC.at_.fr, hm⟩,
      hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q, hC.r12⟩, hrdi⟩,
      hrdx, by omega, hH.w1, hH.ix, hH.ssz⟩, rfl, hi, hgt⟩⟩)
  · simp only [hcnd, hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : ptn[i]! ≤ P.level := by omega
    have hl1 : lab[i]! < P.c1 := by have := hF.c1; omega
    obtain ⟨F3, hF3⟩ := w1_load hm hl1
    have hab := hC.at_.mach.rom.2
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF3 ?_
      kaddr
      simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
      (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
    clear hX
    have hdi : (BitVec.ofNat 32 s.regs.rdi.toNat).toInt = (P.n : Int) := by
      show (BitVec.ofNat 32 s.regs.rdi.toBitVec.toNat).toInt = _
      rw [BitVec.ofNat_toNat, hC.rdi, toInt_ofNat32 (by omega)]
    rw [hdi] at hm1
    have hw1 := w1_step hH.w1 hH.ssz hli P.n
    have hix := ix_single hH.ix hi hR.ptnSize hle
    sym =>
    kstep 2
    tactic =>
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : (sf2.sf != sf2.of) = decide (i + 1 < P.n) := by
      rw [← hsf2]
      cnorm [hrdx, hrdi, hi64]
      rw [cond_l64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
      simp only [Int.ofNat_lt, decide_eq_decide]
      all_goals omega
    sym =>
    kstep 1
    tactic =>
    by_cases hend : i + 1 < P.n
    · simp only [hcnd2, hend, decide_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inl ⟨rfl, by first | exact hend | trivial, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1,
        hab1⟩, by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi,
        hC.rdi, by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hrdi⟩, by cnorm [hrdx, hi64] <;> bvn,
        by omega, hw1, hix, by simp [hH.ssz]⟩⟩))
    · simp only [hcnd2, hend, decide_false, Bool.false_eq_true, ↓reduceIte]
      have e : i + 1 = P.n := by omega
      refine .done _ (Or.inr (Or.inr ⟨rfl, _, s175_of ⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1,
        hab1⟩, by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi,
        hC.rdi, by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩ (e ▸ hw1) (e ▸ hix)⟩))

set_option maxHeartbeats 4000000 in
/-- 69-71 (`.Lcs_nt`): `CELLSTART[lab[j]] = j`, `rcx = j`, to 72. -/
theorem snt (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (j : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : NT t P lab ptn active numcells V q starts j s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => m.pc = csProg.toExecutable.addrOf 72 ∧
        ∃ V', PH t P lab ptn active numcells V' q starts j j m.data)
      ⟨s, csProg.toExecutable.addrOf 69⟩ := by
  have hC := hH.b.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hj := hH.lt
  have hlj := hR.labSmall j hj
  have hl1 : lab[j]! < P.c1 := by have := hF.c1; omega
  have hrdx := hH.b.rdx
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, hH.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, hH.rax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (j : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hrdx]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    rw [toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  have hw1 := w1_step hH.b.w1 hH.b.ssz hlj j
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
    by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
    by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.b.k.rdi⟩, hrdx, hrdx,
    Nat.le_refl _, hj, hH.pj, fun x h1 h2 => absurd h2 (by omega), ?_, hH.b.ix, hH.b.ssz⟩⟩
  rw [show j + 1 - j = 1 by omega]
  exact hw1

set_option maxHeartbeats 4000000 in
/-- 72-77, 94-98 (`.Lcs_p`): `ptn[p] ≤ level` ends the cell at `p` (105); else `p + 4 ≥ n`:
the scalar step (`p + 1` in the cell, `CELLSTART[lab[p + 1]] = i`, back to 72); else the cell
lanes (78). -/
theorem sph (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : PH t P lab ptn active numcells V q starts i p s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 105 ∧ ∃ V', PE t P lab ptn active numcells V' q
          (cellFold lab starts i (p + 1 - i)) (p + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 72 ∧
          ∃ V', PH t P lab ptn active numcells V' q starts i (p + 1) m.data) ∨
        (m.pc = csProg.toExecutable.addrOf 78 ∧
          ∃ V', PG t P lab ptn active numcells V' q starts i p 0 m.data))
      ⟨s, csProg.toExecutable.addrOf 72⟩ := by
  have hC := hH.k.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlev := hF.levlt
  have hpn := hH.pn
  have hip := hH.ip
  have hpp := hR.ptnSmall p hpn
  have hrcx := hH.rcx
  have hrdi := hH.k.rdi
  obtain ⟨F2, hF2⟩ := ptn_load hm hpn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF2 ?_
    kaddr
    simp only [cellAddr, hC.r14, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn p))) = BitVec.ofNat 32 ptn[p]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.ptn _ hpn, BitVec.ofInt_natCast]
  have hlv : BitVec.ofNat 32 s.regs.r15.toNat = BitVec.ofNat 32 P.level := by
    show BitVec.ofNat 32 s.regs.r15.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat, hC.r15]
  simp only [hpa, hlv]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) = decide (ptn[p]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only
    rw [cond_le32, toInt_ofNat32 hpp, toInt_ofNat32 hlev]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  by_cases hle : ptn[p]! ≤ P.level
  · simp only [hcnd, hle, decide_true, ↓reduceIte]
    have hip' : i < p := by
      rcases Nat.lt_or_ge i p with h | h
      · exact h
      · have := hH.pi; rw [show i = p by omega] at this; omega
    have hix := ix_cell hH.ix hip' hpn hR.ptnSize hH.hlt hle
    refine .done _ (Or.inl ⟨rfl, V, ⟨hH.k.c.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, hH.k.rdi⟩, by rw [hrcx]; rfl, by omega, by omega, hH.w1, hix,
      by rw [cellFold_size, hH.ssz]⟩)
  · simp only [hcnd, hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hgt : P.level < ptn[p]! := by omega
    have hp1 : p + 1 < P.n := by
      rcases Nat.lt_or_ge (p + 1) P.n with h | h
      · exact h
      · have := hR.ptnLast; rw [show P.n - 1 = p by omega] at this; omega
    sym =>
    kstep 2
    tactic =>
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : (sf2.sf == sf2.of) = decide (P.n ≤ p + 4) := by
      rw [← hsf2]
      cnorm [hrcx, hrdi]
      rw [cond_ge64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
      simp only [Int.ofNat_le]
    sym =>
    kstep 1
    tactic =>
    by_cases h4 : P.n ≤ p + 4
    · simp only [hcnd2, h4, decide_true, ↓reduceIte]
      have hlj := hR.labSmall _ hp1
      have hl1 : lab[p + 1]! < P.c1 := by have := hF.c1; omega
      obtain ⟨F1, hF1⟩ := lab_load hm hp1
      obtain ⟨F3, hF3⟩ := w1_load hm hl1
      have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (p + 1))))) =
          BitVec.ofNat 64 lab[p + 1]! := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hp1, BitVec.ofInt_natCast]
        exact Track4.signExtend_ofNat32' (by omega)
      sym =>
      kstep 2
      case h_mem => tactic =>
        refine at_eq hF1 ?_
        kaddr
        cnorm [cellAddr, hC.r11, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        bv_omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
      simp only [hla]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq hF3 ?_
        kaddr
        simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        bv_omega
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 4 _ = dm1
      obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
        (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
      clear hX
      have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
        show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
        rw [BitVec.ofNat_toNat, hH.rdx]
        rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
        rw [toInt_ofNat32 (by omega)]
      rw [hdi] at hm1
      have hsz : (cellFold lab starts i (p + 1 - i)).size = P.n := by
        rw [cellFold_size, hH.ssz]
      have hw1 := w1_step hH.w1 hsz hlj i
      rw [← fold_snoc lab starts i (p + 1) (by omega)] at hw1
      sym =>
      kstep 1
      tactic =>
      refine .done _ (Or.inr (Or.inl ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
        by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
        by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hrdi⟩, hH.rdx, by cnorm [hrcx] <;> bvn,
        by omega, hp1, hH.pi, fun x h1 h2 => ?_, hw1, hH.ix, hH.ssz⟩⟩))
      rcases Nat.lt_or_ge x p with h | h
      · exact hH.hlt x h1 h
      · rw [show x = p by omega]; exact hgt
    · simp only [hcnd2, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine .done _ (Or.inr (Or.inr ⟨rfl, V, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩,
        hC.at_.fr, hm⟩, hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q,
        hC.r12⟩, hrdi⟩, hH.rdx, hrcx, hip, by omega, fun x h1 h2 => ?_, hH.w1, hH.ix, hH.ssz⟩⟩))
      rcases Nat.lt_or_ge x p with h | h
      · exact hH.hlt x h1 h
      · rw [show x = p by omega]; exact hgt

set_option maxHeartbeats 4000000 in
/-- 90-93: the last cell lane: `CELLSTART[lab[p + 4]] = i`, `p += 4`, back to 72. -/
theorem pl3 (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (i p : Nat) (s : MachineData)
    (hF : Fixed t P) (hR : RefinePre P.n P.M P.level lab ptn numcells)
    (hH : PG t P lab ptn active numcells V q starts i p 3 s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => m.pc = csProg.toExecutable.addrOf 72 ∧
          ∃ V', PH t P lab ptn active numcells V' q starts i (p + 4) m.data)
      ⟨s, csProg.toExecutable.addrOf 90⟩ := by
  have hC := hH.k.c
  have hip0 := hH.ip
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hp4 := hH.p4
  have hj : p + 4 < P.n := hp4
  have hlj := hR.labSmall _ hj
  have hl1 : lab[p + 4]! < P.c1 := by have := hF.c1; omega
  have hrcx := hH.rcx
  obtain ⟨F1, hF1⟩ := lab_load hm hj
  obtain ⟨F3, hF3⟩ := w1_load hm hl1
  have hla : BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab (p + 4))))) =
      BitVec.ofNat 64 lab[p + 4]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.sv.lab _ hj, BitVec.ofInt_natCast]
    exact Track4.signExtend_ofNat32' (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    kaddr
    simp only [cellAddr, hC.r11, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl,
      show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [hla]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF3 ?_
    kaddr
    simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bw1_st hm hab hl1 hX
    (by kaddr; simp only [cellAddr, hC.rsi, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega)
  clear hX
  have hdi : (BitVec.ofNat 32 s.regs.rdx.toNat).toInt = (i : Int) := by
    show (BitVec.ofNat 32 s.regs.rdx.toBitVec.toNat).toInt = _
    rw [BitVec.ofNat_toNat, hH.rdx]
    rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega]
    rw [toInt_ofNat32 (by omega)]
  rw [hdi] at hm1
  have hsz : (cellFold lab starts i (p + 3 + 1 - i)).size = P.n := by
    rw [cellFold_size, hH.ssz]
  have hw1 := w1_step hH.w1 hsz hlj i
  rw [show p + 3 + 1 = p + 4 by omega, ← fold_snoc lab starts i (p + 4) (by have := hH.ip; omega)] at hw1
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, _, ⟨⟨⟨⟨⟨hrsp, hC.at_.mach.df, hC.at_.mach.rom.1, hab1⟩,
    by exact hC.at_.fr, hm1⟩, by exact hC.sv.setw1 _, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi,
    by exact hC.s08, by exact hC.s24, by exact hC.q, hC.r12⟩, hH.k.rdi⟩, hH.rdx, ?_, by have := hH.ip; omega,
    hj, hH.hlt i (Nat.le_refl _) (by have := hH.ip; omega), fun x h1 h2 => hH.hlt x h1 (by omega),
    hw1, hH.ix, hH.ssz⟩⟩
  cnorm [hrcx] <;> bvn

set_option maxHeartbeats 4000000 in
/-- 109 alone: `ecx = edi` (`rcx` is not constrained after it; the continuation takes any value,
so the kernel never sees the `mov` value in the final state; see `ce_61`). -/
theorem ce_109 {Q : MachineState → Prop} (s : MachineData)
    (hK : ∀ c : UInt64, Eventually (step1 csProg.toExecutable) Q
        ⟨{ s with regs := { s.regs with rcx := c } }, csProg.toExecutable.addrOf 110⟩) :
    Eventually (step1 csProg.toExecutable) Q ⟨s, csProg.toExecutable.addrOf 109⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact hK _

set_option maxHeartbeats 4000000 in
/-- 105-110 (`.Lcs_pe`): `j < n` back to `.Lcs_top` (25), else `ecx = n`, `jmp 0x40ad0b`. -/
theorem spe (t : MachineData) (P : RP) (lab ptn : Array Nat) (active : VSet P.n)
    (numcells : Nat) (V : BV) (q starts : Array Nat) (j : Nat) (s : MachineData)
    (hF : Fixed t P) (hH : PE t P lab ptn active numcells V q starts j s) :
    Eventually (step1 csProg.toExecutable)
      (fun m => (m.pc = csProg.toExecutable.addrOf 25 ∧ j < P.n ∧
          CB t P lab ptn active numcells V q starts j 0 m.data) ∨
        CsT t P lab ptn active numcells q (fun j => csProg.toExecutable.addrOf j) m)
      ⟨s, csProg.toExecutable.addrOf 105⟩ := by
  have hC := hH.k.c
  have hn1 := hF.nm.nlt
  have hrcx := hH.rcx
  have hrdi := hH.k.rdi
  have hj0 := hH.j0
  have hjn := hH.jn
  sym =>
  kstep 2
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : (sf.sf != sf.of) = decide (j < P.n) := by
    rw [← hsf]
    cnorm [hrcx, hrdi]
    rw [cond_l64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [Int.ofNat_lt, Nat.sub_add_cancel hj0]
  sym =>
  kstep 1
  tactic =>
  by_cases hend : j < P.n
  · simp only [hcnd, hend, decide_true, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, by first | exact hend | trivial, ⟨⟨⟨⟨⟨hC.at_.mach.rsp, hC.at_.mach.df, hC.at_.mach.rom.1, hC.at_.mach.rom.2⟩,
      hC.at_.fr, hC.at_.mem⟩, hC.sv, hC.r11, hC.r14, hC.r15, hC.rsi, hC.rdi, hC.s08, hC.s24, hC.q,
      hC.r12⟩, hrdi⟩, by cnorm [hrcx] <;> bvn, by omega, hH.w1, hH.ix,
      hH.ssz⟩⟩)
  · simp only [hcnd, hend, decide_false, Bool.false_eq_true, ↓reduceIte]
    have e : j = P.n := by omega
    refine ce_109 _ fun c => ?_
    sym =>
    kstep 1
    tactic =>
    refine .done _ (Or.inr ⟨Or.inr rfl, V,
      s175_of (hC.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (e ▸ hH.w1) (e ▸ hH.ix)⟩)
