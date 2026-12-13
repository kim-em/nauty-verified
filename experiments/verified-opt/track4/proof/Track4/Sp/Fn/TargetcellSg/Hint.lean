import Track4.Sp.Fn.TargetcellSg.Front

/-!
# `targetcell_sg`: the hint test (chunk 52 indices 10–17 and `L409688`, 45–53)

Port of the dense `Fn/Targetcell.lean` `at49`/`at18`/`front_spec`. Registers: hint `eax`,
`n` `ebx`, `ptn` `r12`, `level` `edx`, `rsi = 4 * hint`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc NausparseAt HeapS targetcellSgD)
open Track4.Targetcell (sep_at_eq' slots_regs)

section Hint
attribute [local instance] chunk052_layout

theorem targs_nS {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) :
    TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R =
      ArgInt (r + 24) n ⋆ (ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆
        (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt snSz sn ⋆
          (HeapS ⋆ R)))))) := by
  unfold TArgsS; ac_rfl

theorem targs_hS {n : Nat} (r : BitVec 64) (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
    (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int) (M : Nat)
    (snSz sn : Int) (R : Mem 64 → Prop) :
    TArgsS r G sg L lab ptn labv ptnv level hint M snSz sn R =
      ArgInt (r + 8) hint ⋆ (ArgInt (r + 16) M ⋆ (ArgInt (r + 24) n ⋆
        (SgAt sg L G ⋆ (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt snSz sn ⋆
          (HeapS ⋆ R)))))) := rfl

theorem msb_ofInt32_neg' {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 0) :
    (BitVec.ofInt 32 x).msb = true := by
  rw [BitVec.msb_eq_toInt, BitVec.toInt_ofInt]
  simp only [decide_eq_true_eq]
  rw [Int.bmod_def]; split <;> omega

/-- `Wrap` hides a continuation from `kstep`. -/
structure Wrap (P : Prop) : Prop where
  out : P

set_option maxHeartbeats 400000 in
theorem nop52 (s : MachineData) (Q : MachineState → Prop)
    (hk : Eventually (step1 chunk052.toExecutable) Q ⟨s, A 53⟩) :
    Eventually (step1 chunk052.toExecutable) Q ⟨s, A 52⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  exact hk'.out

set_option maxHeartbeats 4000000 in
/-- `jle L409675` at index 49: the hint `h > 0` starts a cell iff `ptn[h-1] ≤ level`. -/
theorem at49 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (h M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel h)
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hhn : h < n) (h0 : h ≠ 0)
    (hgt : level < ptnv[h]!)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hcond : ((s.status.sf != s.status.of) || s.status.zf) = decide (ptnv[h - 1]! ≤ level)) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs) ⟨s, A 49⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  sym => kstep 1; tactic =>
  simp only [hcond]
  by_cases hle : ptnv[h - 1]! ≤ level
  · simp only [hle, decide_true, ite_True'']
    sym => kstep 0; tactic =>
    refine eventually_weaken _ _ _ _ ?_ (exitv_spec t ra _ bs vs hf.bsLen hf.saved _
      hf.rsp hf.df hf.mem)
    rintro st ⟨hpc, hret, hrax'⟩
    refine .inl ⟨hpc, hret, ?_⟩
    rw [hrax', targetcell_hint (.ofGraph G) labv ptnv level tcLevel _ ⟨by simp, by simpa using hgt,
      Or.inr (by simpa using hle)⟩]
    simpa using hrax
  · simp only [hle, decide_false, Bool.false_eq_true, ite_False'']
    have hh : ¬ HintOK ptnv level (h : Int) := by
      rintro ⟨-, -, h1 | h1⟩
      · simp at h1; omega
      · simp at h1; omega
    sym => kstep 0; tactic =>
    sym => kstep 1; tactic =>
    rename_i vc _
    have hvc : vc = BitVec.ofNat 32 level - BitVec.ofNat 32 tcLevel := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat', hf.rdx,
        hf.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    clear_value vc; subst hvc
    sym => kstep 1; tactic =>
    simp only [ofNat32_toNat', hf.rdx, hf.r8]
    rw [cond_g32]
    simp only [toInt_ofNat32 hlv, toInt_ofNat32 htc, Int.ofNat_lt]
    by_cases hl : tcLevel < level
    · simp only [hl, decide_true, ite_True'']
      sym => kstep 0; tactic =>
      exact eventually_weaken _ _ _ _ (fun _ h => .inl h) (scan_start t ra G sg L lab ptn labv
        ptnv level tcLevel h M snSz sn R bs vs _ hb ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem,
        hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩ hrbx hh hl)
    · simp only [hl, decide_false, ite_False'']
      sym => kstep 0; tactic =>
      exact nop52 _ _ <| .done _ (.inr ⟨rfl, ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem,
        hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩, hrbx, targetcell_best (.ofGraph G) labv ptnv
        level tcLevel _ hh (by omega)⟩)

set_option maxHeartbeats 4000000 in
/-- `jg L409688` at index 17, the hint `h` in range. -/
theorem at17 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat)
    (h M : Nat) (snSz sn : Int) (R : Mem 64 → Prop) (bs : List UInt8)
    (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel h)
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n) (hhn : h < n)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 h)
    (hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (4 * h))
    (hcond : (!s.status.zf && (s.status.sf == s.status.of)) = decide (level < ptnv[h]!)) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs) ⟨s, A 17⟩ := by
  sym => kstep 1; tactic =>
  simp only [hcond]
  by_cases hgt : level < ptnv[h]!
  · simp only [hgt, decide_true, ite_True'']
    have hnl := hb.nlt
    have hlv := hb.levlt
    have hpo := hf.partOk
    sym => kstep 0; tactic =>
    sym => kstep 2; tactic =>
    rename_i vt _
    have hvt : vt = BitVec.ofNat 32 h := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.and_self, BitVec.setWidth_eq, hrax]
    clear_value vt; subst hvt
    have hz : (BitVec.ofNat 32 h == BitVec.zero 32) = decide (h = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, BitVec.zero_eq]
      constructor <;> intro e <;> bv_omega
    simp only [hz]
    by_cases h0 : h = 0
    · subst h0
      simp only [decide_true]
      sym => kstep 1; tactic =>
      simp only [ite_True'']
      sym => kstep 0; tactic =>
      refine eventually_weaken _ _ _ _ ?_ (exit0_spec t ra _ bs vs hf.bsLen hf.saved _ hf.rsp hf.df
        hf.mem)
      rintro st ⟨hpc, hret, hrax'⟩
      refine .inl ⟨hpc, hret, ?_⟩
      rw [hrax', targetcell_hint (.ofGraph G) labv ptnv level tcLevel _ ⟨by simp,
        by simpa using hgt, Or.inl rfl⟩]
      rfl
    · simp only [h0, decide_false]
      sym => kstep 1; tactic =>
      simp only [ite_False'']
      obtain ⟨Fq, hq⟩ := ptn_load hf.mem (i := h - 1) (by omega)
      have hpc := hpo.ptnSmall (h - 1) (by omega)
      have hval : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt ptnv (h - 1)))) =
          BitVec.ofNat 32 ptnv[h - 1]! := by
        rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
      have hbpl : (Int.toBytes 4 (arrInt ptnv (h - 1))).length = 4 := Int.toBytes_length _ _
      generalize Int.toBytes 4 (arrInt ptnv (h - 1)) = bp at hq hval hbpl
      generalize hpvd : ptnv[h - 1]! = pv at hval hpc
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine sep_at_eq' hq ?_
        kaddr
        rw [hf.r12, hrsi]
        simp only [cellAddr, show (-4 : Int64).toInt = -4 by decide]
        rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl,
          show BitVec.ofInt 64 (-4) = -4#64 from rfl, BitVec.mul_one,
          show 4 * h = 4 * (h - 1) + 4 by omega, BitVec.ofNat_add]
        bv_omega
      case h_len => exact hbpl
      kstep 0
      tactic =>
      rename_i vm sm
      have hvm : vm = BitVec.ofNat 32 pv - BitVec.ofNat 32 level := by
        simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat', hf.rdx,
          hval]
      clear_value vm; subst hvm
      refine at49 t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs _ hb
        ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem, hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩
        hrbx hhn h0 hgt hrax ?_
      simp (config := { zetaDelta := true }) only [ofNat32_toNat', hf.rdx, hval]
      rw [cond_le32, toInt_ofNat32 hpc, toInt_ofNat32 hlv, ← hpvd]
      simp only [Int.ofNat_le]
  · simp only [hgt, decide_false, ite_False'']
    sym => kstep 0; tactic =>
    exact from18 t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs _ hb hf hrbx
      (fun hk => hgt hk.2.1)

set_option maxHeartbeats 4000000 in
/-- From after the pushes (index 10): the hint tests. -/
theorem front_spec {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (hint : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (bs : List UInt8) (vs : Nat → Int) (s : MachineData) (hb : TBounds n M level tcLevel hint)
    (hf : FAt t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs s) :
    Eventually (step1 chunk052.toExecutable)
      (FrontPost t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs)
      ⟨s, A 10⟩ := by
  have hlv := hb.levlt
  have htc := hb.tclt
  have hpo := hf.partOk
  have hm1 := hf.mem
  rw [TFr.pull (targs_hS ..)] at hm1
  obtain ⟨bh, Fh, hbh, hbvh, hmh⟩ := StackInt.load hm1
  have hm2 := hf.mem
  rw [TFr.pull (targs_nS ..)] at hm2
  obtain ⟨bn, Fnn, hbn, hbvn, hmn⟩ := StackInt.load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hmh ?_
    kaddr; rw [hf.rsp, show (128 : Int64).toInt = 128 by decide]; bv_omega
  case h_len => exact hbh
  kstep 0
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hmn ?_
    kaddr; rw [hf.rsp, show (144 : Int64).toInt = 144 by decide]; bv_omega
  case h_len => exact hbn
  kstep 0
  tactic =>
  simp only [hbvh, hbvn]
  have hrbx : (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))).setWidth 32 = BitVec.ofNat 32 n := by
    rw [setWidth_setWidth32, BitVec.ofInt_natCast]
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofInt 32 hint := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      setWidth_setWidth32, BitVec.and_self, BitVec.setWidth_eq]
  clear_value vt; subst hvt
  by_cases hneg : hint < 0
  · rw [msb_ofInt32_neg' hb.hintge hneg]
    sym => kstep 1; tactic =>
    simp only [ite_True'']
    sym => kstep 0; tactic =>
    exact from18 t ra G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R bs vs _ hb
      ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem, hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩
      hrbx (fun h => by have := h.1; omega)
  · obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ hint)
    have hhn : h < n := by have := hb.hintlt; omega
    have hnl := hb.nlt
    rw [BitVec.ofInt_natCast]
    have hms : (BitVec.ofNat 32 h).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp only [BitVec.toNat_ofNat]; omega
    rw [hms]
    obtain ⟨Fp, hp⟩ := ptn_load hf.mem hhn
    have hpc := hpo.ptnSmall h hhn
    have hval : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt ptnv h))) =
        BitVec.ofNat 32 ptnv[h]! := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast]
    have hbpl : (Int.toBytes 4 (arrInt ptnv h)).length = 4 := Int.toBytes_length _ _
    generalize Int.toBytes 4 (arrInt ptnv h) = bp at hp hval hbpl
    generalize hpvd : ptnv[h]! = pv at hval hpc
    sym => kstep 1; tactic =>
    simp only [ite_False'']
    sym =>
    kstep 3
    case h_mem => tactic =>
      refine sep_at_eq' hp ?_
      kaddr
      rw [hf.r12]
      simp only [cellAddr, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
        Track4.Fn.signExtend_ofNat32 (show h < 2 ^ 31 by omega)]
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      bv_omega
    case h_len => exact hbpl
    kstep 0
    tactic =>
    rename_i vm sm
    have hvm : vm = BitVec.ofNat 32 pv - BitVec.ofNat 32 level := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat32_toNat', hf.rdx,
        hval]
    clear_value vm; subst hvm
    simp only [address_size, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
      ofInt_disp_zero, BitVec.add_zero]
    have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 (BitVec.setWidth 64 (BitVec.ofNat 32 h)).toNat) =
        BitVec.ofNat 64 h := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show h < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega),
        Track4.Fn.signExtend_ofNat32 (show h < 2 ^ 31 by omega)]
    have hrc : 0#64 + BitVec.ofNat 64 h * BitVec.ofInt 64 ((4 : Nat) : Int) =
        BitVec.ofNat 64 (4 * h) := by
      rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]; bv_omega
    rw [hsx, hrc]
    refine at17 t ra G sg L lab ptn labv ptnv level tcLevel h M snSz sn R bs vs _ hb
      ⟨hf.rsp, hf.df, hf.bsLen, hf.saved, hf.mem, hf.rdi, hf.r13, hf.r12, hf.rdx, hf.r8⟩
      hrbx hhn (setWidth_setWidth32 _) rfl ?_
    simp (config := { zetaDelta := true }) only [ofNat32_toNat', hf.rdx, hval]
    rw [cond_g32, toInt_ofNat32 hpc, toInt_ofNat32 hlv, ← hpvd]
    simp only [Int.ofNat_lt]

end Hint

end Track4.Sp.Fn.TargetcellSg
