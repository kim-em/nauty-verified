import Track4.Sp.Fn.RefineSg.TrivLRJ

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: `v2` queued (961-971)
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **961-971**: `v2` queued. -/
theorem tl_961 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hU : TLU t P L q w first v2 V s) (hv2 : v2 < P.n) (hq : w.queue.size < P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (w.push v2) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 961⟩ := by
  have hm := hU.mem
  have hab := hU.mach.rom.2
  have hrsp := hU.mach.rsp
  have hn1 := hF.nm.nlt
  have hiM : v2 / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : w.queue.size < P.c2 := by have := hF.c2; omega
  have hdx := hU.rdx
  obtain ⟨Fp, hFp⟩ := pk_pact_load hm
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
    ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  sym =>
  kstep 1
  kstep 1
  tactic =>
  try (rename_i cnt; have hcnt : cnt = 6 := rfl; clear_value cnt; subst hcnt)
  try simp only [Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrcx : s1.regs.rcx.toBitVec = BitVec.ofNat 64 (v2 / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [pk_lo32, hdx,
      pk_sar6 (show v2 < 2147483648 by omega), ofNat_toNat_bv, pk_sw32, Nat.shiftRight_zero,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.RefineP.pk_sw3264,
      pk_sext (show v2 / 64 < 2147483648 by omega), BitVec.ofInt_toInt]
  have hrsi : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (v2 % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264]
    exact tl_and63 v2 _ hdx
  have hrbx : s1.regs.rbx.toBitVec = P.pact := by subst hs1; rfl
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g1 : s1.dmem = s.dmem ∧ s1.regs.rax = s.regs.rax ∧ s1.regs.rdx = s.regs.rdx := by
    subst hs1; exact ⟨rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3⟩ := g1
  rw [← g1] at hm hab
  refine tl_rom968 _ (v2 % 64) (Nat.mod_lt _ (by decide))
    (by rw [e1.rom]; exact hU.mach.rom.1) hab hrsi ?_
  obtain ⟨Fa, ha⟩ : ∃ F, s1.dmem =⋆ Eq ((Int.toBytes 8 (Track4.words V.aw (v2 / 64))).At
      (cellAddr 8 P.pact (v2 / 64))) ⋆ F := aw_load hm hiM
  have hAa : s1.regs.rbx.toBitVec + BitVec.ofInt 64 (s1.regs.rcx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (v2 / 64) := by
    rw [hrbx, hrcx, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrbx, hrcx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  try intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hrbx, hrcx, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (v2 / 64)))) |||
      bitAt (v2 % 64)) = V.aw (v2 / 64) ||| bitAt (v2 % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm2 := aw_store hm hiM (V.aw (v2 / 64) ||| bitAt (v2 % 64))
  have hab2 := hab.store ha (Int.toBytes_length _ _) (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (v2 / 64)) 8
    (V.aw (v2 / 64) ||| bitAt (v2 % 64)).toInt = dm2 at hm2 hab2 ⊢
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [g2, hU.rax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 w.queue.size) 4 (v2 : Int) := by
    rw [← hX]; exact tl_st_eq (by kaddr; simp only [g2, hU.rax])
      (tc_st32 _ _ (by rw [g3]; exact hdx) (by omega))
  clear hX
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hX'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have e3 : TLS s3 s1 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k3 : s3.dmem = dm3 := by subst hs3; rfl
  clear hs3
  rw [← k3] at hm3 hab3
  have hH := hU.fin hv2 hm3 hab3 (e3.tr e1)
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hH⟩

end

end Track4.Sp.Fn.RefineSg
