import Track4.Sp.Fn.RefineSg.TrivLRI

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the pushes (950-953, 961-971)

`tl_950`: `first` queued. `tl_961`: `v2` queued. Both to 954 (`TLH` of `w.push x`).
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

theorem tl_st_eq {m : Mem 64} {a a' : BitVec 64} {k : Nat} {v v' : Int} (ha : a = a') (hv : v = v') :
    m.storeInt a k v = m.storeInt a' k v' := by subst ha hv; rfl

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **950-953**: `first` queued. -/
theorem tl_950 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hU : TLU t P L q w first v2 V s) (hfn : first < P.n) (hq : w.queue.size < P.n)
    (hsi : s.regs.rsi.toBitVec = cellAddr 8 P.pact (first / 64))
    (hcx : s.regs.rcx.toBitVec = V.aw (first / 64))
    (hdi : s.regs.rdi.toBitVec = bitAt (first % 64)) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (w.push first) V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 950⟩ := by
  have hm := hU.mem
  have hab := hU.mach.rom.2
  have hn1 := hF.nm.nlt
  have hiM : first / 64 < P.M := by have := hF.nm.nM; omega
  have hqc : w.queue.size < P.c2 := by have := hF.c2; omega
  have hbx32 : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 first := by
    rw [hU.rbx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hcx1 : s1.regs.rcx.toBitVec = V.aw (first / 64) ||| bitAt (first % 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, hcx, hdi]
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g1 : s1.dmem = s.dmem ∧ s1.regs.rsi = s.regs.rsi ∧ s1.regs.rax = s.regs.rax ∧
      s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3, g4⟩ := g1
  rw [← g1] at hm hab
  obtain ⟨Fa, ha⟩ := aw_load hm hiM
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    simp only [g2, hsi]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  have hX' : dm2 = Mem.storeInt s1.dmem (cellAddr 8 P.pact (first / 64)) 8
      (V.aw (first / 64) ||| bitAt (first % 64)).toInt := by
    rw [← hX]; exact tl_st_eq (by kaddr; simp only [g2, hsi]) (by rw [hcx1])
  clear hX
  have hm2 := aw_store hm hiM (V.aw (first / 64) ||| bitAt (first % 64))
  have hab2 := hab.store ha (Int.toBytes_length _ _) (V.aw (first / 64) ||| bitAt (first % 64)).toInt
  rw [← hX'] at hm2 hab2
  clear hX'
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm2 hqc).choose_spec ?_
    kaddr
    simp only [g3, hU.rax]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  have hX' : dm3 = Mem.storeInt dm2 (cellAddr 4 P.p2 w.queue.size) 4 (first : Int) := by
    rw [← hX]; exact tl_st_eq (by kaddr; simp only [g3, hU.rax])
      (tc_st32 _ _ (by rw [g4]; exact hbx32) (by omega))
  clear hX
  obtain ⟨hm3, hab3⟩ := bw2_st hm2 hab2 hqc hX'.symm rfl
  refine pk_ckpt fun s3 hs3 => ?_
  have e3 : TLS s3 s1 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k3 : s3.dmem = dm3 := by subst hs3; rfl
  clear hs3
  rw [← k3] at hm3 hab3
  have hH := hU.fin hfn hm3 hab3 (e3.tr e1)
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, _, hH⟩

end

end Track4.Sp.Fn.RefineSg
