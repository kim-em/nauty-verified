import Track4.Sp.Fn.RefineSg.TrivLRF

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: `ptn` and the code (922-931)

`tl_922`: `ptn[v2 - 1] := level`, slot `0x08 := MASH(code, v2)`, `ecx = v2 - first`,
`rsi = ACTIVE`.
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_rep_ptn {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) {k : Nat} (hk : k < P.n)
    (hsz : s.ptn.size = P.n) (hlv : P.level < 2147483648) (ce : Array Nat) :
    Rep P { V with ptn := upd V.ptn k (P.level : Int) }
      { s with ptn := s.ptn.set! k P.level, cellend := ce } := by
  have hlev := h.ptnSmall
  refine ⟨h.lab, fun y hy => ?_, h.nc, h.act, h.starts, h.queue, h.nactive,
    ⟨h.marks.st1, h.marks.st2, h.marks.mk1, h.marks.mk2, h.marks.hits⟩, fun y hy => ?_⟩
  · show upd V.ptn k (P.level : Int) y = ((s.ptn.set! k P.level)[y]! : Int)
    by_cases e : y = k
    · subst e; rw [upd, if_pos rfl, Array.getElem!_set!_self _ _ _ (by omega)]
    · rw [upd, if_neg e, Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact h.ptn y hy
  · show (s.ptn.set! k P.level)[y]! < 2147483648
    by_cases e : y = k
    · subst e; rw [Array.getElem!_set!_self _ _ _ (by omega)]
      exact hlv
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm e)]; exact hlev y hy

theorem tl_rep_hash {P : RP} {V : BV} {s : RefineSt P.n} (h : Rep P V s) (v : Nat) :
    Rep P V (s.hash v) :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.nactive, h.marks, h.ptnSmall⟩

/-- The model after `ptn` and the code. -/
abbrev tlw5 {n : Nat} (level first v2 h : Nat) (w : RefineSt n) : RefineSt n :=
  ({ w with ptn := w.ptn.set! (v2 - 1) level
            cellend := (w.cellend.set! first (v2 - 1)).set! v2 (v2 + h - 1) } : RefineSt n).hash v2

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **922-931**. -/
theorem tl_922 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (w : RefineSt P.n)
    (first v2 h : Nat) (V : BV) (s : MachineData) (hF : Fixed t P)
    (hS : TLQ t P L q w first v2 h V s) (hfv : first < v2) (hvn : v2 < P.n)
    (hps : w.ptn.size = P.n) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf 932 ∧ ∃ V',
        TLQ t P L q (tlw5 P.level first v2 h w) first v2 h V' m.data ∧
        m.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) ∧
        m.data.regs.rsi.toBitVec = P.p2)
      ⟨s, refineSgProg.toExecutable.addrOf 922⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hlc := hS.lc
  have e08 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s08.width (V.fr .s08))) =
      BitVec.ofNat 64 w.longcode := by
    rw [show RSF.s08.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hS.s08
  have e48 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s48.width (V.fr .s48))) = P.p2 := by
    rw [show RSF.s48.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hC.s48
  obtain ⟨Fp, hFp⟩ := ptn_load hm (show v2 - 1 < P.n by omega)
  have hpa : s.regs.r12.toBitVec + s.regs.r10.toBitVec + 18446744073709551612#64 =
      cellAddr 4 P.pp (v2 - 1) := by
    have e4 : 4 * v2 = 4 * (v2 - 1) + 4 := by omega
    rw [hC.regs.ptn, hS.r10, cellAddr, e4, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      show BitVec.ofNat 64 4 + 18446744073709551612#64 = 0#64 from rfl, BitVec.add_zero]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s48).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, e08, e48]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [tl_mul1, show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
    rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
    exact hpa.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_ptn_st hm hab (show v2 - 1 < P.n by omega) hX
    (by kaddr
        simp only [tl_mul1, show BitVec.ofInt 64 (Int64.toInt (-4)) = 18446744073709551612#64 from rfl]
        rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
        exact hpa)
  clear hX
  rw [tc_st32 _ _ hC.regs.level hlv] at hm1
  have e18 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s18.width (V.fr .s18))) =
      BitVec.ofNat 64 v2 := by
    rw [show RSF.s18.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; exact hS.s18
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s18).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash w.longcode v2) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, tb_xor _ hlc,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofNat_toNat_u64, e18]
    rw [te_mash2 w.longcode v2 _ (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)]
    apply BitVec.eq_of_toNat_eq
    have := mash_lt w.longcode v2
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hcx1 : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (v2 - first) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264, hS.rdx, hS.rbx]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  have hsi1 : s1.regs.rsi.toBitVec = P.p2 := by subst hs1; rfl
  have g1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 : s1.dmem = dm1 ∧ s1.regs.rbx = s.regs.rbx ∧ s1.regs.rdx = s.regs.rdx ∧
      s1.regs.r8 = s.regs.r8 ∧ s1.regs.r10 = s.regs.r10 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g2, g3, g4, g5, g6⟩ := g2
  rw [← g2] at hm1 hab1
  rw [← g1.rsp] at hrsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s08).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s08 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  simp only [ofNat_toNat_bv, hax1] at hm2
  refine pk_ckpt fun s2 hs2 => ?_
  have k1 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k2 : s2.dmem = dm2 ∧ s2.regs.rbx = s1.regs.rbx ∧ s2.regs.rdx = s1.regs.rdx ∧
      s2.regs.r8 = s1.regs.r8 ∧ s2.regs.r10 = s1.regs.r10 ∧ s2.regs.rcx = s1.regs.rcx ∧
      s2.regs.rsi = s1.regs.rsi := by
    subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨k2, k3, k4, k5, k6, k7, k8⟩ := k2
  rw [← k2] at hm2 hab2
  have e2 := k1.tr g1
  have hrep := rep_fr (tl_rep_hash (tl_rep_ptn hC.rep (show v2 - 1 < P.n by omega) hps hlv
    ((w.cellend.set! first (v2 - 1)).set! v2 (v2 + h - 1))) v2) .s08 (by decide)
    (BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash w.longcode v2)).toInt
  refine .done _ ⟨rfl, _, ⟨hC.re hm2 hab2 e2.rom e2.df e2.rsp e2.r15 e2.r12 e2.r11 e2.r9 e2.r13
      e2.r14 e2.rbp (frOk_set hC.at_.fr (by decide) _) hrep
      (by dsimp only; rw [setF_ne _ _ (by decide)]) (by dsimp only; rw [setF_ne _ _ (by decide)])
      (by dsimp only; rw [setF_ne _ _ (by decide)]) (by dsimp only; rw [setF_ne _ _ (by decide)])
      rfl rfl rfl rfl, ?_, mash_lt _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [setF_self, BitVec.ofInt_toInt]; rfl
  · dsimp only; rw [setF_ne _ _ (by decide)]; exact hS.s28
  · dsimp only; rw [setF_ne _ _ (by decide)]; exact hS.s18
  · dsimp only; rw [setF_ne _ _ (by decide)]; exact hS.s40
  · rw [k3, g3]; exact hS.rbx
  · rw [k4, g4]; exact hS.rdx
  · rw [k5, g5]; exact hS.r8
  · rw [k6, g6]; exact hS.r10
  · rw [k7]; exact hcx1
  · rw [k8]; exact hsi1

end

end Track4.Sp.Fn.RefineSg
