import Track4.Sp.Fn.T3Triv.BPartC

/-!
# TPMC half B: a touched position (299-303)

`bpa_h`: `HITS[k++] := lab[j]`; `ptn[j] <= level` -> `.Ltp_pd` (318, `TPD`), else 304
(`TPL (k + 1)`).
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
theorem bpa_h [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hPF : PF t P st split) (hS : TPP t P st split W q k V s)
    (hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 318 ∧ ∃ V', TPD t P st split W q V' m.data) ∨
      (m.pc = tA 304 ∧ ∃ V', TPL t P st split W q (k + 1) V' m.data))
      ⟨s, tA 299⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hF := hPF.fixed
  have hn1 := hF.nm.nlt
  have hlv := hF.levlt
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hS.hq
  obtain ⟨hj, hv, hsz, -, hsum, -⟩ := tl_pa_bounds hCF hS.hk
  have ep := tl_pa_succ_h hh
  have hps : (tlu P st split W q).ptn[(tlL P st split)[q]! + k]! < 2147483648 :=
    hC.rep.ptnSmall _ hj
  have hpt : V.ptn ((tlL P st split)[q]! + k) =
      ((tlu P st split W q).ptn[(tlL P st split)[q]! + k]! : Int) := hC.rep.ptn _ hj
  have hend := tl_end hCF hS.hk
  have hx0 := (bp_pa_keep (tlu P st split W q).vmarks 1 (tlL P st split)[q]!
    (tlu P st split W q).lab k).1 _ (Nat.le_refl _)
  have hrax := hS.rax
  have hr8 := hS.r8
  obtain ⟨x, hx⟩ : ∃ x, (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]!
    = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2.size = y := ⟨_, rfl⟩
  rw [hx] at hv ep hx0
  rw [hy] at hsum
  have hv2 : y < P.c3 := by have := hF.c3; omega
  have hrep := tl_rep_w3 hC.rep y (v := x) (by omega)
  replace ep : tlpa (tlu P st split W q) (tlL P st split)[q]! (k + 1) =
      ((tlpa (tlu P st split W q) (tlL P st split)[q]! k).1,
        (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.1,
        (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2.push x) := ep
  have hrcx : s.regs.r8.toBitVec = BitVec.ofNat 64 y := by rw [hS.r8, hy]
  have hw3 := tl_w3_push hS.w3 x
  rw [hy] at hw3
  have hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 x :=
    bb_sw32 _ _ (by rw [hS.rdx, ← hx0]) (by omega)
  obtain ⟨Fl, hFl⟩ := w3_load hm hv2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC.r9, RP.p3, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := tl_w3_st hm hab hv2 hX
    (by kaddr; simp only [cellAddr, hC.r9, RP.p3, hrcx, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
        try bv_omega)
  clear hX
  rw [tc_st32 _ _ hrdx (by omega)] at hm1
  obtain ⟨Fp, hFp⟩ := ptn_load hm1 hj
  simp only at hFp
  have hpa : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.ptn ((tlL P st split)[q]! + k)))) =
      BitVec.ofNat 32 (tlu P st split W q).ptn[(tlL P st split)[q]! + k]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hpt, BitVec.ofInt_natCast]
  have h11 : BitVec.ofNat 32 s.regs.r11.toNat = BitVec.ofNat 32 P.level := by
    rw [pk_lo32]; exact hC.regs.level
  have hd4 : BitVec.ofInt 64 (Int64.toInt (-4)) = BitVec.ofNat 64 (2 ^ 64 - 4) := rfl
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFp ?_
    kaddr
    simp only [cellAddr, hC.regs.ptn, hrax, hd4, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, hpa, h11]
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : ((sf.sf != sf.of) || sf.zf) =
      decide ((tlu P st split W q).ptn[(tlL P st split)[q]! + k]! ≤ P.level) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32]
    rw [cond_le32, toInt_ofNat32 hps, toInt_ofNat32 hlv]
    simp only [Int.ofNat_le]
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hcnd]
  by_cases hp : (tlu P st split W q).ptn[(tlL P st split)[q]! + k]! ≤ P.level
  · simp only [decide_eq_true hp, ↓reduceIte]
    have hk1 := hend.1 hp
    have e : tlln (tlu P st split W q) (tlL P st split)[q]! = k + 1 := hk1.symm
    have epz : tlpa (tlu P st split W q) (tlL P st split)[q]!
        (tlln (tlu P st split W q) (tlL P st split)[q]!) =
        ((tlpa (tlu P st split W q) (tlL P st split)[q]! k).1,
          (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.1,
          (tlpa (tlu P st split W q) (tlL P st split)[q]! k).2.2.push x) := by
      rw [e]; exact ep
    refine .done _ (Or.inl ⟨rfl, { V with w3 := upd V.w3 y (x : Int) }, ⟨?_, ?_, hS.pk.mv rfl rfl rfl, ?_, ?_, ?_, hS.hq⟩⟩)
    · exact TPC.wlab (hC.re (w' := { tlu P st split W q with lab := (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1 }) hm1 hab1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hC.at_.fr hrep rfl rfl rfl rfl rfl) (by rw [epz])
    · rw [epz]; exact hw3
    · show s.regs.rax.toBitVec = _
      rw [hrax, e, Nat.add_assoc]
    · rw [epz]; exact hS.rcx
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, hrcx]
      rw [epz, Array.size_push, hy]; exact bb_one y
  · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
    have hk1 : k + 1 < tlln (tlu P st split W q) (tlL P st split)[q]! := by
      exact Nat.lt_of_le_of_ne hS.hk (fun h => hp (hend.2 h))
    refine .done _ (Or.inr ⟨rfl, { V with w3 := upd V.w3 y (x : Int) }, ⟨?_, ?_, hS.pk.mv rfl rfl rfl, ?_, ?_, ?_, hS.hq, hk1⟩⟩)
    · exact TPC.wlab (hC.re (w' := { tlu P st split W q with lab := (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1 }) hm1 hab1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hC.at_.fr hrep rfl rfl rfl rfl rfl) (by simp only [tlpa, partAt]; rw [ep])
    · simp only [tlpa, partAt]; rw [ep]; exact hw3
    · show s.regs.rax.toBitVec = _
      rw [hrax, Nat.add_assoc]
    · simp only [tlpa, partAt]; rw [ep]; exact hS.rcx
    · simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        ofNat_toNat_u64, hrcx]
      simp only [tlpa, partAt]; rw [ep, Array.size_push, hy]; exact bb_one y

end Track4.Sp.Fn.T3Triv
