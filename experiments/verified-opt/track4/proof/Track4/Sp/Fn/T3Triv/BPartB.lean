import Track4.Sp.Fn.T3Triv.BPartA

/-!
# TPMC half B: the partition's load-test blocks (113-115, 122-124, 131-133)

`bpa_lt i` (`i` = 113, 122, 131): from `TPL k`, `rdx = lab[first + k]`, `rax += 1`, `cmpw` of
`MARK2[rdx]` with `r13w`; to the `jcc` (`i + 3`) in `TPP k` with `zf` = the model's hit test.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg

set_option maxRecDepth 100000

theorem bb_mul2 (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt * ((2 : Nat) : Int)) = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem bb_inc (a : UInt64) (x : Nat) (h : a.toBitVec = BitVec.ofNat 64 x) :
    BitVec.ofInt 64 (Int64.toInt 1) + BitVec.ofNat 64 a.toNat = BitVec.ofNat 64 (x + 1) := by
  rw [ofNat_toNat_u64, h, show Int64.toInt 1 = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

theorem bb_one (y : Nat) : 1#64 + BitVec.ofNat 64 y = BitVec.ofNat 64 (y + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 8000000 in
theorem bpa_lt [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData) (i : Nat)
    (hi : i = 113 ∨ i = 122 ∨ i = 131) (hPF : PF t P st split) (hS : TPL t P st split W q k V s) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA (i + 3) ∧
      TPP t P st split W q k V m.data ∧
      m.data.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k))
      ⟨s, tA i⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hF := hPF.fixed
  have hn1 := hF.nm.nlt
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hS.hq
  obtain ⟨hj, hv, -, -, -, -⟩ := tl_pa_bounds hCF hS.hk
  have hlab : V.lab ((tlL P st split)[q]! + k) =
      ((tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]! : Int) :=
    hC.rep.lab _ hj
  have hcs := bp_part_ne P st split W hPF.sti.valid hPF.lt hS.hq hS.hk
  have hmk := bk_hit hC.mk2 hF.mc2 hv hcs
  have hx0 : (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]! =
      (tlu P st split W q).lab[(tlL P st split)[q]! + k]! :=
    (bp_pa_keep _ 1 _ _ k).1 _ (Nat.le_refl _)
  have hrax := hS.rax
  have hst2 := hC.rep.marks.st2
  have hmk2 := hC.rep.marks.mk2 _ (Nat.lt_of_lt_of_le hv hF.mc2)
  obtain ⟨x, hx⟩ : ∃ x, (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]!
    = x := ⟨_, rfl⟩
  rw [hx] at hlab hv hmk hcs hx0 hmk2
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  obtain ⟨Fm, hFm⟩ := mk2_load hm (Nat.lt_of_lt_of_le hv hF.mc2)
  have el := tl_ldsx hlab (by omega)
  have hb16 : BitVec.ofNat 16 s.regs.r13.toNat = BitVec.ofInt 16 V.st2 := by
    show BitVec.ofNat 16 s.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.r13
  have hzf : decide (V.mk2 x = V.st2) =
      decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k) := by
    simp only [tlhit]; rw [hx]; exact decide_eq_decide.mpr hmk
  rcases hi with rfl | rfl | rfl
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFl ?_
      kaddr; simp only [cellAddr, hC.regs.lab, hrax, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
    sym =>
    kstep 1
    kstep 1
    case h_mem => tactic =>
      refine at_eq hFm ?_
      kaddr; simp only [cellAddr, hC.r14, RP.pm2, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
      try bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All,
      ofInt_ofBytes_toBytes 16 2 rfl, hb16,
      tc_eq16 _ _ ⟨hmk2.1, Int.le_trans hmk2.2 hst2.2⟩ ⟨by omega, hst2.2⟩, hzf,
      bb_inc s.regs.rax _ hrax]
    refine .done _ ⟨rfl, ⟨hC.cs rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hS.w3,
      hS.pk.mv rfl rfl rfl, ?_, hS.rcx, hS.r8, by rw [← hx0], hS.hq, hS.hk⟩, rfl⟩
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, hrax]
    exact bb_one _

end Track4.Sp.Fn.T3Triv
