import Track4.Sp.Fn.T3Triv.BPartE
import Track4.Sp.Fn.T3Triv.BHit
import Track4.Fn.KStep

/-!
# TPMC half B (n16): the unhit prefix (293-298)

`.Ltp_pre` (293) scans the cell from `first` for its first hit, with no store (the unhit prefix
keeps its place: the model's partition rewrites each of its positions with its own value,
`bh_pa_pre`) and no end test (the cell holds a hit, `bh_has_hit`). `TPL0 k`: `k` unhit positions
done, `rax = first + k`, `r8 = 0`; `rcx` is free. `bpa_lt0` (294-296) loads and tests;
`bpa_j297`: no hit -> 293 (`TPL0 (k + 1)`), a hit -> `lea -1(%rax), %rcx` (298) -> `.Ltp_hb`
(299) in `TPP k`. `bpa_pre`: the loop by induction, to 299.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open Track4.Sp.Fn.RefineSg
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000

theorem bh_set_self (a : Array Nat) (i : Nat) : a.set! i a[i]! = a := by
  by_cases h : i < a.size
  · rw [getElem!_pos a i h]
    show a.setIfInBounds i a[i] = a
    simp [Array.setIfInBounds, h]
  · show a.setIfInBounds i a[i]! = a
    exact Array.setIfInBounds_eq_of_size_le (by omega)

/-- **The unhit prefix leaves the partition state at its start**: `lab` unchanged, `v2` the
position, no hits. -/
theorem bh_pa_pre (vm : Array Nat) (first : Nat) (lab : Array Nat) :
    ∀ k, (∀ k' < k, vm[lab[first + k']!]! ≠ 1) → partAt vm 1 first lab k = (lab, first + k, #[])
  | 0, _ => rfl
  | k + 1, h => by
    rw [partAt_succ, bh_pa_pre vm first lab k (fun k' hk' => h k' (by omega))]
    unfold partStep
    rw [if_neg (by simpa using h k (by omega))]
    simp only [bh_set_self, Nat.add_assoc]

theorem bh_tlpa_pre {n : Nat} (u : RefineSt n) (first k : Nat)
    (h : ∀ k' < k, ¬ tlhit u first k') : tlpa u first k = (u.lab, first + k, #[]) := by
  refine bh_pa_pre u.vmarks first u.lab k fun k' hk' => ?_
  have := h k' hk'
  unfold tlhit at this
  rwa [(bp_pa_keep u.vmarks 1 first u.lab k').1 _ (Nat.le_refl _)] at this

/-- **`TPL0 k`** at `.Ltp_pre` (293): `k` unhit positions of the cell done. -/
structure TPL0 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split) (tlu P st split W q) V s
  pk : TPK P (tlu P st split W q) q (tlL P st split)[q]! s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlL P st split)[q]! + k)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 0
  hq : q < (tlL P st split).size
  hk : k < tlln (tlu P st split W q) (tlL P st split)[q]!
  pre : ∀ k' < k, ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k'

/-- At the `jne` (297): `lab[first + k]` loaded, `rax = first + k + 1`. -/
structure TPP0 (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (W : Nat → Int)
    (q : Nat) (k : Nat) (V : BV) (s : MachineData) : Prop where
  c : TPC t P st (tlL P st split) (tlu P st split W q) V s
  pk : TPK P (tlu P st split W q) q (tlL P st split)[q]! s
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 ((tlL P st split)[q]! + k + 1)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 0
  rdx : s.regs.rdx.toBitVec =
    BitVec.ofNat 64 (tlu P st split W q).lab[(tlL P st split)[q]! + k]!
  hq : q < (tlL P st split).size
  hk : k < tlln (tlu P st split W q) (tlL P st split)[q]!
  pre : ∀ k' < k, ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k'

set_option maxHeartbeats 8000000 in
theorem bpa_lt0 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hPF : PF t P st split) (hS : TPL0 t P st split W q k V s) :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 297 ∧
      TPP0 t P st split W q k V m.data ∧
      m.data.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k))
      ⟨s, tA 293⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hF := hPF.fixed
  have hn1 := hF.nm.nlt
  have hCF := tl_facts P st split W hPF.sti.valid hPF.lt hS.hq
  obtain ⟨hj, -, -, -, -, -⟩ := tl_pa_bounds hCF hS.hk
  have hv : (tlu P st split W q).lab[(tlL P st split)[q]! + k]! < P.n := hCF.labb _ hj
  have hlab : V.lab ((tlL P st split)[q]! + k) =
      ((tlu P st split W q).lab[(tlL P st split)[q]! + k]! : Int) :=
    hC.rep.lab _ hj
  have hx0 : (tlpa (tlu P st split W q) (tlL P st split)[q]! k).1[(tlL P st split)[q]! + k]! =
      (tlu P st split W q).lab[(tlL P st split)[q]! + k]! :=
    (bp_pa_keep _ 1 _ _ k).1 _ (Nat.le_refl _)
  have hcs := bp_part_ne P st split W hPF.sti.valid hPF.lt hS.hq hS.hk
  rw [hx0] at hcs
  have hmk := bk_hit hC.mk2 hF.mc2 hv hcs
  have hrax := hS.rax
  have hst2 := hC.rep.marks.st2
  have hmk2 := hC.rep.marks.mk2 _ (Nat.lt_of_lt_of_le hv hF.mc2)
  have hzf : decide (V.mk2 (tlu P st split W q).lab[(tlL P st split)[q]! + k]! = V.st2) =
      decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k) := by
    simp only [tlhit]; rw [hx0]; exact decide_eq_decide.mpr hmk
  obtain ⟨x, hx⟩ : ∃ x, (tlu P st split W q).lab[(tlL P st split)[q]! + k]! = x := ⟨_, rfl⟩
  rw [hx] at hlab hv hmk hcs hmk2 hzf
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  obtain ⟨Fm, hFm⟩ := mk2_load hm (Nat.lt_of_lt_of_le hv hF.mc2)
  have el := tl_ldsx hlab (by omega)
  have hb16 : BitVec.ofNat 16 s.regs.r13.toNat = BitVec.ofInt 16 V.st2 := by
    show BitVec.ofNat 16 s.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.r13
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
  refine .done _ ⟨rfl, ⟨hC.cs rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hS.pk.mv rfl rfl rfl, ?_, hS.r8, by rw [hx], hS.hq, hS.hk, hS.pre⟩, rfl⟩
  simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
    ofNat_toNat_u64, hrax]
  exact bb_one _

theorem bb_dec (y : Nat) : BitVec.ofNat 64 (y + 1) + BitVec.ofInt 64 (Int64.toInt (-1)) =
    BitVec.ofNat 64 y := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e1, BitVec.ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 1) + -1#64 = 0#64 from rfl,
    BitVec.add_zero]

/-- At the first hit: `TPP0 k` with `rcx = first + k` is `TPP k` (the prefix left the partition
state at its start). -/
theorem tpp_of_pre {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {W : Nat → Int}
    {q k : Nat} {V : BV} {s s' : MachineData} (hS : TPP0 t P st split W q k V s)
    (hmem : s'.dmem = s.dmem) (e : BS s' s) (hbx : s'.regs.rbx = s.regs.rbx)
    (hdi : s'.regs.rdi = s.regs.rdi) (h10 : s'.regs.r10 = s.regs.r10)
    (hax : s'.regs.rax = s.regs.rax) (h8 : s'.regs.r8 = s.regs.r8)
    (hdx : s'.regs.rdx = s.regs.rdx)
    (hrcx : s'.regs.rcx.toBitVec = BitVec.ofNat 64 ((tlL P st split)[q]! + k)) :
    TPP t P st split W q k V s' := by
  have hpa := bh_tlpa_pre (tlu P st split W q) (tlL P st split)[q]! k hS.pre
  refine ⟨?_, ?_, hS.pk.mv hbx hdi h10, by rw [hax]; exact hS.rax, ?_, ?_,
    by rw [hdx]; exact hS.rdx, hS.hq, hS.hk⟩
  · rw [hpa]; exact hS.c.cs hmem e
  · rw [hpa]; exact tl_w3_nil V.w3
  · rw [hpa]; exact hrcx
  · rw [hpa, h8]; exact hS.r8

/-- `lea -1(%rax), %rcx`. -/
theorem bb_leam1 (a : UInt64) (y : Nat) (h : a.toBitVec = BitVec.ofNat 64 (y + 1)) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 (Int64.toInt (-1))) = BitVec.ofNat 64 y := by
  show BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toBitVec.toNat).toInt + _) = _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofInt_toInt, h]
  exact bb_dec y

theorem ckR {R : MachineData → Prop} {d : MachineData} (h : ∀ s', s' = d → R s') : R d := h d rfl

/-- A hypothesis `kstep` does not look into. -/
structure HidP (p : Prop) : Prop where
  out : p

/-- The directive `lea -1(%rax), %rcx`. -/
def leaRcxRaxM1 : Directive :=
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 (-1) }))

/-- The fetch of the `lea` at 298, decided once by the kernel. -/
theorem tp_lea298 : tpProg[298]? = some leaRcxRaxM1 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **`lea -1(%rax), %rcx` at any index `k` of any program**: generic in the program, so neither
the elaborator nor the kernel ever unfolds `tpProg` (continuation style, the postcondition `R`
stays opaque). -/
theorem lea_rcx_rax_m1 {p : Program} [WellFormedLayout p] {k : Nat} (hd : p[k]? = some leaRcxRaxM1)
    (s : MachineData) (y : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (y + 1)) (R : MachineData → Prop)
    (K : ∀ s' : MachineData, s'.regs.rcx.toBitVec = BitVec.ofNat 64 y →
      s'.dmem = s.dmem → BS s' s → s'.regs.rbx = s.regs.rbx → s'.regs.rdi = s.regs.rdi →
      s'.regs.r10 = s.regs.r10 → s'.regs.rax = s.regs.rax → s'.regs.r8 = s.regs.r8 →
      s'.regs.rdx = s.regs.rdx → R s') :
    Eventually (step1 p.toExecutable) (fun m => m.pc = p.toExecutable.addrOf (k + 1) ∧ R m.data)
      ⟨s, p.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  simp only [leaRcxRaxM1]
  sym =>
  kstep 0
  tactic =>
  generalize hA : BitVec.setWidth 64 _ = A
  have eA : A = BitVec.ofNat 64 y := by
    rw [← hA]
    simp only [address_size, Track4.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
      Track4.Fn.ofInt_zero64, BitVec.add_zero, hrax]
    exact bb_dec y
  clear hA
  subst eA
  refine .done _ ⟨rfl, K _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl rfl⟩

/-- `lea -1(%rax), %rcx` (298). -/
theorem bpa_lea_k [WellFormedLayout tpProg] (s : MachineData) (y : Nat)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 (y + 1)) (R : MachineData → Prop)
    (K : HidP <| ∀ s' : MachineData, s'.regs.rcx.toBitVec = BitVec.ofNat 64 y →
      s'.dmem = s.dmem → BS s' s → s'.regs.rbx = s.regs.rbx → s'.regs.rdi = s.regs.rdi →
      s'.regs.r10 = s.regs.r10 → s'.regs.rax = s.regs.rax → s'.regs.r8 = s.regs.r8 →
      s'.regs.rdx = s.regs.rdx → R s') :
    Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 299 ∧ R m.data) ⟨s, tA 298⟩ :=
  lea_rcx_rax_m1 (k := 298) tp_lea298 s y hrax R K.out

/-- The `lea` (298) at the first hit. -/
theorem bpa_lea298 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hS : TPP0 t P st split W q k V s)
    (hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 293 ∧ ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
        TPL0 t P st split W q (k + 1) V m.data) ∨
      (m.pc = tA 299 ∧ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
        TPP t P st split W q k V m.data)) ⟨s, tA 298⟩ :=
  eventually_trans _ _ _ _ (bpa_lea_k s _ hS.rax (TPP t P st split W q k V)
    ⟨fun _ hrcx hmem e h1 h2 h3 h4 h5 h6 => tpp_of_pre hS hmem e h1 h2 h3 h4 h5 h6 hrcx⟩)
    (fun m hm => .done _ (Or.inr ⟨hm.1, hh, hm.2⟩))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- The prefix's `jne` (297) and, at the first hit, the `lea` (298). -/
theorem bpa_j297 [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q k : Nat) (V : BV) (s : MachineData)
    (hS : TPP0 t P st split W q k V s)
    (hz : s.status.zf = decide (tlhit (tlu P st split W q) (tlL P st split)[q]! k))
    (hk1 : ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k →
      k + 1 < tlln (tlu P st split W q) (tlL P st split)[q]!) :
    Eventually (step1 tpProg.toExecutable) (fun m =>
      (m.pc = tA 293 ∧ ¬ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
        TPL0 t P st split W q (k + 1) V m.data) ∨
      (m.pc = tA 299 ∧ tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧
        TPP t P st split W q k V m.data)) ⟨s, tA 297⟩ := by
  have hrax := hS.rax
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : tlhit (tlu P st split W q) (tlL P st split)[q]! k
  · simp only [decide_eq_true hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact bpa_lea298 t P st split W q k V s hS hh
  · simp only [decide_eq_false hh, Bool.not_false, ↓reduceIte]
    refine .done _ (Or.inl ⟨rfl, hh, hS.c, hS.pk, ?_, hS.r8, hS.hq, hk1 hh, fun k' hk' => ?_⟩)
    · rw [hrax, Nat.add_assoc]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h | h
      · exact hS.pre k' h
      · exact h ▸ hh

/-- **The unhit prefix**: from `TPL0 k` (293) to `.Ltp_hb` (299) at the first hit, given a hit
at `k + d`. -/
theorem bpa_pre [WellFormedLayout tpProg] (t : MachineData) (P : RP) (st : RefineSt P.n)
    (split : Nat) (W : Nat → Int) (q : Nat) (hPF : PF t P st split) (kh : Nat)
    (hkh : kh < tlln (tlu P st split W q) (tlL P st split)[q]!)
    (hh : tlhit (tlu P st split W q) (tlL P st split)[q]! kh) (d : Nat) :
    ∀ (k : Nat) (V : BV) (s : MachineData), k + d = kh → TPL0 t P st split W q k V s →
      Eventually (step1 tpProg.toExecutable) (fun m => m.pc = tA 299 ∧ ∃ k V',
        tlhit (tlu P st split W q) (tlL P st split)[q]! k ∧ TPP t P st split W q k V' m.data)
        ⟨s, tA 293⟩ := by
  induction d with
  | zero =>
    intro k V s hd hS
    obtain rfl : k = kh := by omega
    refine eventually_trans _ _ _ _ (bpa_lt0 t P st split W q k V s hPF hS) ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hP1, hz1⟩
    simp only at hpc1; subst hpc1
    refine eventually_trans _ _ _ _ (bpa_j297 t P st split W q k V s1 hP1 hz1
      (fun hn => absurd hh hn)) ?_
    rintro ⟨s2, pc2⟩ (⟨-, hn, -⟩ | ⟨hpc2, hy, hP2⟩)
    · exact absurd hh hn
    · exact .done _ ⟨hpc2, k, V, hy, hP2⟩
  | succ d ih =>
    intro k V s hd hS
    refine eventually_trans _ _ _ _ (bpa_lt0 t P st split W q k V s hPF hS) ?_
    rintro ⟨s1, pc1⟩ ⟨hpc1, hP1, hz1⟩
    simp only at hpc1; subst hpc1
    refine eventually_trans _ _ _ _ (bpa_j297 t P st split W q k V s1 hP1 hz1
      (fun _ => by omega)) ?_
    rintro ⟨s2, pc2⟩ (⟨hpc2, -, hL2⟩ | ⟨hpc2, hy, hP2⟩)
    · simp only at hpc2; subst hpc2
      exact ih (k + 1) V s2 (by omega) hL2
    · exact .done _ ⟨hpc2, k, V, hy, hP2⟩

end Track4.Sp.Fn.T3Triv
