import Track4.Sp.Fn.RefineSg.DistEB

/-!
# `EntrySeg`, part C: 212-223 (after `distvals`, to `L40adf0` with `v1 = 0`)

`nactive = 0`, the loop's registers (`rcx = HITS`, `r8d = level`, `r13d = 0`, `r12 = lab`,
`r15 = active`), slot `0x18 = ptn`. The `jle` at 216 (`n <= 0`) is not taken (`NM.n0`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- `Rep` of `distanceStart` after the entry's stores and `distvals`. -/
theorem de_rep {P : RP} {st : RefineSt P.n} {V V3 : BV} (h : Rep P V st)
    (hlq : st.lab[st.queue[0]!]! < P.n) (hn : P.n < 2 ^ 31)
    (hlab : V3.lab = V.lab) (hptn : V3.ptn = V.ptn) (hnc : V3.nc = V.nc)
    (haw : V3.aw = pkAw V.aw st.queue[0]!) (hw1 : V3.w1 = V.w1)
    (hw3 : V3.w3 = Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3)
    (hmk1 : V3.mk1 = V.mk1) (hmk2 : V3.mk2 = V.mk2) (hst1 : V3.st1 = V.st1) (hst2 : V3.st2 = V.st2)
    (h24 : BitVec.ofInt 32 (V3.fr .s24) = BitVec.ofNat 32 0) :
    Rep P V3 (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st) where
  lab := by rw [hlab]; exact h.lab
  ptn := by rw [hptn]; exact h.ptn
  nc := by rw [hnc]; exact h.nc
  act := by rw [haw]; exact pk_setRep_erase h.act _ rfl
  starts := by rw [hw1]; exact h.starts
  queue := fun i hi => absurd hi (Nat.not_lt_zero _)
  nactive := h24
  marks := by
    refine ⟨by rw [hst1]; exact h.marks.st1, by rw [hst2]; exact h.marks.st2,
      by rw [hmk1, hst1]; exact h.marks.mk1, by rw [hmk2, hst2]; exact h.marks.mk2, ?_⟩
    intro i hi
    rw [hw3, Track4.Sp.Fn.distvalsOut]
    by_cases hin : i < P.n
    · rw [if_pos hin]
      have hb : (Hex.GraphIso.Nauty.Sparse.distvals (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph P.G) st.lab[st.queue[0]!]!)[i]! ≤ P.n :=
        (Hex.GraphIso.Nauty.Sparse.distvals_correct P.G ⟨_, hlq⟩).bound ⟨i, hin⟩
      constructor <;> omega
    · rw [if_neg hin]; exact h.marks.hits i hi
  ptnSmall := h.ptnSmall

theorem dt_frOk' {t : MachineData} {P : RP} {fr fr' : RSF → Int} (h : FrOk t P fr)
    (e : ∀ g ∈ [RSF.rbx, .rbp, .r12, .r13, .r14, .r15, .s50, .s58, .s60, .s68], fr' g = fr g) :
    FrOk t P fr' :=
  ⟨⟨by rw [e _ (by decide)]; exact h.saved.rbx, by rw [e _ (by decide)]; exact h.saved.rbp,
    by rw [e _ (by decide)]; exact h.saved.r12, by rw [e _ (by decide)]; exact h.saved.r13,
    by rw [e _ (by decide)]; exact h.saved.r14, by rw [e _ (by decide)]; exact h.saved.r15⟩,
    by rw [e _ (by decide)]; exact h.v, by rw [e _ (by decide)]; exact h.d,
    by rw [e _ (by decide)]; exact h.nc, by rw [e _ (by decide)]; exact h.e⟩

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
theorem de_212 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (Z : Int)
    (w4 : Nat → Int) (s0 s : MachineData) (hF : Fixed t P) (hD : DistIn t P st V s0)
    (hR : ER t P st V Z w4 s) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 229 1555) ∧
        ∃ V', LH t P (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st) 0 V' m'.data)
      ⟨s, refineSgProg.toExecutable.addrOf 212⟩ := by
  have hm := hR.mem
  have hrsp := hR.rsp
  have hab := hR.rom.2
  have hn1 := hF.nm.nlt
  have hn0 := hF.nm.n0
  obtain ⟨vn, hvn, Fn, hFn⟩ := sa_n_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFn ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 216) = 216#64 from rfl]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s10).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 16) = 16#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s24).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s24 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  have hn32 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 vn.toInt)) = BitVec.ofNat 32 P.n := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, Track4.ofInt32_toInt, hvn, BitVec.ofInt_natCast]
  simp only [hn32]
  sym =>
  kstep 1
  tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 P.n := by
    simp (config := { zetaDelta := true }) only [vt, Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.and_self, setWidth_setWidth32, pk_sw32]
  have hz : (vt == BitVec.zero 32) = false := by
    rw [hvt]; simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hs : vt.msb = false := by
    rw [hvt, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  simp only [hz, hs]
  clear_value vt
  sym =>
  kstep 1
  tactic =>
  simp only [if_false, ↓reduceIte, Kraken.Effects.All]
  obtain ⟨Fa, ha⟩ := pk_pact_load hm1
  sym =>
  kstep 3
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm1 .s18).choose_spec ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm2
  obtain ⟨hm2, hab2⟩ := bfr_st hm1 hab1 .s18 hX
    (by kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 24) = 24#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨Fa2, ha2⟩ := pk_pact_load hm2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha2 ?_
    kaddr; rw [hrsp, show BitVec.ofInt 64 (Int64.toInt 192) = 192#64 from rfl]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  obtain ⟨V3, hV3, hm3⟩ : ∃ V3, V3 = _ ∧ Body P V3 dm2 := ⟨_, rfl, hm2⟩
  clear hm2 hm1
  have cfr : ∀ g, g ≠ .s10 → g ≠ .s24 → g ≠ .s18 → V3.fr g = V.fr g := by
    intro g h1 h2 h3; subst hV3; simp [setF, deV, h1, h2, h3]
  have c10 : V3.fr .s10 = Z := by subst hV3; simp [setF, deV]
  have c24 : BitVec.ofInt 32 (V3.fr .s24) = BitVec.ofNat 32 0 := by
    subst hV3; simp [setF, deV]
  have c18 : BitVec.ofInt 64 (V3.fr .s18) = P.pp := by
    subst hV3; simp only [setF, if_true]; rw [BitVec.ofInt_toInt]; exact hR.r14
  have hfr : FrOk t P V3.fr := dt_frOk' hD.at_.fr fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h <;> subst h <;> exact cfr _ (by decide) (by decide) (by decide)
  have hlq : st.lab[st.queue[0]!]! < P.n :=
    Hex.GraphIso.Nauty.Sparse.perm_bound hD.sti.valid.lab (pk_queue_lt hD.sti (by rw [hD.q1]; omega))
  have hrep : Rep P V3 (Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st) :=
    de_rep hD.rep hlq (by omega) (by subst hV3; rfl) (by subst hV3; rfl) (by subst hV3; rfl)
      (by subst hV3; rfl) (by subst hV3; rfl) (by subst hV3; rfl) (by subst hV3; rfl)
      (by subst hV3; rfl) (by subst hV3; rfl) (by subst hV3; rfl) c24
  have hw3 : ∀ v < P.n, V3.w3 v =
      ((Hex.GraphIso.Nauty.Sparse.Refinement.distanceStart P.g st).hits[v]! : Int) := by
    intro v hv; subst hV3
    show Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3 v = _
    rw [Track4.Sp.Fn.distvalsOut, if_pos hv]; rfl
  refine .done _ ⟨rfl, V3, ⟨⟨⟨⟨?_, ?_, ⟨?_, hab2⟩⟩, hfr, hm3⟩, hrep, hw3, ?_, hD.sti.code, ?_, ?_, ?_, ?_,
    c18, ?_⟩, ?_, Nat.zero_le _⟩⟩
  · exact hrsp
  · exact hR.df
  · exact hR.rom.1
  · rw [cfr _ (by decide) (by decide) (by decide)]; exact hD.code
  · show BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64 (Int.ofBytes
      (Int.toBytes 8 ((deV V Z st.queue[0]!).fr RSF.s10)))).toNat).toNat = _
    rw [ofNat_toNat_bv, ofNat_toNat_bv, ofInt_ofBytes_toBytes 64 8 rfl]
    show BitVec.ofInt 64 (setF V.fr .s10 Z .s10) = _
    rw [setF_self]; exact hR.hZ
  · show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr P.pact))) = _
    rw [ofInt_ofBytes_toBytes 64 8 rfl, pk_ptr]
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r15.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, pk_lo32]; exact hR.r15
  · exact hR.r13
  · rw [cfr _ (by decide) (by decide) (by decide)]; exact hD.s30
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.r12.toNat)).setWidth 32 = _
    rw [setWidth_setWidth32, pk_lo32]
    show s.regs.r12.toBitVec.setWidth 32 = _
    rw [hR.r12]; rfl

end
end Track4.Sp.Fn.RefineSg
