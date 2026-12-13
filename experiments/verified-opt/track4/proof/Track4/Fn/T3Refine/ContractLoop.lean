import Track4.Fn.T3Refine.ContractNext

/-!
# `t3_refine`'s main loop in the dense program (Tier C)

By induction on the model's `loop` fuel with P2's invariant `Inv`: each turn is `SegHead`, the
`nextelement` calls (`t3_callret`) with `SegRet1`/`SegRet2`, then `SegSplit2` and one of the
passes `SegTriv`/`SegNt`, back at `.Lmain`. `SegSplit2`, `SegTriv`, `SegNt` are hypotheses
(proved in their own files); `SegHead`, `SegRet1`, `SegRet2` are `seg_head`, `seg_ret1`,
`seg_ret2`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense
open Track4.NautyState (Region setF sepList)
open Std.ExtHashMap
open NautyVerified.Spec (SetRep)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet RefineSt Ctx)

set_option maxRecDepth 100000

/-! ## Posts with the directive addresses `A` -/

def HeadPostA (A : Nat → Int64) (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (st : MachineState) : Prop :=
  (st.pc = A kFinish ∧ ¬ s.numcells < P.n ∧ At t P s fr st.data ∧ MapT P st.data) ∨
  (st.pc = A kPicked ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = true ∧
    At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofNat 64 s.hint.toNat) ∨
  (st.pc = A kRet1 + (-16667) ∧ s.numcells < P.n ∧ isElt s.active s.hint.toNat = false ∧
    CallSt t P s fr (A kRet1) s.hint st.data)

def Ret1PostA (A : Nat → Int64) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v : Int)
    (st : MachineState) : Prop :=
  (0 ≤ v ∧ st.pc = A kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
  (v < 0 ∧ st.pc = A kRet2 + (-16693) ∧ CallSt t P s fr (A kRet2) (-1) st.data)

def Ret2PostA (A : Nat → Int64) (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (v : Int)
    (st : MachineState) : Prop :=
  (0 ≤ v ∧ st.pc = A kPicked ∧ At t P s fr st.data ∧ MapT P st.data ∧
    st.data.regs.rdx.toBitVec = BitVec.ofInt 64 v) ∨
  (v < 0 ∧ st.pc = A kFinish ∧ At t P s fr st.data ∧ MapT P st.data)

def Split2PostA (A : Nat → Int64) (t : MachineData) (P : TP) (s : St) (split1 : Nat)
    (st : MachineState) : Prop :=
  ∃ fr', At t P (delS P s split1) fr' st.data ∧ Loc (delS P s split1) fr' ∧
    MapT P st.data ∧ st.data.regs.rdx.toBitVec = BitVec.ofNat 64 split1 ∧
    st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (split2Of P s split1) ∧
    ((st.pc = A kT ∧ split1 = split2Of P s split1) ∨
     (st.pc = A kNt ∧ split1 ≠ split2Of P s split1))

def PassPostA (A : Nat → Int64) (t : MachineData) (P : TP) (s' : St) (st : MachineState) :
    Prop :=
  st.pc = A kMain ∧ AtT t P s' st.data ∧ Scr P s'

/-- The loop's end at `.Lfinish` with the model's final state `s'`. -/
def LEnd (t : MachineData) (P : TP) (s' : St) (st : MachineState) : Prop :=
  st.pc = dA3 kFinish ∧ ∃ fr, At t P s' fr st.data ∧ Loc s' fr ∧ Scr P s' ∧
    0 ≤ s'.numcells ∧ s'.numcells < 2147483648

/-! ## Facts from the invariant -/

theorem glob_of_inv {P : TP} {k : Nat} {s : St} (hI : Inv P.n P.par P.level k s) : Glob P s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv_glob (P := P.par) rfl rfl hI
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem mash_lt' (l i : Nat) : mash l i < 2147483648 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem scr_delS {P : TP} {s : St} (hs : Scr P s) (split1 : Nat) : Scr P (delS P s split1) :=
  ⟨hs.count, hs.bucket, hs.workperm, mash_lt' _ _⟩

theorem glob_delS {P : TP} {s : St} (hg : Glob P s) (split1 : Nat) : Glob P (delS P s split1) :=
  ⟨hg.lab, hg.ptn, hg.ptnLast, hg.nc, hg.hint, hg.maxpos⟩

theorem loop_stop {P : Par} {k : Nat} {s : St} (h : ¬ s.numcells < P.n) :
    loop P (k + 1) s = some s := by
  simp [loop, h]

theorem loop_none {P : Par} {k : Nat} {s : St} (h : pick P.m s.active s.hint.toNat = none) :
    loop P (k + 1) s = some s := by
  simp only [loop, h]; split <;> rfl

theorem nextSpec_range {a : Nat → BitVec 64} {M : Nat} {pos r : Int} (h : NextSpec a M pos r)
    (hp : -1 ≤ pos) : r = -1 ∨ 0 ≤ r := by
  rcases h with ⟨rfl, -⟩ | ⟨v, rfl, -, -, -⟩
  · exact Or.inl rfl
  · exact Or.inr (by omega)

section
variable (hSplit : ∀ [WellFormedLayout t3Prog], SegSplit2)
  (hTriv : ∀ [WellFormedLayout t3Prog], SegTriv) (hNt : ∀ [WellFormedLayout t3Prog], SegNt)
  {t : MachineData} {P : TP} {ctx : Ctx P.n} (hx : Fx P)
  (hrows : ∀ v < P.n, SetRep (fun w => P.gw (P.M * v + w)) P.M ctx.g[v]!)
include hSplit hTriv hNt hx hrows

/-- `.Lpicked` with the splitter `split1` (`pick`'s choice) to the next turn. -/
theorem t3_picked {k : Nat} {s' : St}
    (ih : ∀ s d, Inv P.n P.par P.level k s → AtT t P s d → Scr P s → loop P.par k s = some s' →
      Eventually (step1 denseProg.toExecutable) (LEnd t P s') ⟨d, dA3 kMain⟩)
    {s : St} {fr : SF → Int} {d1 : MachineData} {split1 : Nat}
    (hI : Inv P.n P.par P.level (k + 1) s) (hnc : s.numcells < P.n)
    (hp : pick P.M s.active s.hint.toNat = some split1) (ha : At t P s fr d1) (hl : Loc s fr)
    (hT : MapT P d1) (hrdx : d1.regs.rdx.toBitVec = BitVec.ofNat 64 split1) (hs : Scr P s)
    (hloop : loop P.par (k + 1) s = some s') :
    Eventually (step1 denseProg.toExecutable) (LEnd t P s') ⟨d1, dA3 kPicked⟩ := by
  obtain ⟨s1, hpass, hI1⟩ := inv_step (ctx := ctx) (P := P.par) rfl rfl hx.levlt hx.nM hrows hI
    hnc hp
  have hloop1 : loop P.par k s1 = some s' := by
    have hp' : pick P.par.m s.active s.hint.toNat = some split1 := hp
    rw [loop, if_pos (show s.numcells < ((P.par.n : Nat) : Int) from hnc), hp'] at hloop
    dsimp only at hloop
    rw [hpass] at hloop
    exact hloop
  have hg := glob_of_inv hI
  have hs1 : split1 < P.n := by
    obtain ⟨st, hr, -, hb, -, -⟩ := hI
    have hh : s.hint.toNat < P.n := by have := hg.hint; omega
    rw [Pure.pick_eq (M := P.M) (a := s.active) (W := st.active) hr.active hh] at hp
    exact Hex.GraphIso.Nauty.pickSplit_lt hp
  have hg1 := glob_of_inv hI1
  have hce := cellEnd_spec s.ptn (P.level : Int) P.n hg.ptnLast (P.n - split1) split1 hs1 (by omega)
  refine eventually_trans _ _ _ _ (xfer3 (fun A => Split2PostA A t P s split1) kPicked (by decide)
    d1 fun {_} => hSplit t P s fr d1 split1 hx ha hl hT hg hs hs1 hrdx) ?_
  rintro ⟨d2, pc2⟩ ⟨fr2, ha2, hl2, hT2, hdx2, hsi2, ⟨hpc, heq⟩ | ⟨hpc, hne⟩⟩
  · obtain rfl : pc2 = dA3 kT := hpc
    have htr : trivCells P.par ((delS P s split1).lab split1).toNat (P.n + 1) 0 0
        (delS P s split1) = some s1 := by
      have e := pass_triv P (delS P s split1) split1
      rw [← e]
      have hpass' : pass P.par split1 (split2Of P s split1) (delS P s split1) = some s1 := hpass
      rw [← heq] at hpass'
      exact hpass'
    refine eventually_trans _ _ _ _ (xfer3 (fun A => PassPostA A t P s1) kT (by decide) d2
      fun {_} => hTriv t P (delS P s split1) fr2 d2 split1 s1 hx ha2 hl2 hT2 (glob_delS hg _)
        (scr_delS hs _) hs1 hdx2 htr hg1.nc.2) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hat3, hs3⟩
    obtain rfl : pc3 = dA3 kMain := hpc3
    exact ih s1 d3 hI1 hat3 hs3 hloop1
  · obtain rfl : pc2 = dA3 kNt := hpc
    have hlt : split1 < split2Of P s split1 := by
      have hne' : split1 ≠ cellEnd s.ptn (P.level : Int) (P.n - split1) split1 := hne
      have := hce.1
      show split1 < cellEnd s.ptn (P.level : Int) (P.n - split1) split1
      omega
    have hnt : ntCells P.par (ntSp P (delS P s split1) split1 (split2Of P s split1)) (P.n + 1) 0 0
        (ntS P (delS P s split1) split1 (split2Of P s split1)) = some s1 := by
      rw [← pass_nt P (delS P s split1) hne]
      exact hpass
    refine eventually_trans _ _ _ _ (xfer3 (fun A => PassPostA A t P s1) kNt (by decide) d2
      fun {_} => hNt t P (delS P s split1) fr2 d2 split1 (split2Of P s split1) s1 hx ha2 hl2 hT2
        (glob_delS hg _) (scr_delS hs _) hlt hce.2.1 hdx2 hsi2 hnt hg1.nc.2) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hat3, hs3⟩
    obtain rfl : pc3 = dA3 kMain := hpc3
    exact ih s1 d3 hI1 hat3 hs3 hloop1


/-- **The main loop** from `.Lmain`, by induction on the fuel. -/
theorem t3_loop {s' : St} : ∀ (k : Nat) (s : St) (d : MachineData),
    Inv P.n P.par P.level k s → AtT t P s d → Scr P s → loop P.par k s = some s' →
    Eventually (step1 denseProg.toExecutable) (LEnd t P s') ⟨d, dA3 kMain⟩ := by
  intro k
  induction k with
  | zero =>
    intro s d hI
    obtain ⟨st, -, -, -, -, hF⟩ := hI
    omega
  | succ k ih =>
    intro s d hI ⟨fr, ha, hl, hT⟩ hs hloop
    have hg := glob_of_inv hI
    have hh : s.hint.toNat < P.n := by have := hg.hint; omega
    obtain ⟨st, hr, -, -, -, -⟩ := id hI
    have hW : SetRep s.active P.M st.active := hr.active
    have hfin : ∀ (d' : MachineData), At t P s fr d' → s' = s →
        Eventually (step1 denseProg.toExecutable) (LEnd t P s') ⟨d', dA3 kFinish⟩ := by
      rintro d' ha' rfl
      exact .done _ ⟨rfl, fr, ha', hl, hs, hg.nc.1, by have := hg.nc.2; have := hx.nlt; omega⟩
    refine eventually_trans _ _ _ _ (xfer3 (fun A => HeadPostA A t P s fr) kMain (by decide) d
      fun {_} => seg_head t P s fr d hx ha hl hT hg) ?_
    rintro ⟨d1, pc1⟩ (⟨hpc, hge, ha1, hT1⟩ | ⟨hpc, hnc, hel, ha1, hT1, hdx⟩ | ⟨hpc, hnc, hel, hK⟩)
    · obtain rfl : pc1 = dA3 kFinish := hpc
      rw [loop_stop hge] at hloop
      exact hfin d1 ha1 (Option.some.inj hloop).symm
    · obtain rfl : pc1 = dA3 kPicked := hpc
      exact t3_picked hSplit hTriv hNt hx hrows ih hI hnc (pk3_hint hel) ha1 hl hT1 hdx hs hloop
    · obtain rfl : pc1 = Track4.Fn.denseNextelement := hpc.trans t3_call1
      have hh0 : 0 ≤ s.hint := hg.hint.1
      refine eventually_trans _ _ _ _ (t3_callret hx hK (by omega)
        (by have := hx.nM; omega)) ?_
      rintro ⟨d2, pc2⟩ ⟨hpc2, v, hns, hv, ha2, hT2⟩
      obtain rfl : pc2 = dA3 kRet1 := hpc2
      have hns' : NextSpec s.active P.M (s.hint.toNat : Int) v := by
        rw [Int.toNat_of_nonneg hh0]; exact hns
      refine eventually_trans _ _ _ _ (xfer3 (fun A => Ret1PostA A t P s fr v) kRet1 (by decide) d2
        fun {_} => seg_ret1 t P s fr d2 v hx ha2 hl hT2 hv) ?_
      rintro ⟨d3, pc3⟩ (⟨hv0, hpc3, ha3, hT3, hdx3⟩ | ⟨hvn, hpc3, hK3⟩)
      · obtain rfl : pc3 = dA3 kPicked := hpc3
        refine t3_picked hSplit hTriv hNt hx hrows ih hI hnc
          (pk3_first hW hel hns' (by omega)) ha3 hl hT3 ?_ hs hloop
        rw [hdx3, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hv0]
      · obtain rfl : pc3 = Track4.Fn.denseNextelement := hpc3.trans t3_call2
        obtain rfl : v = -1 := by rcases nextSpec_range hns (by omega) with h | h <;> omega
        refine eventually_trans _ _ _ _ (t3_callret hx hK3 (by omega)
          (by have := hx.M0; omega)) ?_
        rintro ⟨d4, pc4⟩ ⟨hpc4, v2, hns2, hv2, ha4, hT4⟩
        obtain rfl : pc4 = dA3 kRet2 := hpc4
        have hpk := pk3_second hW hel hns' hns2
        refine eventually_trans _ _ _ _ (xfer3 (fun A => Ret2PostA A t P s fr v2) kRet2
          (by decide) d4 fun {_} => seg_ret2 t P s fr d4 v2 hx ha4 hl hT4 hv2) ?_
        rintro ⟨d5, pc5⟩ (⟨hv0, hpc5, ha5, hT5, hdx5⟩ | ⟨hvn2, hpc5, ha5, hT5⟩)
        · obtain rfl : pc5 = dA3 kPicked := hpc5
          rw [if_neg (by omega)] at hpk
          refine t3_picked hSplit hTriv hNt hx hrows ih hI hnc hpk ha5 hl hT5 ?_ hs hloop
          rw [hdx5, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg hv0]
        · obtain rfl : pc5 = dA3 kFinish := hpc5
          rw [if_pos (by rcases nextSpec_range hns2 (by omega) with h | h <;> omega)] at hpk
          rw [loop_none hpk] at hloop
          exact hfin d5 ha5 (Option.some.inj hloop).symm

end

end Track3.Refine
