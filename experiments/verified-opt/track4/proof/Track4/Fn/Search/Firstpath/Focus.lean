import Track4.Fn.Search.Firstpath.Refproc

/-!
# The statics, focused on one array

`firstpathnode0` stores into nauty.c's `firstcode`, `firsttc` (and, on the leaf path, the other
arrays). `statics_fc` / `statics_tc` cut `NautyStatics` into the array's `n + 2` cells and the
rest (`FCRest`, `TCRest`), which reads no other field of `st` than the ones it names, so
`{st with firstcode := …}` (`{st with firsttc := …}`) has the same rest by `rfl`.

* `statics_fc_store`, `statics_tc_store`: a store into the array.
* `statics_fc_load`, `statics_tc_load`: a load.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Search.Firstpath

open Track4.NautyState Track4.Dense
open Hex.GraphIso.Nauty (Search VSet)

/-- Everything `NautyStatics` holds besides the cells of `firstcode`. -/
def FCRest {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      Owned (2 * (S.capFC - (n + 2))) (cellAddr 2 S.pFC (n + 2)) ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
      CanongAt S.canong S.M st.canong st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      GraphAt S.g S.M S.gw ctx.g) ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))

/-- Everything `NautyStatics` holds besides the cells of `firsttc`. -/
def TCRest {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    ((CellsAt 4 S.lab (arrInt st.lab) n ⋆ CellsAt 4 S.ptn (arrInt st.ptn) n ⋆
      CellsAt 4 S.orbits (arrInt st.orbits) n ⋆
      SetCap S.pA S.M S.capA st.active ⋆ SetCap S.pF S.M S.capF st.fixedpts ⋆
      (fun m => ∃ vs, ArrCap 4 S.pWP vs n S.capWP m) ⋆
      ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
      ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
      ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
      Owned (4 * (S.capTC - (n + 2))) (cellAddr 4 S.pTC (n + 2)) ⋆
      CanongAt S.canong S.M st.canong st.samerows ⋆
      AutosAt S.ws S.M S.capD st.autos ⋆
      GraphAt S.g S.M S.gw ctx.g) ⋆ (WorkAt S ⋆ TcChainAt S.M chain)))

section
variable {n : Nat} {S : SLoc} {ctx : Hex.GraphIso.Nauty.Ctx n} {st : Search n} {pre nsp : Bool}
  {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}

theorem statics_fc :
    (m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) ↔ SInv st ∧ S.Ok n ∧
      m =⋆ CellsAt 2 S.pFC (arrInt st.firstcode) (n + 2) ⋆ (FCRest S ctx st pre nsp chain ⋆ R) := by
  unfold NautyStatics
  rw [sep_pure, sep_pure]
  have e : (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
      CellsAt 2 S.pFC (arrInt st.firstcode) (n + 2) ⋆ (FCRest S ctx st pre nsp chain ⋆ R) := by
    unfold ArraysAt FCRest
    rw [show ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC = _ from rfl]
    unfold ArrCap
    ac_rfl
  rw [e]

theorem statics_tc :
    (m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) ↔ SInv st ∧ S.Ok n ∧
      m =⋆ CellsAt 4 S.pTC (intsZ st.firsttc) (n + 2) ⋆ (TCRest S ctx st pre nsp chain ⋆ R) := by
  unfold NautyStatics
  rw [sep_pure, sep_pure]
  have e : (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) ⋆ R =
      CellsAt 4 S.pTC (intsZ st.firsttc) (n + 2) ⋆ (TCRest S ctx st pre nsp chain ⋆ R) := by
    unfold ArraysAt TCRest
    conv => lhs; rw [show ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC =
      (CellsAt 4 S.pTC (intsZ st.firsttc) (n + 2) ⋆
        Owned (4 * (S.capTC - (n + 2))) (cellAddr 4 S.pTC (n + 2))) from rfl]
    ac_rfl
  rw [e]

theorem statics_fc_load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 2 (arrInt st.firstcode i)).At (cellAddr 2 S.pFC i)) ⋆ F :=
  CellsAt.load (statics_fc.1 h).2.2 hi

theorem statics_tc_load (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 (intsZ st.firsttc i)).At (cellAddr 4 S.pTC i)) ⋆ F :=
  CellsAt.load (statics_tc.1 h).2.2 hi

/-- `arrInt` of an updated array. -/
theorem arrInt_set! (o : Array Nat) {i : Nat} (hi : i < o.size) (v : Nat) :
    arrInt (o.set! i v) = upd (arrInt o) i (v : Int) := by
  funext j
  simp only [arrInt, upd]
  by_cases h : j = i
  · subst h; rw [Array.getElem!_set!_self _ _ _ hi]; simp
  · rw [if_neg h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

/-- `intsZ` of an updated array. -/
theorem intsZ_set (o : Array Int) {i : Nat} (hi : i < o.size) (v : Int) :
    intsZ (o.set! i v) = upd (intsZ o) i v := by
  funext j
  simp only [intsZ, upd]
  by_cases h : j = i
  · subst h; rw [Array.getElem!_set!_self _ _ _ hi]; simp
  · rw [if_neg h, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]

theorem statics_fc_store (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) (v : Nat) (hs : SInv { st with firstcode := st.firstcode.set! i v }) :
    m.storeInt (cellAddr 2 S.pFC i) 2 (v : Int) =⋆
      NautyStatics S ctx { st with firstcode := st.firstcode.set! i v } pre nsp chain ⋆ R := by
  obtain ⟨hs0, hok, h'⟩ := statics_fc.1 h
  have h2 := CellsAt.store h' hi (v : Int)
  rw [← arrInt_set! _ (by rw [hs0.firstcodeSize]; exact hi)] at h2
  exact statics_fc.2 ⟨hs, hok, h2⟩

theorem statics_tc_store (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) {i : Nat}
    (hi : i < n + 2) (v : Int) (hs : SInv { st with firsttc := st.firsttc.set! i v }) :
    m.storeInt (cellAddr 4 S.pTC i) 4 v =⋆
      NautyStatics S ctx { st with firsttc := st.firsttc.set! i v } pre nsp chain ⋆ R := by
  obtain ⟨hs0, hok, h'⟩ := statics_tc.1 h
  have h2 := CellsAt.store h' hi v
  rw [← intsZ_set _ (by rw [hs0.firsttcSize]; exact hi)] at h2
  exact statics_tc.2 ⟨hs, hok, h2⟩

end

end Track4.Search.Firstpath
