import NautyVerified.Proofs.RefineCore.Scan
import NautyVerified.Proofs.RefineCore.Workset
import NautyVerified.Proofs.RefineCore.TrivBnd
import NautyVerified.Proofs.RefineTrivial.HexList
import NautyVerified.Spec.RefineFuel

/-!
# One iteration of the main loop against HexGraphIso

`step_sim`: on a model state holding a refinement state `st` (`Inv`: `Corr`, the list of
cells in `count`, each cell's end in `posp`, and the bounds `refine` keeps), one iteration
of the model's main loop for the splitter `pickSplit` chooses is HexGraphIso's `refineStep`,
and keeps `Inv`. The passes are `RefineTrivial.run_refineTrivial` and
`RefineCells.run_refineNontrivial`, on the cut contents (which are the contents, by the
bounds), and their results cut back are again the results.
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd PospI cvOf delElt setRep_delElt mash_lt')
open NautyVerified.Proofs.Refine.CellList (ListOk Start IsEnd)

/-- The facts about the inputs that hold throughout. -/
structure Glob {n : Nat} (ctx : Ctx n) (level : Nat) (P : Par) : Prop where
  hn : P.n = n
  hl : P.level = (level : Int)
  lv : level < 2 ^ 31
  m31 : 64 * P.m < 2 ^ 31
  n0 : 0 < n
  n30 : n < 2 ^ 30
  nM : n ≤ 64 * P.m
  g : ∀ v < n, SetRep (fun k => P.g (v * P.m + k)) P.m ctx.g[v]!

/-- The main loop's invariant. -/
structure Inv {n : Nat} (P : Par) (level : Nat) (s : St) (st : RefineSt n) : Prop where
  corr : Corr P.m s st
  list : ListOk (cvOf s.count) st.ptn level n
  posp : PospI s.posp st.ptn level n
  ok : StOk n level st
  small : ∀ i < n, st.ptn[i]! < 2 ^ 31
  hint : st.hint < n
  maxpos : st.maxpos < n

/-! ## Cut contents -/

theorem wrap32_nat {v : Nat} (h : v < 2 ^ 31) : wrap32 (v : Int) = v :=
  wrap32_of (by omega) (by omega)

theorem cutI_eq {n : Nat} {f : Nat → Int} {A : Array Nat} (hf : ∀ i < n, f i = (A[i]! : Int))
    (hA : ∀ i < n, A[i]! < 2 ^ 31) : ∀ i < n, cutI n f i = (A[i]! : Int) := fun i hi => by
  simp only [cutI, ite_eq_left hi, hf i hi]; exact wrap32_nat (hA i hi)

theorem cut_list {n level : Nat} {c : Nat → Int} {ptn : Array Nat} (hn : n < 2 ^ 31)
    (h : ListOk (cvOf c) ptn level n) : ListOk (cvOf (cutI n c)) ptn level n :=
  CellList.Seg.congr_node h fun j _ h2 h3 => by
    have hj : j < n := by omega
    simp only [cvOf, cutI, ite_eq_left hj] at h2 h3 ⊢
    have : c j = ((c j).toNat : Int) := by omega
    rw [this, wrap32_nat (by omega)]

theorem cut_posp {n level : Nat} {p : Nat → Int} {ptn : Array Nat} (hs : ptn.size = n)
    (hn : n < 2 ^ 31) (h : PospI p ptn level n) : PospI (cutI n p) ptn level n := fun c hc hst => by
  obtain ⟨e, he, hie⟩ := h c hc hst
  have := hie.size
  refine ⟨e, ?_, hie⟩
  simp only [cutI, ite_eq_left hc, he]; exact wrap32_nat (by omega)

theorem rows_cut {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (G : Glob ctx level P) :
    ∀ v < n, SetRep (fun k => cutW (P.m * P.n) P.g (v * P.m + k)) P.m ctx.g[v]! := fun v hv =>
  setRep_ext (G.g v hv) fun k hk => by
    have : v * P.m + k < P.m * P.n := by
      rw [G.hn]
      calc v * P.m + k < v * P.m + P.m := by omega
        _ = (v + 1) * P.m := by rw [Nat.succ_mul]
        _ ≤ n * P.m := Nat.mul_le_mul_right _ hv
        _ = P.m * n := Nat.mul_comm _ _
    simp only [cutW, ite_eq_left this]

/-! ## The trivial pass -/

theorem trivial_sim {n : Nat} {ctx : Ctx n} {level split1 : Nat} {P : Par} (G : Glob ctx level P)
    {s : St} {st : RefineSt n} (hi : Inv P level s st) (hnc : st.numcells < n) (h1n : split1 < n)
    (hcode : st.longcode < 32768) :
    ∃ s', trivial P split1 s = some s' ∧ Inv P level s' (refineTrivial ctx level split1 st) := by
  have hn31 : n < 2 ^ 31 := by have := G.n30; omega
  have hc := hi.corr
  have hlab : ∀ i < n, st.lab[i]! < 2 ^ 31 := fun i hi' => by
    have := hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi'); omega
  have hr : RefineTrivial.Corr P.m
      ⟨cutI P.n s.lab, cutI P.n s.ptn, cutI P.n s.count, cutW P.m s.active, wrap32 s.numcells,
       wrap32 s.hint, s.longcode, cutI P.n s.posp⟩ st := by
    rw [G.hn]
    exact { lab := cutI_eq hc.lab hlab, ptn := cutI_eq hc.ptn hi.small,
            active := setRep_cutW hc.active,
            numcells := by simp only; rw [hc.numcells]; exact wrap32_nat (by omega),
            hint := by simp only; rw [hc.hint]; exact wrap32_nat (by have := hi.hint; omega),
            longcode := hc.longcode }
  obtain ⟨t, ht, htr, htl, htp⟩ := RefineTrivial.run_refineTrivial
    (P := ⟨P.n, P.m, P.level, split1, cutW (P.m * P.n) P.g⟩) G.hn G.hl rfl G.m31 G.n30
    (rows_cut G) hi.ok hnc h1n hcode hr
    (by rw [G.hn]; exact cut_list hn31 hi.list) (by rw [G.hn]; exact cut_posp hi.ok.ptnSize hn31 hi.posp)
  dsimp only at htr htl htp
  obtain ⟨b1, b2, b3, b4⟩ := refineTrivial_bnd ctx (split1 := split1) hi.ok hi.small G.lv hi.hint
  have hok' := refineTrivial_stOk (ctx := ctx) (split1 := split1) hi.ok
  have hlab' : ∀ i < n, (refineTrivial ctx level split1 st).lab[i]! < 2 ^ 31 := fun i hi' => by
    have := hok'.labOk i (by rw [hok'.labSize]; exact hi'); omega
  refine ⟨_, by simp only [trivial]; rw [ht], ?_⟩
  rw [G.hn]
  refine ⟨⟨cutI_eq htr.lab hlab', cutI_eq htr.ptn b1, setRep_cutW htr.active, ?_, ?_, ?_, htr.longcode⟩,
    cut_list hn31 htl, cut_posp hok'.ptnSize hn31 htp, hok', b1, b2, by rw [b3]; exact hi.maxpos⟩
  · simp only; rw [htr.numcells]; exact wrap32_nat (by have := G.n30; omega)
  · simp only; rw [htr.hint]; exact wrap32_nat (by omega)
  · simp only; rw [b3]; exact hc.maxpos

/-! ## The nontrivial pass -/

theorem nontrivial_sim {n : Nat} {ctx : Ctx n} {level split1 split2 : Nat} {P : Par}
    (G : Glob ctx level P) (hsym : NautyVerified.Proofs.Refine.GSymm ctx) {s : St}
    {st : RefineSt n} (hi : Inv P level s st)
    (hnc : st.numcells < n) (h12 : split1 < split2) (h2n : split2 < n) :
    ∃ s', nontrivial P split1 split2 s = some s' ∧
      Inv P level s' (refineNontrivial ctx level split1 split2 st) := by
  have hn31 : n < 2 ^ 31 := by have := G.n30; omega
  have hc := hi.corr
  have hlab : ∀ i < n, st.lab[i]! < 2 ^ 31 := fun i hi' => by
    have := hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi'); omega
  have hlabn : ∀ i < n, st.lab[i]! < n := fun i hi' => hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi')
  obtain ⟨hws, hwin, hwn, hwm⟩ := workset_sim (M := P.m) (w := s.workset) G.nM hc.lab hlabn
    (Nat.le_of_lt h12) h2n
  have hr : RefineCells.Corr P.m
      ⟨cutI P.n s.lab, cutI P.n s.ptn, cutI P.n s.count, cutI (P.n + 2) s.bucket,
       cutI P.n s.workperm, cutW P.m s.active, wrap32 s.numcells, wrap32 s.hint,
       wrap32 s.maxpos, RefineCells.mash s.longcode (split2 + 1 - split1), cutI P.n s.posp⟩
      { st with longcode := mash st.longcode (split2 - split1 + 1) } := by
    rw [G.hn]
    exact { lab := cutI_eq hc.lab hlab, ptn := cutI_eq hc.ptn hi.small,
            active := setRep_cutW hc.active,
            numcells := by simp only; rw [hc.numcells]; exact wrap32_nat (by omega),
            hint := by simp only; rw [hc.hint]; exact wrap32_nat (by have := hi.hint; omega),
            maxpos := by simp only; rw [hc.maxpos]; exact wrap32_nat (by have := hi.maxpos; omega),
            longcode := by simp only; rw [hc.longcode, show split2 + 1 - split1 = split2 - split1 + 1 by omega]; rfl }
  obtain ⟨c, hcr, hcc, hcl, hcp⟩ := RefineCells.run_refineNontrivial
    (P := ⟨P.n, P.m, lowNZ _ P.m 0, highNZ _ P.m P.m - lowNZ _ P.m 0, P.level,
      cutW (P.m * P.n) P.g, cutW P.m _⟩) G.hn G.hl G.lv G.m31 G.n30 (rows_cut G) hsym hws hwin hwn hwm
    hi.ok hnc h12 h2n hr
    (by rw [G.hn]; exact cut_list hn31 hi.list) (by rw [G.hn]; exact cut_posp hi.ok.ptnSize hn31 hi.posp)
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := RefineCells.refineNontrivial_bounds (ctx := ctx) hi.ok hi.small G.lv
    hnc hi.hint hi.maxpos h12 h2n
  have hlab' : ∀ i < n, (refineNontrivial ctx level split1 split2 st).lab[i]! < 2 ^ 31 := fun i hi' => by
    have := b0.labOk i (by rw [b0.labSize]; exact hi'); omega
  refine ⟨_, by simp only [nontrivial]; rw [hcr], ?_⟩
  rw [G.hn]
  refine ⟨⟨cutI_eq hcc.lab hlab', cutI_eq hcc.ptn b1, setRep_cutW hcc.active, ?_, ?_, ?_, hcc.longcode⟩,
    cut_list hn31 hcl, cut_posp b0.ptnSize hn31 hcp, b0, b1, b3, b4⟩
  · simp only; rw [hcc.numcells]; exact wrap32_nat (by have := G.n30; omega)
  · simp only; rw [hcc.hint]; exact wrap32_nat (by omega)
  · simp only; rw [hcc.maxpos]; exact wrap32_nat (by omega)

end NautyVerified.RefineCore
