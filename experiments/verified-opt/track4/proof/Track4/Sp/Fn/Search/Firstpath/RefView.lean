import Track4.Sp.Fn.Search.Firstpath.Refcall
import Track4.Sp.Fn.Search.SInv
import Track4.Sp.Fn.Doref.Frame

/-!
# The statics as `doref` sees them

`doref`'s precondition (`sparse_doref_spec`) asks for `refine`'s memory (`RefineMem`: the graph,
`lab`, `ptn`, `*numcells`, `count` (`workperm`), `active`, naugraph.c's statics) and nautil.c's
statics. `statics_ref` cuts them out of `NautyStatics`; `RefQ` is what remains (it does not
mention `lab`, `ptn` or `active`). `statics_unref` puts them back, for a state whose `lab`, `ptn`
and `active` are new.

* `setCap_eq`, `wp_eq`: a `SetCap`/`ArrCap` block as its first part and an owned tail.
* `frame3`: the frame's slots `nc`, `qinv`, `rcode` (`doref`'s `&numcells`, `&qinvar`, `&code`)
  and the other slots.
-/

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.RefineC
open Hex.GraphIso.Nauty (VSet)
open NautyVerified.Spec (SetRep)
open Track4.SparseDispatch (NausparseAt)

theorem setCap_eq {n : Nat} (p : BitVec 64) (M cap : Nat) (s : VSet n) :
    SetCap p M cap s = SetAt p M s ⋆ Owned (8 * (cap - M)) (cellAddr 8 p M) := by
  funext m
  apply propext
  show (∃ ws, SetRep ws M s ∧ (CellsAt 8 p (words ws) M ⋆ _) m) ↔ _
  constructor
  · rintro ⟨ws, hr, m1, m2, hu, hd, h1, h2⟩
    exact ⟨m1, m2, hu, hd, ⟨ws, hr, h1⟩, h2⟩
  · rintro ⟨m1, m2, hu, hd, ⟨ws, hr, h1⟩, h2⟩
    exact ⟨ws, hr, m1, m2, hu, hd, h1, h2⟩

theorem wp_eq (p : BitVec 64) (n cap : Nat) (hn : 4 * n ≤ 2 ^ 64) :
    (fun m => ∃ vs, ArrCap 4 p vs n cap m) =
      Owned (4 * n) p ⋆ Owned (4 * (cap - n)) (cellAddr 4 p n) := by
  funext m
  apply propext
  constructor
  · rintro ⟨vs, m1, m2, hu, hd, h1, h2⟩
    exact ⟨m1, m2, hu, hd, CellsAt.owned 4 p vs n m1 hn h1, h2⟩
  · rintro ⟨m1, m2, hu, hd, h1, h2⟩
    obtain ⟨vs, hv⟩ := CellsAt.of_owned 4 p n m1 hn h1
    exact ⟨vs, m1, m2, hu, hd, hv, h2⟩

/-- What `refine` (inside `doref`) reads and writes of the statics, holding `lab`, `ptn` and
`active`; `count` is `workperm`'s first `n` ints. -/
def RefV {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (lab ptn : Array Nat)
    (active : VSet n) : Mem 64 → Prop :=
  SgAt S.g S.gl ctx ⋆ (CellsAt 4 S.lab (arrInt lab) n ⋆ (CellsAt 4 S.ptn (arrInt ptn) n ⋆
    (Owned (4 * n) S.pWP ⋆ (SetAt S.pA S.M active ⋆ (NausparseAt S.capD (ptr S.ws) ⋆ NautilAt)))))

/-- The rest of the statics. -/
def RefQ {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n) (pre nsp : Bool)
    (chain : List TcNode) : Mem 64 → Prop :=
  BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆
    (Owned (8 * (S.capA - S.M)) (cellAddr 8 S.pA S.M) ⋆
    (Owned (4 * (S.capWP - n)) (cellAddr 4 S.pWP n) ⋆
    (CellsAt 4 S.orbits (arrInt st.orbits) n ⋆ (SetCap S.pF S.M S.capF st.fixedpts ⋆
    (ArrCap 4 S.pFL (arrInt st.firstlab) n S.capFL ⋆ (ArrCap 4 S.pCL (arrInt st.canonlab) n S.capCL ⋆
    (ArrCap 2 S.pFC (arrInt st.firstcode) (n + 2) S.capFC ⋆
    (ArrCap 2 S.pCC (arrInt st.canoncode) (n + 2) S.capCC ⋆
    (ArrCap 4 S.pTC (intsZ st.firsttc) (n + 2) S.capTC ⋆
    (CanonAt S.canong S.cl ctx st.canong.toRows st.samerows ⋆
    (AutosAt S.ws S.M S.capD st.autos ⋆ TcChainAt S.M chain))))))))))))

theorem statics_eq {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (pre nsp : Bool) (chain : List TcNode) (hn : 4 * n ≤ 2 ^ 64) :
    (BssAt S n st nsp (chainHead chain) ⋆ (StatsAt S.stats st pre ⋆ (ArraysAt S ctx st ⋆
      (WorkAt S ⋆ TcChainAt S.M chain)))) =
      (RefV S ctx st.lab st.ptn st.active ⋆ RefQ S ctx st pre nsp chain) := by
  unfold ArraysAt WorkAt RefV RefQ
  rw [setCap_eq S.pA, wp_eq S.pWP n S.capWP hn]
  ac_rfl

/-- **The statics, cut for `doref`.** -/
theorem statics_ref {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ NautyStatics S ctx st pre nsp chain ⋆ R) :
    SInv st ∧ S.Ok n ∧
      m =⋆ RefV S ctx st.lab st.ptn st.active ⋆ (RefQ S ctx st pre nsp chain ⋆ R) := by
  obtain ⟨m1, m2, hu, hd, ⟨hi, hok, h1⟩, h2⟩ := h
  have hn : 4 * n ≤ 2 ^ 64 := by have := hok.nlt; omega
  rw [statics_eq S ctx st pre nsp chain hn] at h1
  refine ⟨hi, hok, ?_⟩
  rw [← sep_assoc]
  exact ⟨m1, m2, hu, hd, h1, h2⟩

/-- **The statics back**, with new `lab`, `ptn`, `active`. -/
theorem statics_unref {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {st : Search n}
    {pre nsp : Bool} {chain : List TcNode} {R : Mem 64 → Prop} {m : Mem 64}
    (lab ptn : Array Nat) (active : VSet n)
    (hi : SInv { st with lab := lab, ptn := ptn, active := active }) (hok : S.Ok n)
    (h : m =⋆ RefV S ctx lab ptn active ⋆ (RefQ S ctx st pre nsp chain ⋆ R)) :
    m =⋆ NautyStatics S ctx { st with lab := lab, ptn := ptn, active := active } pre nsp chain ⋆ R := by
  have hn : 4 * n ≤ 2 ^ 64 := by have := hok.nlt; omega
  rw [← sep_assoc] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  refine ⟨m1, m2, hu, hd, ⟨hi, hok, ?_⟩, h2⟩
  rw [statics_eq S ctx _ pre nsp chain hn]
  exact h1

/-! ## The three slots `doref` writes -/

/-- The frame slots other than `nc`, `qinv`, `rcode`. -/
abbrev FP.rest3 : List FP := ((FP.all.erase .nc).erase .qinv).erase .rcode

theorem frame3 (a : BitVec 64) (b : FP → Int) :
    (frameR a).At b = cell 4 (a + 60#64) (b .nc) ⋆ (cell 4 (a + 72#64) (b .qinv) ⋆
      (cell 4 (a + 76#64) (b .rcode) ⋆ (frameR a).cells FP.rest3 b)) := by
  rw [Region.At, show (frameR a).all = FP.all from rfl, (frameR a).cells_focus b (f := .nc) (show FP.nc ∈ FP.all by decide)
      (show FP.all.Nodup by decide),
    (frameR a).cells_focus b (f := .qinv) (show FP.qinv ∈ FP.all.erase .nc by decide)
      (show (FP.all.erase .nc).Nodup by decide),
    (frameR a).cells_focus b (f := .rcode) (show FP.rcode ∈ (FP.all.erase .nc).erase .qinv by decide)
      (show ((FP.all.erase .nc).erase .qinv).Nodup by decide)]
  rfl

theorem rest3_congr (a : BitVec 64) (b : FP → Int) (x y z : Int) :
    (frameR a).cells FP.rest3 (setF (setF (setF b .nc x) .qinv y) .rcode z) =
      (frameR a).cells FP.rest3 b :=
  Region.cells_congr _ fun f hf => by
    have h1 : f ≠ .nc ∧ f ≠ .qinv ∧ f ≠ .rcode := by revert f; decide
    rw [setF_ne _ _ h1.2.2, setF_ne _ _ h1.2.1, setF_ne _ _ h1.1]

end Track4.Sp.Search.Firstpath
