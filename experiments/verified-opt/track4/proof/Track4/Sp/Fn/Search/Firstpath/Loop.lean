import Track4.Sp.Fn.Search.Firstpath.Vertex
import Track4.Sp.Fn.Search.Emit

/-!
# `firstpathnode0`: the child loop (index 147 to 243 or 285)

* `swR`, `swE`: the sweep `firstpathnode0` runs and the words it emits (`sweepEmFirst`).
* `sw_done`, `sw_unw`, `swE_done`, `swE_unw`, `swR_none`, `swE_none`: one step of each.
* `loop_proc`: by induction on the sweep's fuel `c` (with `n < c + tv`, so the fuel never runs
  out): from the loop head at 147 with cursor `tv`, the loop ends at 243 when the sweep returns
  `.done` (statics at its state, `ebp` its orbit index) or at the epilogue 285 when it returns
  `.unwind tg sh` (`eax = tg`, `needshortprune = sh`); the output gains the sweep's words.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (OutState)

/-- The sweep of `firstpathnode0` (`node true`'s, with the child's node fuel). -/
abbrev swR {n : Nat} (ctx : Hex.SparseGraph n) (level ncv tc tv1 c : Nat)
    (cur : Option Nat) (cl : VSet n) (idx : Nat) (s' : Search n) :
    Hex.GraphIso.Nauty.Exit × Nat × Search n :=
  Hex.GraphIso.Nauty.Generic.sweep true (Hex.GraphIso.Nauty.Sparse.Graph.ofGraph ctx) nautyInf 100
    (nodeFuel n (level + 1)) c level ncv tc tv1 cur cl idx s'

/-- The words the sweep emits. -/
abbrev swE {n : Nat} (ctx : Hex.SparseGraph n) (level ncv tc tv1 c : Nat)
    (cur : Option Nat) (cl : VSet n) (s' : Search n) : List Int :=
  Track4SpEmit.sweepEmFirst (emWords ctx) ctx level ncv tc tv1 c cur cl s'

section pure
variable {n : Nat} (ctx : Hex.SparseGraph n) (level ncv tc tv1 c tv : Nat) (cl : VSet n)
  (idx : Nat) (s' : Search n)

theorem sw_done (h : (fcR ctx level ncv tc tv1 tv cl s').1 = .done) :
    swR ctx level ncv tc tv1 (c + 1) (some tv) cl idx s' =
      swR ctx level ncv tc tv1 c ((fcR ctx level ncv tc tv1 tv cl s').2.1.nextElem (some tv))
        (fcR ctx level ncv tc tv1 tv cl s').2.1
        (if (fcR ctx level ncv tc tv1 tv cl s').2.2.orbits[tv]! == tv1 then idx + 1 else idx)
        (fcR ctx level ncv tc tv1 tv cl s').2.2 := by
  dsimp only [swR, fcR] at h ⊢
  rw [Track4SpSweep.sweep_true_some]
  have e : Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s' =
      (.done, (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.1,
        (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.2) := by
    rw [← h]
  conv => lhs; rw [e]

theorem sw_unw {tg : Nat} {sh : Bool} (h : (fcR ctx level ncv tc tv1 tv cl s').1 = .unwind tg sh) :
    swR ctx level ncv tc tv1 (c + 1) (some tv) cl idx s' =
      (.unwind tg sh, idx, (fcR ctx level ncv tc tv1 tv cl s').2.2) := by
  dsimp only [swR, fcR] at h ⊢
  rw [Track4SpSweep.sweep_true_some]
  have e : Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s' =
      (.unwind tg sh, (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.1,
        (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.2) := by
    rw [← h]
  conv => lhs; rw [e]

theorem swE_done (h : (fcR ctx level ncv tc tv1 tv cl s').1 = .done) :
    swE ctx level ncv tc tv1 (c + 1) (some tv) cl s' =
      vEm ctx level ncv tc tv1 tv s' ++
        swE ctx level ncv tc tv1 c ((fcR ctx level ncv tc tv1 tv cl s').2.1.nextElem (some tv))
          (fcR ctx level ncv tc tv1 tv cl s').2.1 (fcR ctx level ncv tc tv1 tv cl s').2.2 := by
  dsimp only [swE, fcR, vEm] at h ⊢
  rw [Track4SpEmit.sweepEmFirst]
  have e : Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s' =
      (.done, (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.1,
        (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.2) := by
    rw [← h]
  conv => lhs; rw [e]

theorem swE_unw {tg : Nat} {sh : Bool} (h : (fcR ctx level ncv tc tv1 tv cl s').1 = .unwind tg sh) :
    swE ctx level ncv tc tv1 (c + 1) (some tv) cl s' = vEm ctx level ncv tc tv1 tv s' := by
  dsimp only [swE, fcR, vEm] at h ⊢
  rw [Track4SpEmit.sweepEmFirst]
  have e : Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s' =
      (.unwind tg sh, (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.1,
        (Track4SpSweep.firstChild ctx nautyInf 100 (nodeFuel n (level + 1)) level ncv tc tv1 tv cl s').2.2) := by
    rw [← h]
  conv => lhs; rw [e]
  simp only [List.append_nil]

theorem swR_none : swR ctx level ncv tc tv1 c none cl idx s' = (.done, idx, s') := by
  dsimp only [swR]; rw [Track4SpSweep.sweep_true_none]

theorem swE_none : swE ctx level ncv tc tv1 c none cl s' = [] := by
  dsimp only [swE]; cases c <;> rw [Track4SpEmit.sweepEmFirst]

end pure

theorem ite_beq_nat {α : Type} (a b : Nat) (x y : α) :
    (if (a == b) = true then x else y) = (if a = b then x else y) := by
  simp only [beq_iff_eq]

theorem dl_app (O : List UInt8) (a b : List Int) :
    O ++ decimalLines a ++ decimalLines b = O ++ decimalLines (a ++ b) := by
  simp only [decimalLines, List.flatMap_append, List.append_assoc]

set_option maxHeartbeats 8000000 in
/-- **The child loop** (index 147 to 243 or 285), by induction on the sweep's fuel. -/
theorem loop_proc (dR : Nat) (E : Env) {n k : Nat} (G : Hex.GraphIso.Sparse.Colored n k) (S : SLoc)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (R : Mem 64 → Prop)
    (Gp : Proc → Prop)
    (hD : E.D = nodeStack n level dR) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (hlab : E.t.regs.rdi.toBitVec = S.lab) (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (htc0 : 0 ≤ tc) (h1 : 1 ≤ level) (htv1 : tv1 < n)
    (hN : NodesAt dR G S (level + 1)) :
    ∀ (c tv : Nat) (cl : VSet n) (s' : Search n) (idx : Nat) (O : List UInt8) (os : OS)
      (s : MachineData),
    n < c + tv → idx + c ≤ n + 1 →
    Track4SpSweep.SweepOkFirst G level ncv tc.toNat tv1 cl (some tv) s' →
    AtHead E S (ctxOf G) (tv == tv1) false chain0 level ncv tc tv1 tcsz
      (OutState os.out O ⋆ R) tv cl s' idx s → Tabs s →
    (∀ os1 s1, (swR (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl idx s').1 = .done →
      os1.stdin = os.stdin →
      (∃ x cl', AtHead E S (ctxOf G) false false chain0 level ncv tc tv1 tcsz
        (OutState os1.out (O ++ decimalLines (swE (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl s'))
          ⋆ R) x cl'
        (swR (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl idx s').2.2
        (swR (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl idx s').2.1 s1) → Tabs s1 →
      Eventually (Proc.step sparseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 243)⟩, os1, none⟩) →
    (∀ os1 s1 tg sh, (swR (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl idx s').1 = .unwind tg sh →
      os1.stdin = os.stdin →
      (∃ x cl' idx', AtRet E S (ctxOf G) chain0 level ncv tc tv1 tcsz
        (OutState os1.out (O ++ decimalLines (swE (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl s'))
          ⋆ R) x cl'
        (swR (ctxOf G) level ncv tc.toNat tv1 c (some tv) cl idx s').2.2 sh idx' (tg : Int) s1) →
      Tabs s1 →
      Eventually (Proc.step sparseImage) Gp
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 285)⟩, os1, none⟩) →
    Eventually (Proc.step sparseImage) Gp
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 147)⟩, os, none⟩ := by
  have hED144 : 144 ≤ E.D := by rw [hD]; simp only [nodeStack, nodeK]; omega
  intro c
  induction c with
  | zero =>
    intro tv cl s' idx O os s hc _ hsw
    have := (Track4SpSweep.SweepOkFirst.pos hsw).1
    omega
  | succ c ih =>
    intro tv cl s' idx O os s hc hidx hsw hA hT kexit kunw
    have htv := (Track4SpSweep.SweepOkFirst.pos hsw).1
    have htv1' := Track4SpSweep.SweepOkFirst.ge_tv1 hsw
    refine vertex_proc dR E G S chain0 level ncv tc tv1 tcsz O R tv cl s' idx s os Gp hD hED' hal
      hlab hptn hrdx htc0 h1 htv1 hN hsw hA hT ?_ ?_
    · intro os1 s1 hd hstd hM hT1
      rw [sw_done _ _ _ _ _ _ _ _ _ _ hd, ite_beq_nat] at kexit kunw
      rw [swE_done _ _ _ _ _ _ _ _ _ hd] at kexit kunw
      have hS : S.Ok n := by
        obtain ⟨⟨b, chain, -, -, -, -, -, hB, -⟩, -⟩ := hM
        have h : s1.dmem =⋆ NautyStatics S (ctxOf G) _ false false chain ⋆
            (Heap ⋆ (OutState os1.out (O ++ decimalLines (vEm (ctxOf G) level ncv tc.toNat tv1 tv s'))
              ⋆ R) ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
          fp_conv (by ac_rfl) (hB : s1.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
        exact (NautyStatics.open h).2.1
      have hsw' : Track4SpSweep.SweepOkFirst G level ncv tc.toNat tv1
          (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.1
          ((fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.1.nextElem (some tv))
          (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2 :=
        Track4SpSweep.sweepOkFirst_next hS.n0 (by show n + 2 < 2000000002; have := hS.nlt; omega) hsw
          (ctxOf G) rfl (nodeFuel n (level + 1)) hd
      refine adv_proc E S (ctxOf G) false false chain0 level ncv tc tv1 tcsz _ tv
        (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.1
        (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2 idx s1 os1 Gp hED144 hED' hal htv htv1
        (by omega) hM hT1 ?_ ?_
      · intro v s2 hv hH hT2
        rw [hv] at kexit kunw hsw'
        have hvlt : tv + 1 ≤ v := (Hex.GraphIso.Nauty.VSet.nextElem_some hv).2.1
        have hpre : (v == tv1) = false := by simp only [beq_eq_false_iff_ne]; omega
        have hH' : AtHead E S (ctxOf G) (v == tv1) false chain0 level ncv tc tv1 tcsz
            (OutState os1.out (O ++ decimalLines (vEm (ctxOf G) level ncv tc.toNat tv1 tv s')) ⋆ R) v
            (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.1
            (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2
            (if (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2.orbits[tv]! = tv1 then idx + 1
              else idx) s2 := by
          rw [hpre]; exact hH
        refine ih v _ _ (if (fcR (ctxOf G) level ncv tc.toNat tv1 tv cl s').2.2.orbits[tv]! = tv1
            then idx + 1 else idx) (O ++ decimalLines (vEm (ctxOf G) level ncv tc.toNat tv1 tv s')) os1 s2
          (by omega) (by split <;> omega) hsw' hH' hT2 ?_ ?_
        · intro os2 s3 hd2 hstd2 hH2 hT3
          rw [dl_app] at hH2
          exact kexit os2 s3 hd2 (hstd2.trans hstd) hH2 hT3
        · intro os2 s3 tg sh hu2 hstd2 hR2 hT3
          rw [dl_app] at hR2
          exact kunw os2 s3 tg sh hu2 (hstd2.trans hstd) hR2 hT3
      · intro s2 hv hH hT2
        rw [hv, swR_none, swE_none, List.append_nil] at kexit
        exact kexit os1 s2 rfl hstd (by obtain ⟨x, hx⟩ := hH; exact ⟨x, _, hx⟩) hT2
    · intro os1 s1 tg sh hu hstd hR hT1
      rw [sw_unw _ _ _ _ _ _ _ _ _ _ hu, swE_unw _ _ _ _ _ _ _ _ _ hu] at kunw
      exact kunw os1 s1 tg sh rfl hstd ⟨tv, cl, idx, hR⟩ hT1

end Track4.Sp.Search.Firstpath
