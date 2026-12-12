import Track4.Fn.Refine1.Loop

/-!
# `refine1` (naugraph.c, `m = 1`)

The dense ELF's `refine1` (chunk049, `0x4087e0`) meets `RefineC.RefineContract` for `M = 1`:
from `initSt lab ptn active numcells` to HexGraphIso's `refine ctx level lab ptn active
numcells`, with `invarproc` NULL. The parts are in `Track4/Fn/Refine1/`:

* `Prologue*`: the pushes, the frame, the two DYNALLOC1 blocks (`free`, `nauty_zalloc`; the
  `alloc_error` branches are not taken since `nauty_zalloc` returns a nonzero pointer);
* `Head*`: the loop test and the choice of the splitter (`nextelement`);
* `Trivial*`: the pass for a singleton splitter;
* `NtWs`, `NtSetup`, `NtCell`, `Count*`, `Place*`: the nontrivial pass (the splitter set, the
  cell loop, the counts and `memset`s, the placement);
* `Loop`: the loop by induction on the fuel; `Exit`: the epilogue.
-/

namespace Track4.Fn.Refine1

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.NautyState Track4.Dense Track4.RefineC
open Hex.GraphIso.Nauty (VSet)

/-- `refine1`'s entry in the dense image (`chunk049`'s index 0, `0x4087e0`). -/
noncomputable def denseRefine1 : Int64 := denseProg.toExecutable.addrOf 8316

theorem denseRefine1_eq : denseRefine1 = A049 0 := (A049_dense 0 (by omega)).symm

set_option maxHeartbeats 4000000 in
/-- **`refine1`'s dense contract** (`M = 1`, at least 248 bytes of stack). -/
theorem dense_refine1_spec (d : Nat) (hd : 248 ≤ d) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n)
    (g : BitVec 64) (gw : Nat → BitVec 64) (M : Nat) (hM : M = 1) (pl pp : BitVec 64)
    (level : Nat) (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n)
    (numcells : Nat) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64) :
    RefineC.RefineContract denseRefine1 d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn
      active numcells dnSz dn R ra := by
  subst hM
  intro os t hpre
  have hlt : d < 2 ^ 64 := by
    have hc := hpre.1.2.2
    simp only [Reserve] at hc
    exact Pro.owned_lt (bs := Int.toBytes 8 ra.toBitVec.toInt)
      (by rw [← List.length_pos_iff, Int.toBytes_length]; omega) hc
  have hal0 := hpre.1.1
  rw [denseRefine1_eq]
  refine Pro.prologue_spec d ctx g gw pl pp level pnc pcnt pact pcode lab ptn active numcells
    dnSz dn R ra os t _ hd hpre ?_
  intro E s pc hE hok hst
  obtain ⟨hctx, hgw, hg, hpl, hpp, hpnc, hpcnt, hpact, hpcode, hlev, ht, hra, hrest, hdnSz,
    hdn⟩ := hE
  subst hctx hgw hg hpl hpp hpnc hpcnt hpact hpcode hlev ht hra hdnSz hdn
  have hal : E.r.toNat % 16 = 8 := hal0
  have hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ (Reserve 24 (E.a - 8#64) ⋆
      (Reserve (d - 248) (E.a - 32#64) ⋆ (Heap ⋆ (Junk ⋆ R)))) := by
    rw [hrest, Pro.res248 E.a d hd hlt]; simp only [sep_assoc]
  have hloop : Eventually (step1 denseProg.toExecutable)
      (Loop.LoopEnd E (Hex.GraphIso.Nauty.refineLoop E.ctx E.level (4 * n + 8)
        (initSt lab ptn active numcells))) ⟨s, pc⟩ := by
    rcases hst with ⟨rfl, hh⟩ | ⟨rfl, hge, hx⟩
    · exact Loop.main_loop E hR hal hok _ _ s (NautyVerified.Spec.refineFuel_lt_init _) hh
    · rw [NautyVerified.Spec.refineLoop_stop E.ctx E.level _ (Or.inl (by
        show ¬ numcells < n; omega))]
      exact .done _ ⟨rfl, hx⟩
  have hrun := eventually_trans _ _ _ _ hloop (fun m hm => by
    obtain ⟨hpc, hx⟩ := hm
    obtain ⟨dm, pcm⟩ := m
    simp only at hpc; subst hpc
    exact Loop.exit_dense E hok _ dm hx)
  rw [← denseImage_exe] at hrun
  refine lift hrun ?_
  rintro ⟨d', pc'⟩ ⟨hpc, h1, h2, h3, h4, w, b, hact, hm⟩
  refine .done _ ⟨rfl, hpc, rfl, h1, h2, h3, ?_⟩
  have hrows : ∀ u < n, NautyVerified.Spec.SetRep (fun x => E.gw (1 * u + x)) 1 E.ctx.g[u]! :=
    hok.rows
  exact Loop.exit_mem E d (by omega) hlt R hrest _ w b _ _ hrows hact hm

end Track4.Fn.Refine1
