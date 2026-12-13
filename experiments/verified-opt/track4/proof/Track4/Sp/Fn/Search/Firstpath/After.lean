import Track4.Sp.Fn.Search.Firstpath.RecProc
import Track4.Fn.Search.Firstpath.ShortPure

/-!
# `firstpathnode0`: after a child that did not unwind past the node (index 196 to 135)

* `after_proc`: the `needshortprune` test (`seg_nsp`), then `shortprune` (`sp_proc`) when it
  is set, then `recover` (`rec_proc`): `AtRet` at 196 to `AtMid` at 135 with the cell
  `if nsp then shortprune cl st else cl` and the state `recover nautyInf level st`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)

set_option maxHeartbeats 4000000 in
/-- `AtMid` only sees a state through `NautyStatics` and its orbits, which `Same` keeps. -/
theorem atMid_same {E : Env} {n : Nat} {S : SLoc} {ctx : Hex.SparseGraph n} {pre nsp : Bool}
    {chain0 : List TcNode} {level ncv : Nat} {tc : Int} {tv1 tcsz : Nat} {Z : Mem 64 → Prop}
    {tv : Nat} {cl : VSet n} {s t : Search n} {idx : Nat} {m : MachineData} (hs : Same s t)
    (h : AtMid E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl s idx m) :
    AtMid E S ctx pre nsp chain0 level ncv tc tv1 tcsz Z tv cl t idx m := by
  unfold AtMid AtHead at h ⊢
  simp only [NautyStatics_same hs] at h
  rw [hs.field (fun x => x.orbits[tv]!) (fun _ _ => rfl)]
  exact h

/-- **From the unwind test to the loop's advance** (index 196 to 135). -/
theorem after_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (chain0 : List TcNode) (level ncv : Nat) (tc : Int) (tv1 tcsz : Nat) (Z : Mem 64 → Prop)
    (tv : Nat) (cl : VSet n) (st : Search n) (nsp : Bool) (idx : Nat) (rv : Int)
    (s : MachineData) (os : OS) (G : Proc → Prop)
    (hED : 144 ≤ E.D) (hED' : E.D < 2 ^ 64) (hal : E.r.toNat % 16 = 8)
    (h1 : 1 ≤ level) (hl : level + 1 < 2 ^ 31) (htv : tv < n)
    (hptn : E.t.regs.rsi.toBitVec = S.ptn)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hK : nsp = true → 0 < st.autos.size)
    (hA : AtRet E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st nsp idx rv s) (hT : Tabs s)
    (hk : ∀ s1, AtMid E S ctx false false chain0 level ncv tc tv1 tcsz Z tv
        (if nsp then Hex.GraphIso.Nauty.shortprune cl st else cl)
        (Track4SpSweep.recoverP nautyInf level st) idx s1 → Tabs s1 →
      Eventually (Proc.step sparseImage) G
        ⟨⟨s1, (letI := chunk020_layout; chunk020.toExecutable.addrOf 135)⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G
      ⟨⟨s, (letI := chunk020_layout; chunk020.toExecutable.addrOf 196)⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, tw, hnd, hok, htake, hlen, hB, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
    htcsz, hrep, hnd2, hrsp, hdf, hr15, hr14, hrbx, hrbp, hr12, hr13, hrax⟩ := hA
  have hm : s.dmem =⋆ NautyStatics S ctx st false nsp chain ⋆
      (Heap ⋆ Z ⋆ ((frameR E.a).At b ⋆ Outer E)) :=
    fp_conv (by ac_rfl) (hB : s.dmem =⋆ (frameR E.a).At b ⋆ (Outer E ⋆ _))
  refine run020 (seg_nsp s S ctx st false nsp chain _ hm) hT ?_
  rintro ⟨t1, pc1⟩ ⟨hpc, g1, g2, g3, g4, g5, g6, g7, g8, g9, gm⟩ hT1
  simp only at hpc g1 g2 g3 g4 g5 g6 g7 g8 g9 gm hT1
  subst hpc
  have hB1 : Body E b (NautyStatics S ctx st false nsp chain ⋆ (Heap ⋆ Z)) t1 := by
    unfold Body; rw [gm]; exact hB
  have hA1 : AtRet E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st nsp idx rv t1 :=
    ⟨b, chain, nd, tw, hnd, hok, htake, hlen, hB1, hsv, hbnc, hbtc, hbv8, hblab, hblv, hbtc',
      htcsz, hrep, hnd2, by rw [g1]; exact hrsp, by rw [g2]; exact hdf, by rw [g9]; exact hr15,
      by rw [g8]; exact hr14, by rw [g4]; exact hrbx, by rw [g5]; exact hrbp,
      by rw [g6]; exact hr12, by rw [g7]; exact hr13, by rw [g3]; exact hrax⟩
  cases nsp with
  | false =>
    exact rec_proc E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st idx t1 os G h1 hl htv hptn hrdx
      ⟨rv, hA1⟩ hT1 fun s1 h hT => hk s1 (atMid_same (Track4SpSweep.recoverP_same nautyInf level st) h) hT
  | true =>
    have e : (if true = true then Hex.GraphIso.Nauty.shortprune cl st else cl) =
        cl.inter st.autos[st.autos.size - 1]!.2 := by
      rw [if_pos rfl, Track4SpSweep.shortprune_last (hK rfl)]
    rw [e] at hk
    exact sp_proc E S ctx chain0 level ncv tc tv1 tcsz Z tv cl st idx rv t1 os G hED hED' hal
      (hK rfl) hA1 hT1 fun s2 hR hT2 =>
        rec_proc E S ctx chain0 level ncv tc tv1 tcsz Z tv _ st idx s2 os G h1 hl htv hptn hrdx
          hR hT2 fun s1 h hT => hk s1 (atMid_same (Track4SpSweep.recoverP_same nautyInf level st) h) hT

end Track4.Sp.Search.Firstpath
