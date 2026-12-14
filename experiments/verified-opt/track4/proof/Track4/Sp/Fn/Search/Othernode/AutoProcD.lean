import Track4.Sp.Fn.Search.Othernode.AutoProcC
import Track4.Sp.Fn.Search.Othernode.AutoOjP
import Track4.Sp.Fn.Search.Othernode.AutoUaP
import Track4.Sp.Fn.Search.Othernode.AutoUa
import Track4.Sp.Fn.Search.Othernode.LeafAutoA
import Track4.Sp.Fn.Search.Othernode.Ret

/-!
# `othernode0`: the automorphism leaves in the process, part D (the exits, `admit`)

* `oexit` (214 / 287 to the return): `eax = nl < level`; 287 sets `needshortprune`.
* `oadmit_eq`: HexGraphIso's `admit` as `ofmSt` with the joined orbits.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.Search.Firstpath (Env Outer Low fp_conv)

variable {n : Nat}

/-- `admit` after the workspace push: the orbits joined by `workperm`. -/
abbrev oadmSt (st : Search n) : Search n :=
  { ofmSt st with orbits := (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).1,
                  numorbits := (Hex.GraphIso.Nauty.orbjoin st.orbits st.workperm n).2 }

theorem oadmit_eq (st : Search n) (h : st.wsCap = 500) (hs : st.autos.size ≤ 500) :
    Hex.GraphIso.Nauty.admit st = oadmSt st := by
  unfold Hex.GraphIso.Nauty.admit
  simp only [Id.run, pure]
  rw [pushAuto_with { st with genTrace := st.genTrace.push st.workperm } _ h hs]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- **214 / 287 to the return**: `eax = nl < level`; at 287 `needshortprune := 1`. -/
theorem oexit (E : Env) (S : SLoc) (ctx : Hex.SparseGraph n) (st : Search n)
    (chain : List TcNode) (b : OP → Int) (Y : Mem 64 → Prop) (level nl : Nat) (sp : Bool)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hED : 240 ≤ E.D) (hED' : E.D < 2 ^ 64)
    (hl : level < 2 ^ 31) (hnl : nl < level)
    (hB : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s) (hsv : OSaved E b)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hdf : s.df = false)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 nl) (hT : Tabs s)
    (hk : ∀ t, SysV.Ret E.D (NautyStatics S ctx st false sp chain ⋆ Y) E.ra E.t t →
      t.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (nl : Int) →
      Tabs t → Eventually (Proc.step sparseImage) G ⟨⟨t, E.ra⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) G ⟨⟨s, (if sp then chunk019.toExecutable.addrOf 287
      else chunk019.toExecutable.addrOf 214)⟩, os, none⟩ := by
  have hrax' : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 (nl : Int) := by
    rw [hrax, BitVec.ofInt_natCast]
  cases sp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine run019 (oseg_p214 s level nl hl (by omega) (by omega) hrbx hrax') hT ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hrg2, hdm2, hdf2⟩ hT2
    simp only at hpc2 hrg2 hdm2 hdf2 hT2
    subst hpc2
    have hB2 : OBody E b (NautyStatics S ctx st false false chain ⋆ Y) s2 := by
      unfold OBody; rw [hdm2]; exact hB
    refine run019 (oseg_ret217 E b _ s2 (by omega) hED' _ (by rw [hrg2]; exact hrsp)
      (by rw [hdf2, hdf]) hB2 hsv (by rw [hrg2] <;> exact hrax')) hT2 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret, hraxt⟩ hTt
    simp only at hpct hret hraxt hTt
    subst hpct
    exact hk t hret (by rw [hraxt]; exact hrax') hTt
  · simp only [↓reduceIte]
    have hm : s.dmem =⋆ NautyStatics S ctx st false false chain ⋆
        (Y ⋆ ((oframeR E.a).At b ⋆ Outer E)) := fp_conv (by ac_rfl) hB
    refine run019 (oseg_p287 s S ctx st false false chain _ level nl hl (by omega) (by omega) hrbx
      hrax' hm) hT ?_
    rintro ⟨s2, pc2⟩ ⟨hpc2, hm2, hrg2, hdf2⟩ hT2
    simp only at hpc2 hm2 hrg2 hdf2 hT2
    subst hpc2
    have hB2 : OBody E b (NautyStatics S ctx st false true chain ⋆ Y) s2 := by
      unfold OBody; exact fp_conv (by ac_rfl) hm2
    refine run019 (oseg_ret217 E b _ s2 (by omega) hED' _ (by rw [hrg2]; exact hrsp)
      (by rw [hdf2, hdf]) hB2 hsv (by rw [hrg2] <;> exact hrax')) hT2 ?_
    rintro ⟨t, pct⟩ ⟨hpct, hret, hraxt⟩ hTt
    simp only at hpct hret hraxt hTt
    subst hpct
    exact hk t hret (by rw [hraxt]; exact hrax') hTt

end C

end Track4.Sp.Search.Othernode
