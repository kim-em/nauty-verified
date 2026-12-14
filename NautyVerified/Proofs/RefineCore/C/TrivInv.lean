import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.RefineCore.Cut
import NautyVerified.Proofs.RefineCore.CutEnc

/-!
# What a certified call of `refine_trivial` leaves

`refine_core` calls `refine_trivial` as a footprint call. From the callee's certificate
(`RefineTrivial.Cert`) at the call memory, and the call memory's contents, the exit memory
holds exactly the encoding of the frozen model's result `RefineTrivial.run` on the decoded
entry state (`triv_out`). `trivSt_cut` writes the decoded entry state as the cut contents
`RefineCore.trivial` hands the model.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source
open Hex.GraphIso.Nauty
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.RefineCells.CB

set_option linter.unusedSimpArgs false

/-! ## Wrapping -/

theorem toInt_bv32_ir (x : Int) : (bv32 (ir x)).toInt = RefineCore.wrap32 x := by
  rw [bv32_ir, BitVec.toInt_ofInt]
  simp only [RefineCore.wrap32, Int.bmod]
  rw [show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 from rfl, show ((2 : Int) ^ 32 + 1) / 2 = 2 ^ 31 from rfl]

theorem wrap32_wrap32 (x : Int) : RefineCore.wrap32 (RefineCore.wrap32 x) = RefineCore.wrap32 x := by
  have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  simp only [RefineCore.wrap32]
  split <;> split <;> omega

theorem ir_wrap32 (x : Int) : ir (RefineCore.wrap32 x) = ir x := by
  rw [← ir_emod (RefineCore.wrap32 x), RefineCore.wrap32_emod, ir_emod]

theorem cutI_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i < n, RefineCore.wrap32 (f i) = RefineCore.wrap32 (g i)) :
    RefineCore.cutI n f = RefineCore.cutI n g := by
  funext i; simp only [RefineCore.cutI]; split
  · exact h i ‹_›
  · rfl

theorem cutW_congr {m : Nat} {f g : Nat → BitVec 64} (h : ∀ k < m, f k = g k) :
    RefineCore.cutW m f = RefineCore.cutW m g := by
  funext k; simp only [RefineCore.cutW]; split
  · exact h k ‹_›
  · rfl

theorem cutI_cutI (n : Nat) (f : Nat → Int) :
    RefineCore.cutI n (RefineCore.cutI n f) = RefineCore.cutI n f :=
  cutI_congr fun i hi => by simp only [RefineCore.cutI, ite_eq_left hi, wrap32_wrap32]

theorem cutW_cutW (m : Nat) (f : Nat → BitVec 64) :
    RefineCore.cutW m (RefineCore.cutW m f) = RefineCore.cutW m f :=
  cutW_congr fun k hk => by simp only [RefineCore.cutW, ite_eq_left hk]

/-- An `int` array of `ir` values decodes to the cut contents. -/
theorem intAt_ints_ir (n : Nat) (f : Nat → Int) :
    intAt (ints (fun i => (bv32 (ir (f i))).toInt) n) = RefineCore.cutI n f := by
  funext i
  rw [RefineCore.intAt_ints]
  exact congrFun (cutI_congr fun i _ => by rw [toInt_bv32_ir, wrap32_wrap32]) i

theorem intAt_leBytes_ir (x : Int) : intAt (leBytes 4 (bv32 (ir x)).toNat) 0 = RefineCore.wrap32 x := by
  rw [← NautyVerified.Proofs.RefineCells.intBytes_bv32, RefineCore.wrap32_eq, toInt_bv32_ir,
    wrap32_wrap32]

theorem intAt_ints1_ir (x : Int) :
    intAt (ints (fun _ => (bv32 (ir x)).toInt) 1) 0 = RefineCore.wrap32 x := by
  rw [RefineCore.intAt_ints]
  simp only [RefineCore.cutI, ite_eq_left (show 0 < 1 by decide), toInt_bv32_ir, wrap32_wrap32]

/-! ## The run -/

open NautyVerified.RefineTrivial (Par St)

/-- The footprint computation at the call, from the model's run on the decoded state. -/
theorem run_trivE {bN : block} {oN : ptrofs} {n : Nat} {L : Loc} {st : RefineSt n}
    {aw : Nat → Lib.Integers.int64} {cv pv : Nat → Lib.Integers.int} {split1 : Nat}
    {ins : List (List byte)} (hok : Ok n L) (hsp : split1 < n) (hcode : st.longcode < 32768)
    (hins : ins.map (·.map byteNat) = trivIns L st aw cv pv) {t : St}
    (hrun : RefineTrivial.run (trivPar n L split1) (trivSt L st aw cv pv) = some t) :
    RefineTrivial.spec.run (([.Vptr bN oN] : List val) ++ trivPtrs L st split1 |>.map
        Hybrid.Footprint.view) ins =
      some (.Vlong (lr t.longcode),
        (RefineTrivial.encode (trivPar n L split1) t (trivIns L st aw cv pv)).map (·.map natByte)) := by
  have hn := hok.nlt
  have hMl := hok.Mlt
  have hlev := hok.levlt
  simp only [RefineTrivial.spec, RefineTrivial.callRun, trivPtrs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, Hybrid.Footprint.view, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [hins, signed_ir hlev, signed_ir (show L.M < 2147483648 by omega),
    signed_ir (show n < 2147483648 by omega), signed_ir (show split1 < 2147483648 by omega),
    signed_lr' (by omega) (by omega)]
  simp only [RefineTrivial.onBytes, trivIns, RefineTrivial.decode]
  rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega, by omega, by omega⟩ h]
  change Option.map _ (Option.map (fun s' => (s'.longcode, RefineTrivial.encode (trivPar n L split1) s' _))
    (RefineTrivial.run (trivPar n L split1) (trivSt L st aw cv pv))) = _
  rw [hrun]
  rfl

end NautyVerified.Proofs.Refine
