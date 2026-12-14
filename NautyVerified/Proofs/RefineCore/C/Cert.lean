import NautyVerified.Proofs.RefineCore.C.Finish
import NautyVerified.Proofs.RefineCore.C.BodyEntry
import NautyVerified.Proofs.Refine.TrivFoot

/-!
# `refine_core` certifies its calls: the exit side

`cert_rc`: the footprint premises at entry (the loaded fields, the regions `rcLocs`, their
bytes and their decoding, writable regions, disjointness; `C/BodyDecode.lean`), the model's
run on the decoded state, the frame `Agrees m (rcLocs n L bR) m'` and the new contents of each
written region give `RefineCore.Cert` (`Footprint.sem_of_agrees`).

`cont_rc`: memory holding the model state `s` (`Ghost`, with `refine`'s `Mem` for `lab`,
`ptn`, `*numcells`), plain `active` and `workset` and a zero scratch holds `encode` of `s` in
every written region. `run_rc`: the footprint computation on the viewed fields is the model's
`run` on the decoded state.

`workWords_exit`: the work arrays still hold `int`s and `long`s up to their capacities.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs
open Hex.GraphIso.Nauty (RefineSt Ctx)
open NautyVerified.RefineCells (byteNat natByte ints words leBytes intBytes intAt wordAt)
open NautyVerified.RefineCells.CB
open NautyVerified.Proofs.Set (longs)

set_option linter.unusedSimpArgs false

/-! ## The scratch -/

theorem encode_zeroLong :
    encode_val .Mint64 (.Vlong Int64.zero) = (List.replicate 8 (0 : Nat)).map (fun x => memval.Byte (natByte x)) := by
  rfl

theorem unsigned_88z : Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)) = zOfInt 88 := by
  apply intOfZ_injective; rw [unsigned_88, intOfZ_zOfInt]

/-- The zero scratch's bytes. -/
theorem scratch_bytes {m : mem} {bR : block} (h : ScratchZero m bR) :
    Mem.loadbytes m bR (Ptrofs.unsigned (Ptrofs.repr (ZArith.BinInt.Z.of_nat 88)))
      (ZArith.BinInt.Z.of_nat 328) =
      some (((List.replicate 328 (0 : Nat)).map natByte).map memval.Byte) := by
  suffices ∀ k ≤ 41, Mem.loadbytes m bR (zOfInt 88) (zOfInt (8 * k : Nat)) =
      some ((List.replicate (8 * k) (0 : Nat)).map (fun x => memval.Byte (natByte x))) by
    rw [unsigned_88z, zofNat, List.map_map]
    exact this 41 (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact Mem.loadbytes_empty _ _ _ _ (by simp [intOfZ_zOfInt])
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := (h k (by omega)).1
    rw [encode_zeroLong] at h2
    rw [show 8 * (k + 1) = 8 * k + 8 by omega]
    have h2' : Mem.loadbytes m bR (zOfInt (88 + ((8 * k : Nat) : Int))) (zOfInt ((8 : Nat) : Int)) =
        some ((List.replicate 8 (0 : Nat)).map (fun x => memval.Byte (natByte x))) := by
      rw [show (88 : Int) + ((8 * k : Nat) : Int) = ((88 + 8 * k : Nat) : Int) by push_cast; rfl]
      exact h2
    rw [loadbytes_join h1 h2', ← List.map_append, List.replicate_append_replicate]

/-! ## The exit contents -/

/-- Memory holding the model state `s` holds `encode` of `s` in every written region. -/
theorem cont_rc {n : Nat} {L : Loc} {ctx : Ctx n} {bR : block} {m : mem} {s : RefineCore.St}
    {st : RefineSt n} {aw : Nat → Lib.Integers.int64} (hm : Mem m L ctx st aw)
    (hg : Ghost n L s st m) (hpa : PlainAt m L.ba (Ptrofs.unsigned L.aofs) (8 * L.M))
    (hpw : PlainAt m L.bS (Ptrofs.unsigned Ptrofs.zero) (8 * L.M)) (hz : ScratchZero m bR)
    (insN : List (List Nat)) :
    ∀ p ∈ (rcLocs n L bR).zip ((RefineCore.encode (parOf n L) s insN).map (·.map natByte)),
      p.1.writes = true →
      Mem.loadbytes m p.1.b (Ptrofs.unsigned p.1.ofs) (ZArith.BinInt.Z.of_nat p.1.len) =
        some (p.2.map memval.Byte) := by
  have hc := hg.corr
  have u0 : intOfZ (Ptrofs.unsigned Ptrofs.zero) = 0 := unsigned_zero'
  intro p hp hw
  simp only [RefineCore.encode, rcLocs, List.map, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hw
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.lab)
      (hm.lab.congr fun i hi => by show _ = val.Vint (ir (s.lab i)); rw [hc.lab i hi]; rfl)
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.ptn)
      (hm.ptn.congr fun i hi => by show _ = val.Vint (ir (s.ptn i)); rw [hc.ptn i hi]; rfl)
  · have := NautyVerified.Proofs.RefineCells.cont_int (f := fun _ => s.numcells) (n := 1)
      (hm.nc.congr fun i hi => by show _ = val.Vint (ir s.numcells); rw [hc.numcells])
    rw [ints_one] at this
    exact this
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.count) hg.cnt
  · exact act_after (aw := fun k => Int64.repr (zOfInt (s.active k).toNat)) hg.act hpa
      fun k _ => bv64_toNat_repr _
  · have ha : ArrayAt m .Mint64 L.bS (intOfZ (Ptrofs.unsigned Ptrofs.zero))
        (longs fun k => Int64.repr (zOfInt (s.workset k).toNat)) L.M := by
      rw [u0]; exact hg.ws
    exact act_after ha hpw fun k _ => bv64_toNat_repr _
  · have ha : ArrayAt m .Mint32 L.bB (NautyVerified.Proofs.RefineCells.base Ptrofs.zero)
        (NautyVerified.Proofs.RefineCells.I32 s.bucket) (n + 2) := by
      show ArrayAt m .Mint32 L.bB (intOfZ (Ptrofs.unsigned Ptrofs.zero)) _ _
      rw [u0]; exact hg.bkt
    exact NautyVerified.Proofs.RefineCells.cont_int ha
  · have ha : ArrayAt m .Mint32 L.bW (NautyVerified.Proofs.RefineCells.base Ptrofs.zero)
        (NautyVerified.Proofs.RefineCells.I32 s.workperm) n := by
      show ArrayAt m .Mint32 L.bW (intOfZ (Ptrofs.unsigned Ptrofs.zero)) _ _
      rw [u0]; exact hg.wp
    exact NautyVerified.Proofs.RefineCells.cont_int ha
  · exact NautyVerified.Proofs.RefineCells.cont_int (f := s.posp) hg.posp
  · exact scratch_bytes hz

end NautyVerified.Proofs.Refine
