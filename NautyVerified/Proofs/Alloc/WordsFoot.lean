import NautyVerified.Proofs.Alloc.Words
import NautyVerified.Proofs.Refine.TrivFoot
import NautyVerified.Proofs.Bestcell.Agree
import NautyVerified.Proofs.Alloc.ByteW

/-!
# Work arrays across a footprint external

A footprint external's `AgreesB` (`Logic/AgreesArr.lean`) keeps the permissions, leaves the
bytes outside its written regions as they were and writes plain bytes. So an `IntsOk` array
stays `IntsOk` (`IntsOk.agreesB`: an `int` load reads plain bytes, and plain bytes stay plain),
and a `LongsOk` array whose written part is plain bytes stays `LongsOk`
(`LongsOk.agreesB`: a `long` load need not read plain bytes, so the written prefix must be
plain to start with).
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint (Agrees AgreesB InWritten)
open NautyVerified.RefineCells.CB
open CompCert4Lean.Lib.Maps

theorem valid_access_agrees {m m' : mem} {ls : List Hybrid.Footprint.Loc} (h : Agrees m ls m')
    {chunk : memory_chunk} {b : block} {o : Z} {p : Common.Memtype.permission}
    (hv : Mem.valid_access m chunk b o p) : Mem.valid_access m' chunk b o p := by
  unfold Mem.valid_access Mem.range_perm Mem.perm at hv ⊢
  rw [h.access]; exact hv

/-- An array of `int` loads, with its permissions. -/
theorem IntsOk.of_loads {m : mem} {c : Nat} {b : block} (hf : 4 * (c : Int) < 2 ^ 64)
    (hl : ∀ i < c, ∃ x, Mem.load .Mint32 m b (elemOfs .Mint32 0 i) = some (.Vint x))
    (hw : ∀ i < c, Mem.valid_access m .Mint32 b (elemOfs .Mint32 0 i) .Writable) :
    IntsOk m c b := by
  have : ∀ i, ∃ x, i < c → Mem.load .Mint32 m b (elemOfs .Mint32 0 i) = some (.Vint x) :=
    fun i => if hi : i < c then (hl i hi).imp fun _ h _ => h else ⟨ir 0, fun h => absurd h hi⟩
  exact ⟨fun i => Classical.choose (this i), ⟨Int.le_refl _, by simpa [show csize .Mint32 = 4 from rfl] using hf, fun i hi => Classical.choose_spec (this i) hi, hw⟩⟩

theorem LongsOk.of_loads {m : mem} {c : Nat} {b : block} (hf : 8 * (c : Int) < 2 ^ 64)
    (hl : ∀ i < c, ∃ x, Mem.load .Mint64 m b (elemOfs .Mint64 0 i) = some (.Vlong x))
    (hw : ∀ i < c, Mem.valid_access m .Mint64 b (elemOfs .Mint64 0 i) .Writable) :
    LongsOk m c b := by
  have : ∀ i, ∃ x, i < c → Mem.load .Mint64 m b (elemOfs .Mint64 0 i) = some (.Vlong x) :=
    fun i => if hi : i < c then (hl i hi).imp fun _ h _ => h else ⟨lr 0, fun h => absurd h hi⟩
  exact ⟨fun i => Classical.choose (this i), ⟨Int.le_refl _, by simpa [show csize .Mint64 = 8 from rfl] using hf, fun i hi => Classical.choose_spec (this i) hi, hw⟩⟩

/-- An `int` array survives a footprint external. -/
theorem IntsOk.agreesB {m m' : mem} {ls : List Hybrid.Footprint.Loc} {c : Nat} {b : block}
    (h : IntsOk m c b) (hA : AgreesB m ls m') : IntsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  refine IntsOk.of_loads (by simpa [show csize .Mint32 = 4 from rfl] using hv.fits)
    (fun i hi => ?_) (fun i hi => valid_access_agrees hA.1 (hv.writable i hi))
  have hl := hv.load i hi
  have hb := bytes_of_load32 hl
  have hp : Refine.PlainAt m b (elemOfs .Mint32 0 i) 4 :=
    ⟨(RefineCells.leBytes 4 (bv32 (v i)).toNat).map RefineCells.natByte, by
      rw [List.map_map]; exact hb⟩
  obtain ⟨ys, hys⟩ := hp.agreesB hA
  rw [← toMem_map_byteNat] at hys
  exact ⟨_, load32_of_bytes (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y) hys
    (Mem.load_valid_access _ _ _ _ _ hl).2⟩

/-- A `long` array survives a footprint external that writes only its first `k` entries,
when those are plain bytes. -/
theorem LongsOk.agreesB {m m' : mem} {ls : List Hybrid.Footprint.Loc} {c k : Nat} {b : block}
    (h : LongsOk m c b) (hA : AgreesB m ls m') (hp : Refine.PlainAt m b (zOfInt 0) (8 * k))
    (hout : ∀ z, InWritten ls b z → 0 ≤ intOfZ z ∧ intOfZ z < 8 * k) : LongsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨ys, hys⟩ := hp.agreesB hA
  refine LongsOk.of_loads (by simpa [show csize .Mint64 = 8 from rfl] using hv.fits)
    (fun i hi => ?_) (fun i hi => valid_access_agrees hA.1 (hv.writable i hi))
  have hl := hv.load i hi
  by_cases hik : i < k
  · rw [zofNat] at hys
    have hs := RefineCells.CB.loadbytes_sub hys (s := 8 * i) (k := 8) (by omega)
    rw [← List.map_drop, ← List.map_take, ← toMem_map_byteNat] at hs
    have e : elemOfs .Mint64 0 i = zOfInt ((0 : Int) + (8 * i : Nat)) := by
      simp [elemOfs, show csize .Mint64 = 8 from rfl]
    rw [e]
    exact ⟨_, load64_of_bytes (fun x hx => by
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y) hs
      (by rw [← e]; exact (Mem.load_valid_access _ _ _ _ _ hl).2)⟩
  · refine ⟨v i, ?_⟩
    rw [hA.1.load_eq fun z h1 h2 hw => ?_]
    · exact hl
    · have := hout z hw
      simp only [elemOfs, show csize .Mint64 = 8 from rfl, intOfZ_zOfInt,
        show size_chunk_nat .Mint64 = 8 from rfl] at h1 h2
      omega

end NautyVerified.Proofs.Alloc
