import NautyVerified.Proofs.Alloc.Words
import NautyVerified.Proofs.Refine.CellsBytes
import NautyVerified.Logic.AgreesArr
import NautyVerified.Proofs.Bestcell.Agree

/-!
# Work arrays across plain writes

`IntsOk.byteW`: an `IntsOk` array stays `IntsOk` across a step that keeps the permissions
and writes only plain bytes (`ByteW`): an `int` load reads plain bytes, and plain bytes stay
plain. `LongsOk.agrees_out`: a `LongsOk` array stays `LongsOk` across `Agrees` with locations
none of which writes its block. These are `Alloc/WordsFoot.lean`'s `IntsOk.agreesB` and
`LongsOk.agreesB` (with `k = 0`) for the modules `WordsFoot` cannot be imported into
(`Refine/CellsCall.lean`).
-/

namespace NautyVerified.Proofs.Alloc

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint (Agrees AgreesB ByteW InWritten)
open NautyVerified.RefineCells.CB
open CompCert4Lean.Lib.Maps

theorem getN_byteW' {c c' : ZMap.t memval}
    (hw : ∀ z, ZMap.get z c' = ZMap.get z c ∨ ∃ y, ZMap.get z c' = memval.Byte y) :
    ∀ (k : Nat) (p : Z), (∀ x ∈ Mem.getN k p c, ∃ y, x = memval.Byte y) →
      ∀ x ∈ Mem.getN k p c', ∃ y, x = memval.Byte y
  | 0, _, _, x, hx => by simp [Mem.getN] at hx
  | k + 1, p, h, x, hx => by
    simp only [Mem.getN, List.mem_cons] at hx h
    rcases hx with rfl | hx
    · rcases hw p with e | e
      · rw [e]; exact h _ (.inl rfl)
      · exact e
    · exact getN_byteW' hw k _ (fun x hx => h x (.inr hx)) x hx

theorem map_byte_of' : ∀ {l : List memval}, (∀ x ∈ l, ∃ y, x = memval.Byte y) →
    ∃ ys : List byte, l = ys.map memval.Byte
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, rfl⟩ := h x (.head _)
    obtain ⟨ys, rfl⟩ := map_byte_of' fun z hz => h z (.tail _ hz)
    exact ⟨y :: ys, rfl⟩

/-- Plain bytes stay plain bytes across plain writes that keep the permissions. -/
theorem plain_byteW {m m' : mem} (hacc : m'.mem_access = m.mem_access) (hw : ByteW m m')
    {b : block} {o len : Z} {ys : List byte} (hys : Mem.loadbytes m b o len = some (ys.map .Byte)) :
    ∃ zs : List byte, Mem.loadbytes m' b o len = some (zs.map .Byte) := by
  have hr := Mem.loadbytes_range_perm _ _ _ _ _ hys
  have hr' : Mem.range_perm m' b o (ZArith.BinInt.Z.add o len) .Cur .Readable :=
    fun z hz => by
      have := hr z hz
      unfold Mem.perm at this ⊢
      rw [hacc]
      exact this
  unfold Mem.loadbytes
  unfold Mem.loadbytes at hys
  split at hys
  · obtain ⟨zs, hzs⟩ := map_byte_of' (getN_byteW' (hw b) _ _ (by
      rw [Option.some.inj hys]
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨y, rfl⟩))
    refine ⟨zs, ?_⟩
    split
    · rw [hzs]
    · rename_i hne
      exfalso
      apply hne
      cases hdec : Mem.range_perm_dec m' b o (ZArith.BinInt.Z.add o len) .Cur .Readable with
      | left _ => rfl
      | right hn => exact absurd hr' hn
  · cases hys

theorem valid_access_acc {m m' : mem} (hacc : m'.mem_access = m.mem_access)
    {chunk : memory_chunk} {b : block} {o : Z} {p : Common.Memtype.permission}
    (hv : Mem.valid_access m chunk b o p) : Mem.valid_access m' chunk b o p := by
  unfold Mem.valid_access Mem.range_perm Mem.perm at hv ⊢
  rw [hacc]; exact hv

/-- An `int` array survives plain writes that keep the permissions. -/
theorem IntsOk.byteW {m m' : mem} {c : Nat} {b : block} (h : IntsOk m c b)
    (hacc : m'.mem_access = m.mem_access) (hw : ByteW m m') : IntsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  have : ∀ i, ∃ x, i < c → Mem.load .Mint32 m' b (elemOfs .Mint32 0 i) = some (.Vint x) := by
    intro i
    by_cases hi : i < c
    · have hl := hv.load i hi
      have hb := bytes_of_load32 hl
      have hb' : Mem.loadbytes m b (elemOfs .Mint32 0 i) (size_chunk .Mint32) =
          some (((RefineCells.leBytes 4 (bv32 (v i)).toNat).map RefineCells.natByte).map
            memval.Byte) := by
        rw [List.map_map]; exact hb
      obtain ⟨ys, hys⟩ := plain_byteW hacc hw hb'
      rw [← toMem_map_byteNat] at hys
      exact ⟨_, fun _ => load32_of_bytes (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y) hys
        (Mem.load_valid_access _ _ _ _ _ hl).2⟩
    · exact ⟨ir 0, fun h => absurd h hi⟩
  exact ⟨fun i => Classical.choose (this i), ⟨Int.le_refl _, hv.fits,
    fun i hi => Classical.choose_spec (this i) hi,
    fun i hi => valid_access_acc hacc (hv.writable i hi)⟩⟩

theorem IntsOk.agreesB' {m m' : mem} {ls : List Hybrid.Footprint.Loc} {c : Nat} {b : block}
    (h : IntsOk m c b) (hA : AgreesB m ls m') : IntsOk m' c b :=
  h.byteW hA.1.access hA.2

/-- A `long` array survives `Agrees` with locations none of which writes its block. -/
theorem LongsOk.agrees_out {m m' : mem} {ls : List Hybrid.Footprint.Loc} {c : Nat} {b : block}
    (h : LongsOk m c b) (hA : Agrees m ls m') (hout : ∀ z, ¬ InWritten ls b z) :
    LongsOk m' c b := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, ⟨hv.base_nonneg, hv.fits, fun i hi => ?_,
    fun i hi => valid_access_acc hA.access (hv.writable i hi)⟩⟩
  rw [hA.load_eq fun z _ _ hw => absurd hw (hout z)]
  exact hv.load i hi

/-- An array of `int`s (at any base) survives plain writes that keep the permissions. -/
theorem ints_byteW {m m' : mem} {b : block} {base : Int} {k : Nat} {v : Nat → Lib.Integers.int}
    (h : ArrayAt m .Mint32 b base (fun i => .Vint (v i)) k)
    (hacc : m'.mem_access = m.mem_access) (hw : ByteW m m') :
    ∃ v' : Nat → Lib.Integers.int, ArrayAt m' .Mint32 b base (fun i => .Vint (v' i)) k := by
  have : ∀ i, ∃ x, i < k → Mem.load .Mint32 m' b (elemOfs .Mint32 base i) = some (.Vint x) := by
    intro i
    by_cases hi : i < k
    · have hl := h.load i hi
      have hb := bytes_of_load32 hl
      have hb' : Mem.loadbytes m b (elemOfs .Mint32 base i) (size_chunk .Mint32) =
          some (((RefineCells.leBytes 4 (bv32 (v i)).toNat).map RefineCells.natByte).map
            memval.Byte) := by
        rw [List.map_map]; exact hb
      obtain ⟨ys, hys⟩ := plain_byteW hacc hw hb'
      rw [← toMem_map_byteNat] at hys
      exact ⟨_, fun _ => load32_of_bytes (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact byteNat_lt y) hys
        (Mem.load_valid_access _ _ _ _ _ hl).2⟩
    · exact ⟨ir 0, fun h => absurd h hi⟩
  exact ⟨fun i => Classical.choose (this i), ⟨h.base_nonneg, h.fits,
    fun i hi => Classical.choose_spec (this i) hi,
    fun i hi => valid_access_acc hacc (h.writable i hi)⟩⟩

end NautyVerified.Proofs.Alloc
