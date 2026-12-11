import AutomWord
import HexGraphIso.Nauty.Cert.Translator

namespace NautyVerified.Standalone.Autom

open Hex.GraphIso.Nauty

def edge (rows : Nat → Nat → Word) (i j : Nat) : Bool :=
  (rows i (j/64)).getLsbD (63 - j%64)

def firstWord (directed : Bool) (i : Nat) := if directed then 0 else i/64

def chunk (directed : Bool) (rows : Nat → Nat → Word) (i w : Nat) : Word :=
  if !directed && w == i/64 then
    rows i w &&& (0x7fffffffffffffff#64 >>> (i%64))
  else rows i w

def scanRows (directed : Bool) (n m : Nat) (rows : Nat → Nat → Word) (p : Nat → Nat) : Bool :=
  (List.range n).all fun i =>
    (List.range m).all fun w =>
      decide (w < firstWord directed i) ||
        scanBits (chunk directed rows i w) (fun off => edge rows (p i) (p (64*w+off)))

private theorem chunk_bit (directed : Bool) (rows : Nat → Nat → Word) (i w k : Nat)
    (wk : firstWord directed i ≤ w) (hk : k < 64) :
    (chunk directed rows i w).getLsbD k = true ↔
    (rows i w).getLsbD k = true ∧ (directed = true ∨ i < 64*w+(63-k)) := by
  have mask : 0x7fffffffffffffff#64 = BitVec.allOnes 64 >>> (1 : Nat) := rfl
  cases directed
  · simp [firstWord] at wk
    by_cases eq : w = i/64
    · have maskBit (k : Nat) : (0x7fffffffffffffff#64).getLsbD k = decide (1+k < 64) := by
        rw [mask, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
      simp [chunk, eq, maskBit]
      omega
    · have lt : i < 64*w+(63-k) := by omega
      simp [chunk,eq,lt]
  · simp [chunk]

theorem scanRows_iff (directed : Bool) (n m : Nat) (rows : Nat → Nat → Word) (p : Nat → Nat) :
    scanRows directed n m rows p = true ↔
    ∀ i < n, ∀ j < 64*m, edge rows i j = true → (directed = true ∨ i < j) →
      edge rows (p i) (p j) = true := by
  simp only [scanRows,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,scanBits_iff]
  constructor
  · intro pass i hi j hj e dir
    have wk : firstWord directed i ≤ j/64 := by
      cases directed <;> simp_all [firstWord] <;> omega
    have test := (pass i hi (j/64) (by omega)).resolve_left (by omega)
    have idj : 64*(j/64)+(63-(63-j%64)) = j := by omega
    have hit := (chunk_bit directed rows i (j/64) (63-j%64) wk (by omega)).mpr
      ⟨e, by rwa [idj]⟩
    simpa only [idj] using test _ hit
  · intro pass i hi w hw
    by_cases skip : w < firstWord directed i
    · exact .inl skip
    · right
      intro k hk
      have kb : k < 64 := by
        apply Nat.lt_of_not_ge
        intro ge
        simp [BitVec.getLsbD_of_ge _ _ ge] at hk
      obtain ⟨hit,dir⟩ := (chunk_bit directed rows i w k (by omega) kb).mp hk
      apply pass i hi _ (by omega) _ dir
      simpa [edge, show (64*w+(63-k))/64 = w by omega,
        show (64*w+(63-k))%64 = 63-k by omega, show 63-(63-k) = k by omega] using hit

/-- The triangle scan tests exactly the ordered edges visited by the pinned reference. -/
theorem triangle_matches_hex {n m : Nat} (rows : Nat → Nat → Word) (p : Nat → Nat)
    (g : Array (VSet n)) (perm : Array Nat) (width : n ≤ 64*m)
    (repr : ∀ i < n, ∀ j, g[i]!.mem j = true ↔ edge rows i j = true)
    (bound : ∀ i < n, p i < n) (lookup : ∀ i < n, p i = perm[i]!) :
    scanRows false n m rows p = Hex.GraphIso.Nauty.isautom ⟨g⟩ perm := by
  apply Bool.eq_iff_iff.mpr
  rw [scanRows_iff, isautom_iff]
  constructor
  · intro pass i hi j member lt
    have hj := VSet.mem_lt (VSet.mem_toList.mp member)
    rw [← lookup i hi, ← lookup j hj]
    exact (repr _ (bound _ hi) _).mpr (pass _ hi _ (by omega)
      ((repr _ hi _).mp (VSet.mem_toList.mp member)) (.inr lt))
  · intro pass i hi j _ e dir
    have member := (repr _ hi _).mpr e
    have hj := VSet.mem_lt member
    apply (repr _ (bound _ hi) _).mp
    rw [lookup i hi,lookup j hj]
    exact pass i hi j (VSet.mem_toList.mpr member) (dir.resolve_left Bool.noConfusion)

/-- Symmetry recovers the reverse orientation. Looplessness handles the diagonal. -/
theorem directed_matches_triangle {n m : Nat} (rows : Nat → Nat → Word) (p : Nat → Nat)
    (bound : ∀ i < n, p i < n)
    (valid : ∀ i < n, ∀ j < 64*m, edge rows i j = true → j < n)
    (symm : ∀ i < n, ∀ j < n, edge rows i j = edge rows j i)
    (loopless : ∀ i < n, edge rows i i = false) (width : n ≤ 64*m) :
    scanRows true n m rows p = scanRows false n m rows p := by
  apply Bool.eq_iff_iff.mpr
  rw [scanRows_iff,scanRows_iff]
  constructor
  · intro pass i hi j hj e _
    exact pass i hi j hj e (.inl rfl)
  · intro pass i hi j hj e _
    have jn := valid i hi j hj e
    by_cases lt : i < j
    · exact pass i hi j hj e (.inr lt)
    · have ne : i ≠ j := by rintro rfl; simp [loopless i hi] at e
      rw [symm (p i) (bound i hi) (p j) (bound j jn)]
      exact pass j jn i (by omega) ((symm i hi j jn) ▸ e) (.inr (by omega))

/-- An accepted triangle scan on a simple graph and a permutation verifies the
    reference certificate checker, including preservation of nonedges. -/
theorem acceptance_checkAutom {n m : Nat} (rows : Nat → Nat → Word)
    (g : Array (VSet n)) (perm : Array Nat) (width : n ≤ 64*m)
    (repr : ∀ i < n, ∀ j, g[i]!.mem j = true ↔ edge rows i j = true)
    (sz : perm.size = n)
    (bij : (((List.range n).map fun i => perm[i]!).isPerm (List.range n)) = true)
    (symm : ∀ i j, i < n → j < n → g[i]!.mem j = g[j]!.mem i)
    (loopless : ∀ i < n, g[i]!.mem i = false)
    (accept : scanRows false n m rows (fun i => perm[i]!) = true) :
    checkAutom g perm = true := by
  apply checkAutom_of_isautom (ctx := ⟨g⟩) sz bij symm loopless
  rw [← triangle_matches_hex rows (fun i => perm[i]!) g perm width repr _ (fun _ _ => rfl)]
  · exact accept
  · intro i hi
    apply List.mem_range.mp
    exact (List.isPerm_iff.mp bij).mem_iff.mp
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end NautyVerified.Standalone.Autom
