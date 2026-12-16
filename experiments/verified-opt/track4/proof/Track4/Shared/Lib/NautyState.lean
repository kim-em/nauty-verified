import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Setwords
import Track4.Lib.NautyStateRegion
import Track4.Shared.Lib.Nauty

/-! Declarations of `Track4.Lib.NautyState` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.NautyState` imports this module. -/

namespace Track4.NautyState

open Std Std.ExtHashMap

open Kraken.Stack (Owned)

open NautyVerified.Spec (SetRep)

open Hex.GraphIso.Nauty (VSet Search)

/-- A pointer as the value of an 8-byte cell. -/
abbrev ptr (p : BitVec 64) : Int := (p.toNat : Int)

/-- `n` cells of `k` bytes from `p` holding `vs`, in a block of `cap ≥ n` cells (a
`DYNALLSTAT` array of capacity `cap`; the cells past `n` are owned, contents unknown). -/
def ArrCap (k : Nat) (p : BitVec 64) (vs : Nat → Int) (n cap : Nat) : Mem 64 → Prop :=
  CellsAt k p vs n ⋆ Owned (k * (cap - n)) (cellAddr k p n)

/-- `lab` and `ptn` make a partition nest on `n` vertices whose finest partition is closed at
`level`: `lab` is a permutation of `0 .. n-1`, `ptn`'s values fit an `int`, and the last
position ends a cell at `level` (the facts `targetcell`, `bestcell` and `refine` read). The
partition at level `l` has a cell end at `i` exactly when `ptn[i] ≤ l`
(HexGraphIso's `cells ptn l n`). -/
structure PartOk (n level : Nat) (lab ptn : Array Nat) : Prop where
  labSize : lab.size = n
  labSmall : ∀ j < n, lab[j]! < n
  labSurj : ∀ v < n, ∃ j < n, lab[j]! = v
  ptnSize : ptn.size = n
  ptnSmall : ∀ x < n, ptn[x]! < 2147483648
  ptnLast : ptn[n - 1]! ≤ level

/-- The `lab` and `ptn` arrays at `pl` and `pp` hold the partition nest `(lab, ptn)`, closed at
`level`. -/
def PartAt (pl pp : BitVec 64) (n level : Nat) (lab ptn : Array Nat) : Mem 64 → Prop := fun m =>
  PartOk n level lab ptn ∧ (CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n) m

/-- A `DYNALLSTAT` block: `cap` cells of `k` bytes at the pointer `p` (both as the values of
their statics), contents unknown. With `cap = 0` it is empty, whatever `p` holds. A nonempty
block does not wrap (`0 ≤ p`, `p + k * cap ≤ 2^47`; the size cell is nonnegative, since code compares it unsigned, which `nauty_zalloc`'s contract gives for
fresh blocks): code that reuses a cached block compares `p < p + k * m`. -/
def DynBlock (k : Nat) (cap p : Int) : Mem 64 → Prop := fun m =>
  0 ≤ cap ∧ (cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47)) ∧
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m

theorem DynBlock.bound {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m)
    (hc : cap.toNat ≠ 0) : 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47 :=
  h.2.1.resolve_left hc

theorem DynBlock.cap_nonneg {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) :
    0 ≤ cap := h.1

theorem DynBlock.owned {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) :
    Owned (k * cap.toNat) (BitVec.ofInt 64 p) m := h.2.2

theorem DynBlock.intro {k : Nat} {cap p : Int} {m : Mem 64} (hc : 0 ≤ cap)
    (hb : cap.toNat = 0 ∨ (0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47))
    (h : Owned (k * cap.toNat) (BitVec.ofInt 64 p) m) : DynBlock k cap p m := ⟨hc, hb, h⟩

theorem DynBlock.zero (k : Nat) (p : Int) : DynBlock k 0 p = emp := by
  funext m; simp only [DynBlock, Int.le_refl, Int.toNat_zero, true_or, true_and, Nat.mul_zero]
  have h : Owned 0 (BitVec.ofInt 64 p) = emp := by simp
  rw [h]

/-- `NAUTY_INFINITY` for 32-bit `int`s. -/
abbrev nautyInf : Nat := 2000000002

theorem sep_disjoint {bs cs : List UInt8} {a c : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Eq (bs.At a) ⋆ Eq (cs.At c) ⋆ R) {i j : Nat} (hi : i < bs.length)
    (hj : j < cs.length) : a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j := by
  obtain ⟨_, _, _, _, ⟨x, y, _, hd, hx, hy⟩, _⟩ := h
  subst hx hy
  intro he
  have h1 : a + BitVec.ofNat 64 i ∈ bs.At a := (mem_At_iff _ _ _).2 ⟨i, hi, rfl⟩
  have h2 : a + BitVec.ofNat 64 i ∈ cs.At c := (mem_At_iff _ _ _).2 ⟨j, hj, he⟩
  exact (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd (a + BitVec.ofNat 64 i))
    (ExtHashMap.mem_inter_iff.2 ⟨h1, h2⟩)

/-- `PartAt` from the two arrays and `PartOk`. -/
theorem PartAt.intro {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : PartOk n level lab ptn)
    (h : m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n ⋆ R) :
    m =⋆ PartAt pl pp n level lab ptn ⋆ R :=
  sep_pure.2 ⟨hp, h⟩

theorem PartAt.elim {pl pp : BitVec 64} {n level : Nat} {lab ptn : Array Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ PartAt pl pp n level lab ptn ⋆ R) :
    PartOk n level lab ptn ∧ (m =⋆ CellsAt 4 pl (arrInt lab) n ⋆ CellsAt 4 pp (arrInt ptn) n ⋆ R) :=
  sep_pure.1 h

end Track4.NautyState
