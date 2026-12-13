import NautyVerified.Logic.Footprint
import NautyVerified.Logic.Array

/-!
# `Agrees` along a run of stores

`Footprint.Agrees m ls m'`: `m'` differs from `m` only inside the written regions `ls`.
A store into an element of an array gives `Agrees` for the array's region
(`agrees_storeArr`); such facts compose (`Agrees.trans`) after widening the regions
(`Agrees.widen`). A C function proved against a footprint call carries
`Agrees m₀ locs m` from its entry memory `m₀` (`Footprint.sem_of_agrees`).
-/

namespace NautyVerified.Hybrid.Footprint

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Logic

theorem Agrees.trans {m m₁ m₂ : mem} {ls : List Loc} (h₁ : Agrees m ls m₁)
    (h₂ : Agrees m₁ ls m₂) : Agrees m ls m₂ :=
  ⟨h₂.access.trans h₁.access, h₂.next.trans h₁.next,
    fun b o h => (h₂.outside b o h).trans (h₁.outside b o h)⟩

theorem Agrees.widen {m m' : mem} {ls ls' : List Loc} (h : Agrees m ls m')
    (hs : ∀ b z, InWritten ls b z → InWritten ls' b z) : Agrees m ls' m' :=
  ⟨h.access, h.next, fun b o h' => h.outside b o fun hw => h' (hs b o hw)⟩

/-- `Agrees` from the entry memory, extended by a step inside regions of `ls`. -/
theorem Agrees.then {m₀ m m' : mem} {ls ls' : List Loc} (h₀ : Agrees m₀ ls m)
    (h : Agrees m ls' m') (hs : ∀ b z, InWritten ls' b z → InWritten ls b z) :
    Agrees m₀ ls m' :=
  h₀.trans (h.widen hs)

/-- A store into element `i` of an array lies in the array's region. -/
theorem agrees_storeArr {m m' : mem} {chunk : memory_chunk} {b : block} {ofs : ptrofs}
    {vals : Nat → val} {n i : Nat} {v : val}
    (h : ArrayAt m chunk b (intOfZ (Ptrofs.unsigned ofs)) vals n) (hi : i < n)
    (hst : Mem.store chunk m b (elemOfs chunk (intOfZ (Ptrofs.unsigned ofs)) i) v = some m')
    (w : Bool) : Agrees m [⟨b, ofs, size_chunk_nat chunk * n, true, w⟩] m' := by
  have hc : csize chunk = (size_chunk_nat chunk : Int) := by cases chunk <;> rfl
  have hcn : csize chunk * ((i : Int) + 1) ≤ csize chunk * n :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by have := csize_pos chunk; omega)
  refine (Agrees.refl m _).store hst fun z h1 h2 => ⟨_, List.mem_singleton_self _, rfl, rfl, ?_, ?_⟩
  · have := h.base_nonneg
    rw [intOfZ_zOfInt] at h1
    have : 0 ≤ csize chunk * (i : Int) :=
      Int.mul_nonneg (by have := csize_pos chunk; omega) (by omega)
    dsimp only; omega
  · rw [intOfZ_zOfInt] at h2
    dsimp only
    rw [Int.mul_add, Int.mul_one] at hcn
    push_cast
    rw [← hc]
    omega

/-- A singleton written region inside a region of `ls`. -/
theorem inWritten_sub {ls : List Loc} {b : block} {ofs ofs' : ptrofs} {len len' : Nat} {w w' : Bool}
    (hl : (⟨b, ofs', len', true, w'⟩ : Loc) ∈ ls)
    (h1 : intOfZ (Ptrofs.unsigned ofs') ≤ intOfZ (Ptrofs.unsigned ofs))
    (h2 : intOfZ (Ptrofs.unsigned ofs) + len ≤ intOfZ (Ptrofs.unsigned ofs') + len') :
    ∀ b' z, InWritten [⟨b, ofs, len, true, w⟩] b' z → InWritten ls b' z := by
  rintro b' z ⟨l, hm, -, rfl, hlo, hhi⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact ⟨_, hl, rfl, rfl, by dsimp only at hlo ⊢; omega, by dsimp only at hhi ⊢; omega⟩

end NautyVerified.Hybrid.Footprint
