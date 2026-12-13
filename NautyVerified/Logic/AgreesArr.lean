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

/-! ## Plain writes

`AgreesB m ls m'`: `Agrees`, and every byte of `m'` is `m`'s or a plain `Byte` (`ByteW`).
Stores of `int`s and `long`s keep it (`agreesB_storeArr`); a region holding plain bytes in
`m` then holds plain bytes in `m'`. -/

open CompCert4Lean.Lib.Maps

/-- Every byte of `m'` is `m`'s or a plain byte. -/
def ByteW (m m' : mem) : Prop :=
  ∀ b z, ZMap.get z (PMap.get b m'.mem_contents) = ZMap.get z (PMap.get b m.mem_contents) ∨
    ∃ y, ZMap.get z (PMap.get b m'.mem_contents) = memval.Byte y

theorem ByteW.refl (m : mem) : ByteW m m := fun _ _ => .inl rfl

theorem ByteW.trans {m m₁ m₂ : mem} (h₁ : ByteW m m₁) (h₂ : ByteW m₁ m₂) : ByteW m m₂ :=
  fun b z => by
    rcases h₂ b z with e | e
    · rw [e]; exact h₁ b z
    · exact .inr e

/-- A value whose encoding is plain bytes. -/
def PlainV (chunk : memory_chunk) (v : val) : Prop := ∀ x ∈ encode_val chunk v, ∃ y, x = memval.Byte y

theorem plainV_int (i : Lib.Integers.int) : PlainV .Mint32 (.Vint i) := by
  intro x hx
  simp only [encode_val, inj_bytes, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨y, rfl⟩

theorem plainV_long (i : Lib.Integers.int64) : PlainV .Mint64 (.Vlong i) := by
  intro x hx
  simp only [encode_val, inj_bytes, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact ⟨y, rfl⟩

theorem byteW_store {m m' : mem} {chunk : memory_chunk} {b : block} {o : Z} {v : val}
    (hst : Mem.store chunk m b o v = some m') (hv : PlainV chunk v) : ByteW m m' := by
  intro b' z
  rw [Mem.store_mem_contents _ _ _ _ _ _ hst]
  by_cases eb : b' = b
  · subst eb
    rw [PMap.gss]
    by_cases hin : ZArith.BinInt.Z.le o z ∧
        ZArith.BinInt.Z.lt z (ZArith.BinInt.Z.add o (ZArith.BinInt.Z.of_nat (encode_val chunk v).length))
    · exact .inr (hv _ (Mem.setN_in _ _ _ _ hin))
    · refine .inl (Mem.setN_other _ _ _ _ fun r hr eq => ?_)
      subst eq
      exact hin hr
  · exact .inl (by rw [PMap.gso _ _ eb])

/-- `Agrees` with only plain bytes written. -/
def AgreesB (m : mem) (ls : List Loc) (m' : mem) : Prop := Agrees m ls m' ∧ ByteW m m'

theorem AgreesB.refl (m : mem) (ls : List Loc) : AgreesB m ls m := ⟨Agrees.refl m ls, ByteW.refl m⟩

theorem AgreesB.trans {m m₁ m₂ : mem} {ls : List Loc} (h₁ : AgreesB m ls m₁)
    (h₂ : AgreesB m₁ ls m₂) : AgreesB m ls m₂ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem AgreesB.widen {m m' : mem} {ls ls' : List Loc} (h : AgreesB m ls m')
    (hs : ∀ b z, InWritten ls b z → InWritten ls' b z) : AgreesB m ls' m' :=
  ⟨h.1.widen hs, h.2⟩

theorem AgreesB.then {m₀ m m' : mem} {ls ls' : List Loc} (h₀ : AgreesB m₀ ls m)
    (h : AgreesB m ls' m') (hs : ∀ b z, InWritten ls' b z → InWritten ls b z) :
    AgreesB m₀ ls m' :=
  h₀.trans (h.widen hs)

/-- `agrees_storeArr`, for a plain value. -/
theorem agreesB_storeArr {m m' : mem} {chunk : memory_chunk} {b : block} {ofs : ptrofs}
    {vals : Nat → val} {n i : Nat} {v : val}
    (h : ArrayAt m chunk b (intOfZ (Ptrofs.unsigned ofs)) vals n) (hi : i < n)
    (hst : Mem.store chunk m b (elemOfs chunk (intOfZ (Ptrofs.unsigned ofs)) i) v = some m')
    (w : Bool) (hv : PlainV chunk v) : AgreesB m [⟨b, ofs, size_chunk_nat chunk * n, true, w⟩] m' :=
  ⟨agrees_storeArr h hi hst w, byteW_store hst hv⟩

end NautyVerified.Hybrid.Footprint
