import NautyVerified.Logic.Footprint
import NautyVerified.Proofs.Alloc.KeepV

/-!
# Footprint calls in `refine`'s frame

`writeAll` changes only its written regions: `Unch` for any set of blocks that
contains them, and `KeepA` (writes are at non-negative offsets). Both transfer
along `SameContents.Same`. `readAll_cons` reads one region.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word
open NautyVerified.Hybrid.Footprint
open NautyVerified.Hybrid.SameContents (Same)

theorem size_chunk_pos (c : memory_chunk) : 0 < intOfZ (size_chunk c) := by cases c <;> decide

/-- A load from a block the writes avoid. -/
theorem load_writeAll {P : block → Z → Prop} {m : mem} {ls : List Loc} {outs : List (List byte)}
    {m' : mem} (w : writeAll m ls outs = some m')
    (hP : ∀ l ∈ ls, l.writes = true → ∀ i, ZArith.BinInt.Z.le (Ptrofs.unsigned l.ofs) i →
      ZArith.BinInt.Z.lt i (ZArith.BinInt.Z.add (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len)) →
      ¬ P l.b i)
    {chunk : memory_chunk} {b : block} {ofs : Z}
    (hr : ∀ i, ZArith.BinInt.Z.le ofs i ∧ ZArith.BinInt.Z.lt i (ZArith.BinInt.Z.add ofs (size_chunk chunk)) →
      P b i) :
    Mem.load chunk m' b ofs = Mem.load chunk m b ofs := by
  have hu := writeAll_unchanged P m (fun _ _ _ _ => Iff.rfl) w
    (fun l hl hw i h1 h2 _ => hP l hl hw i h1 h2)
  by_cases hv : Mem.valid_block m b
  · exact Mem.load_unchanged_on_1 P m m' chunk b ofs hu hv hr
  · have hin : ZArith.BinInt.Z.le ofs ofs ∧ ZArith.BinInt.Z.lt ofs (ZArith.BinInt.Z.add ofs (size_chunk chunk)) := by
      have := size_chunk_pos chunk
      refine ⟨show intOfZ _ ≤ intOfZ _ from Int.le_refl _, show intOfZ _ < intOfZ _ from ?_⟩
      rw [intOfZ_add]; omega
    have h1 : Mem.load chunk m b ofs = none := by
      cases e : Mem.load chunk m b ofs with
      | none => rfl
      | some v => exact absurd (Mem.perm_valid_block _ _ _ _ _ ((Mem.load_valid_access _ _ _ _ _ e).1 ofs hin)) hv
    have h2 : Mem.load chunk m' b ofs = none := by
      cases e : Mem.load chunk m' b ofs with
      | none => rfl
      | some v =>
        exact absurd (Mem.perm_valid_block _ _ _ _ _
          ((writeAll_perm w _ _ _ _).2 ((Mem.load_valid_access _ _ _ _ _ e).1 ofs hin))) hv
    rw [h1, h2]

/-- `writeAll` changes only blocks of written regions. -/
theorem unch_writeAll {m : mem} {ls : List Loc} {outs : List (List byte)} {m' : mem}
    (w : writeAll m ls outs = some m') {S : block → Prop}
    (hS : ∀ l ∈ ls, l.writes = true → S l.b) : Unch m m' S :=
  ⟨fun _ _ _ hb => load_writeAll (P := fun b _ => ¬ S b) w (fun l hl hw _ _ _ h => h (hS l hl hw))
      (fun _ _ => hb),
   fun _ _ _ _ _ ⟨r, a⟩ => ⟨fun z hz => (writeAll_perm w _ _ _ _).1 (r z hz), a⟩⟩

/-- `writeAll` keeps every block's permissions and its contents below offset 0. -/
theorem keepA_writeAll {m : mem} {ls : List Loc} {outs : List (List byte)} {m' : mem}
    (w : writeAll m ls outs = some m') : Alloc.KeepA m m' := fun _ =>
  ⟨fun chunk ofs h => load_writeAll (P := fun _ z => intOfZ z < 0) w
      (fun l _ _ i h1 _ hi => by
        change intOfZ _ ≤ intOfZ _ at h1
        rw [intOfZ_Ptrofs_unsigned] at h1; omega)
      (fun i ⟨_, h2⟩ => by
        change intOfZ _ < intOfZ _ at h2
        rw [intOfZ_add, intOfZ_zOfInt] at h2
        have : intOfZ (size_chunk chunk) = csize chunk := rfl
        omega),
   fun _ _ h => (writeAll_perm w _ _ _ _).1 h⟩

theorem Unch.same {m m₁ m₂ : mem} {S : block → Prop} (hu : Unch m m₂ S) (h : Same m₁ m₂) :
    Unch m m₁ S :=
  ⟨fun c b o hb => (h.load c b o).trans (hu.load c b o hb),
   fun c b o p hb hv => h.valid_access.2 (hu.access c b o p hb hv)⟩

theorem KeepA.same {m m₁ m₂ : mem} (hk : Alloc.KeepA m m₂) (h : Same m₁ m₂) : Alloc.KeepA m m₁ :=
  fun b => ⟨fun c o ho => (h.load c b _).trans ((hk b).low c o ho),
    fun o p hp => h.perm.2 ((hk b).perm o p hp)⟩

/-- `readAll` on one more region. -/
theorem readAll_cons {m : mem} {l : Loc} {ls : List Loc} {bs : List memval} {xs : List byte}
    {rest : List (List byte)} (h0 : l.len ≠ 0) (ha : Aligned l)
    (hl : Mem.loadbytes m l.b (Ptrofs.unsigned l.ofs) (ZArith.BinInt.Z.of_nat l.len) = some bs)
    (hr : readBytes l.wide bs = some xs) (hrest : readAll m ls = some rest) :
    readAll m (l :: ls) = some (xs :: rest) := by
  simp only [readAll, h0, ha, hl, hr, hrest, not_true_eq_false, ite_false]

/-- `p + 0`. -/
theorem padd0 (o : ptrofs) : Ptrofs.add o (Ptrofs.repr (ZArith.BinInt.Z.of_nat 0)) = o := by
  apply bvp_inj.1
  rw [bvp_add, bvp_repr, intOfZ_of_nat]
  simp

/-- The offset `off` from the start of a block. -/
theorem unsigned_off {off : Nat} (h : off < 2 ^ 64) :
    Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr (ZArith.BinInt.Z.of_nat off))) = zOfInt off := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, bvp_add, bvp_zero, bvp_repr, intOfZ_of_nat, intOfZ_zOfInt]
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]; rw [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

end NautyVerified.Proofs.Refine
