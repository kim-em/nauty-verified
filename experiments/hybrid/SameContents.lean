import CompCert4Lean.Common.Memory

/-!
# Memories with the same contents

Two CompCert memories with the same permissions, the same `nextblock` and the same
value at every location (`ZMap.get`) can still be distinct, because a location's
contents may be an explicit entry or the map's default. `SameContents` is that
observational equality. Every memory operation preserves it, so a Clight run
transfers between such memories (`ARCHITECTURE.md`, "Replacing a function that
writes memory"). This file covers the memory operations.
-/

namespace NautyVerified.Hybrid.SameContents

open CompCert4Lean CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values CompCert4Lean.Lib.Maps CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- The same permissions, `nextblock` and contents at every location. -/
structure Same (m m' : mem) : Prop where
  access : m.mem_access = m'.mem_access
  next : m.nextblock = m'.nextblock
  contents : ∀ b o, ZMap.get o (PMap.get b m.mem_contents) = ZMap.get o (PMap.get b m'.mem_contents)

theorem Same.refl (m : mem) : Same m m := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Same.symm {m m'} (h : Same m m') : Same m' m :=
  ⟨h.access.symm, h.next.symm, fun b o => (h.contents b o).symm⟩

theorem Same.trans {m₁ m₂ m₃} (h : Same m₁ m₂) (h' : Same m₂ m₃) : Same m₁ m₃ :=
  ⟨h.access.trans h'.access, h.next.trans h'.next, fun b o => (h.contents b o).trans (h'.contents b o)⟩

theorem Same.perm {m m'} (h : Same m m') {b o k p} : Mem.perm m b o k p ↔ Mem.perm m' b o k p := by
  unfold Mem.perm; rw [h.access]

theorem Same.valid_block {m m'} (h : Same m m') {b} : Mem.valid_block m b ↔ Mem.valid_block m' b := by
  unfold Mem.valid_block; rw [h.next]

theorem Same.range_perm {m m'} (h : Same m m') {b lo hi k p} :
    Mem.range_perm m b lo hi k p ↔ Mem.range_perm m' b lo hi k p :=
  ⟨fun r o i => h.perm.mp (r o i), fun r o i => h.perm.mpr (r o i)⟩

theorem Same.valid_access {m m'} (h : Same m m') {chunk b o p} :
    Mem.valid_access m chunk b o p ↔ Mem.valid_access m' chunk b o p :=
  ⟨fun ⟨r, a⟩ => ⟨h.range_perm.mp r, a⟩, fun ⟨r, a⟩ => ⟨h.range_perm.mpr r, a⟩⟩

theorem Same.valid_pointer {m m'} (h : Same m m') : Mem.valid_pointer m = Mem.valid_pointer m' := by
  funext b o
  exact Bool.eq_iff_iff.mpr ((Mem.valid_pointer_nonempty_perm _ _ _).trans
    (h.perm.trans (Mem.valid_pointer_nonempty_perm _ _ _).symm))

theorem Same.weak_valid_pointer {m m'} (h : Same m m') :
    Mem.weak_valid_pointer m = Mem.weak_valid_pointer m' := by
  funext b o
  simp only [Mem.weak_valid_pointer, h.valid_pointer]

/-- Every location is unchanged. -/
theorem Same.unchanged {m m'} (h : Same m m') (P : block → Z → Prop) : Mem.unchanged_on P m m' :=
  ⟨by rw [h.next]; exact CompCert4Lean.Lib.Coqlib.Ple_refl _, fun _ _ _ _ _ _ => h.perm,
    fun b o _ _ => (h.contents b o).symm⟩

theorem Same.load {m m'} (h : Same m m') (chunk b o) : Mem.load chunk m b o = Mem.load chunk m' b o := by
  by_cases v : Mem.valid_block m b
  · exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ (h.unchanged fun _ _ => True) v fun _ _ => trivial).symm
  · have none (m₀ : mem) (hv : ¬ Mem.valid_block m₀ b) : Mem.load chunk m₀ b o = none := by
      cases e : Mem.load chunk m₀ b o with
      | none => rfl
      | some w =>
        have ⟨r, _⟩ := Mem.load_valid_access _ _ _ _ _ e
        exact absurd (Mem.perm_valid_block _ _ _ _ _ (r o ⟨by
          simp only [ZArith.BinInt.Z.le]; omega, by
          have pos := Common.Memdata.size_chunk_pos chunk
          change 0 < intOfZ (Common.Memdata.size_chunk chunk) at pos
          simp only [ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, intOfZ_zOfInt]; omega⟩)) hv
    rw [none m v, none m' (fun hv => v (h.valid_block.mpr hv))]

theorem Same.loadv {m m'} (h : Same m m') (chunk a) : Mem.loadv chunk m a = Mem.loadv chunk m' a := by
  cases a <;> simp only [Mem.loadv, h.load]

theorem Same.loadbytes {m m'} (h : Same m m') (b o n) : Mem.loadbytes m b o n = Mem.loadbytes m' b o n := by
  by_cases v : Mem.valid_block m b
  · exact (Mem.loadbytes_unchanged_on_1 _ _ _ _ _ _ (h.unchanged fun _ _ => True) v fun _ _ => trivial).symm
  by_cases hn : ZArith.BinInt.Z.le n (.Z0)
  · rw [Mem.loadbytes_empty _ _ _ _ hn, Mem.loadbytes_empty _ _ _ _ hn]
  have none (m₀ : mem) (hv : ¬ Mem.valid_block m₀ b) : Mem.loadbytes m₀ b o n = none := by
    cases e : Mem.loadbytes m₀ b o n with
    | none => rfl
    | some w =>
      have r := Mem.loadbytes_range_perm _ _ _ _ _ e
      exact absurd (Mem.perm_valid_block _ _ _ _ _ (r o ⟨by simp only [ZArith.BinInt.Z.le]; omega, by
        simp only [ZArith.BinInt.Z.le] at hn
        simp only [ZArith.BinInt.Z.lt, ZArith.BinInt.Z.add, intOfZ_zOfInt]; change ¬ intOfZ n ≤ 0 at hn; omega⟩)) hv
  rw [none m v, none m' (fun hv => v (h.valid_block.mpr hv))]

theorem getN_same {c c' : ZMap.t memval} (h : ∀ o, ZMap.get o c = ZMap.get o c') :
    ∀ n p, Mem.getN n p c = Mem.getN n p c'
  | 0, _ => rfl
  | n + 1, p => by simp only [Mem.getN, h p, getN_same h n]

theorem setN_same {c c' : ZMap.t memval} (h : ∀ o, ZMap.get o c = ZMap.get o c') :
    ∀ (bs : List memval) p o, ZMap.get o (Mem.setN bs p c) = ZMap.get o (Mem.setN bs p c')
  | [], _, o => h o
  | v :: rest, p, o => by
    simp only [Mem.setN]
    apply setN_same _ rest
    intro o'
    rw [ZMap.gsspec_proof _ o' p v c, ZMap.gsspec_proof _ o' p v c']
    split
    · rfl
    · exact h o'

private theorem set_same {c c' : PMap.t (ZMap.t memval)}
    (h : ∀ b o, ZMap.get o (PMap.get b c) = ZMap.get o (PMap.get b c')) (b : block)
    {x x' : ZMap.t memval} (hx : ∀ o, ZMap.get o x = ZMap.get o x') :
    ∀ b' o, ZMap.get o (PMap.get b' (PMap.set b x c)) = ZMap.get o (PMap.get b' (PMap.set b x' c')) := by
  intro b' o
  by_cases e : b' = b
  · subst e; rw [PMap.gss, PMap.gss]; exact hx o
  · rw [PMap.gso _ _ e, PMap.gso _ _ e]; exact h b' o

theorem Same.store {m m' m₁} (h : Same m m') {chunk b o v} (e : Mem.store chunk m b o v = some m₁) :
    ∃ m₁', Mem.store chunk m' b o v = some m₁' ∧ Same m₁ m₁' := by
  have va := h.valid_access.mp (Mem.store_valid_access_3 _ _ _ _ _ _ e)
  obtain ⟨m₁', e'⟩ := Mem.valid_access_store _ _ _ _ v va
  refine ⟨m₁', e', ?_, ?_, ?_⟩
  · rw [Mem.store_access _ _ _ _ _ _ e, Mem.store_access _ _ _ _ _ _ e', h.access]
  · rw [Mem.nextblock_store _ _ _ _ _ _ e, Mem.nextblock_store _ _ _ _ _ _ e', h.next]
  · rw [Mem.store_mem_contents _ _ _ _ _ _ e, Mem.store_mem_contents _ _ _ _ _ _ e']
    exact set_same h.contents b (setN_same (h.contents b) _ _)

theorem Same.storev {m m' m₁} (h : Same m m') {chunk a v} (e : Mem.storev chunk m a v = some m₁) :
    ∃ m₁', Mem.storev chunk m' a v = some m₁' ∧ Same m₁ m₁' := by
  cases a <;> simp only [Mem.storev] at e ⊢ <;> first | cases e | exact h.store e

theorem Same.storebytes {m m' m₁} (h : Same m m') {b o bytes} (e : Mem.storebytes m b o bytes = some m₁) :
    ∃ m₁', Mem.storebytes m' b o bytes = some m₁' ∧ Same m₁ m₁' := by
  have rp := h.range_perm.mp (Mem.storebytes_range_perm _ _ _ _ _ e)
  obtain ⟨m₁', e'⟩ := Mem.range_perm_storebytes _ _ _ _ rp
  refine ⟨m₁', e', ?_, ?_, ?_⟩
  · rw [Mem.storebytes_access _ _ _ _ _ e, Mem.storebytes_access _ _ _ _ _ e', h.access]
  · rw [Mem.nextblock_storebytes _ _ _ _ _ e, Mem.nextblock_storebytes _ _ _ _ _ e', h.next]
  · rw [Mem.storebytes_mem_contents _ _ _ _ _ e, Mem.storebytes_mem_contents _ _ _ _ _ e']
    exact set_same h.contents b (setN_same (h.contents b) _ _)

theorem Same.alloc {m m'} (h : Same m m') (lo hi) :
    (Mem.alloc m lo hi).2 = (Mem.alloc m' lo hi).2 ∧ Same (Mem.alloc m lo hi).1 (Mem.alloc m' lo hi).1 := by
  refine ⟨by simp only [Mem.alloc, h.next], ?_, ?_, ?_⟩
  · simp only [Mem.alloc, h.next, h.access]
  · simp only [Mem.alloc, h.next]
  · simp only [Mem.alloc]
    rw [h.next]
    exact set_same h.contents _ fun _ => rfl

theorem Same.free {m m' m₁} (h : Same m m') {b lo hi} (e : Mem.free m b lo hi = some m₁) :
    ∃ m₁', Mem.free m' b lo hi = some m₁' ∧ Same m₁ m₁' := by
  have rp := h.range_perm.mp (Mem.free_range_perm _ _ _ _ _ e)
  obtain ⟨m₁', e'⟩ := Mem.range_perm_free _ _ _ _ rp
  refine ⟨m₁', e', ?_⟩
  have r := Mem.free_result _ _ _ _ _ e
  have r' := Mem.free_result _ _ _ _ _ e'
  subst r r'
  exact ⟨by simp only [Mem.unchecked_free, h.access], by simp only [Mem.unchecked_free, h.next],
    fun b' o => by simpa only [Mem.unchecked_free] using h.contents b' o⟩

theorem Same.free_list : ∀ {m m' m₁} (_ : Same m m') {l} (_ : Mem.free_list m l = some m₁),
    ∃ m₁', Mem.free_list m' l = some m₁' ∧ Same m₁ m₁'
  | _, _, _, h, [], e => by simp only [Mem.free_list, Option.some.injEq] at e; subst e; exact ⟨_, rfl, h⟩
  | m, m', m₁, h, (b, lo, hi) :: rest, e => by
    simp only [Mem.free_list] at e ⊢
    split at e
    · cases e
    · rename_i k hk
      obtain ⟨k', hk', hs⟩ := h.free hk
      rw [hk']
      exact Same.free_list hs e

end NautyVerified.Hybrid.SameContents
