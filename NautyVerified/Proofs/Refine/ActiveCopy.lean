import NautyVerified.Proofs.Refine.Syntax
import NautyVerified.Proofs.Refine.Arr
import NautyVerified.Logic.For
import NautyVerified.Proofs.Set.Clear

/-!
# `refine` stores `active`'s words back to themselves

`wp_activeLoop`: `for (i = 0; i < m; ++i) active[i] = active[i];` leaves `active`'s
values as they were, and its `8 * m` bytes plain (`PlainAt`): a Mint64 load of a
word gives its `long` even when the word holds a `long`'s fragments, and the
Mint64 store of a `long` writes its bytes. `refine_cells`'s specification needs
the regions it writes to hold plain bytes on entry.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Source
open NautyVerified.Proofs.Set (longs)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The `len` bytes at `ofs` in block `b` are plain bytes. -/
def PlainAt (m : mem) (b : block) (ofs : Z) (len : Nat) : Prop :=
  ∃ ys : List byte, Mem.loadbytes m b ofs (ZArith.BinInt.Z.of_nat len) = some (ys.map memval.Byte)

theorem addr_long_at (ofs : ptrofs) {m : mem} {b : block} {vals : Nat → val} {n : Nat}
    (harr : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) vals n) {c : Nat} (hc : c < n)
    (hn : n < 2147483648) :
    Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr
      (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong)) (Ptrofs.of_ints (ir c)))) =
      elemOfs .Mint64 (intOfZ (Ptrofs.unsigned ofs)) c := by
  apply addr_elem ofs _ .Mint64 rfl rfl (by omega)
  have hf := harr.fits
  have h8 : csize .Mint64 = 8 := rfl
  rw [h8] at hf ⊢
  have : (8 : Int) * c ≤ 8 * n := by omega
  omega

/-- `active[i] = active[i];` for a word holding a `long`. -/
theorem wp_selfStore {f : function} {Q : Post} {le : temp_env} {m : mem} {b : block}
    {ofs : ptrofs} {aw : Nat → Lib.Integers.int64} {n c : Nat}
    (harr : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) (longs aw) n)
    (hn : n < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr b ofs))
    (hc : c < n) (hi : PTree.get dense.id.«i» le = some (.Vint (ir c)))
    (hQ : ∀ m', Mem.store .Mint64 m b (elemOfs .Mint64 (intOfZ (Ptrofs.unsigned ofs)) c)
      (.Vlong (aw c)) = some m' → Q.normal E0 empty_env le m') :
    Wp xi ge f (.Sassign (aix (tv dense.id.«i»)) (aix (tv dense.id.«i»))) Q empty_env le m := by
  obtain ⟨m', hst, -, -⟩ := store_array harr hc (.Vlong (aw c)) rfl
  have hl := load_array harr hc (addr_long_at ofs harr hc hn)
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, hp, hi, typeof, cop, Exec.derefLoc,
    Cfrontend.Ctypes.access_mode, Exec.assignLoc]
  rw [hl]
  simp only [longs]
  show match Mem.store .Mint64 m b (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 empty_env le m' | none => False
  rw [addr_long_at ofs harr hc hn, hst]
  exact hQ m' hst

theorem encode_long (i : Lib.Integers.int64) :
    encode_val .Mint64 (.Vlong i) = (encode_int 8 (Int64.unsigned i)).map memval.Byte := rfl

theorem zofNat_8k (k : Nat) : ZArith.BinInt.Z.of_nat (8 * (k + 1)) =
    ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat (8 * k)) (size_chunk .Mint64) := by
  apply intOfZ_injective
  simp only [intOfZ_add, intOfZ_of_nat]
  rw [show intOfZ (size_chunk .Mint64) = 8 from rfl]; push_cast; omega

/-- `for (i = 0; i < m; ++i) active[i] = active[i];` -/
theorem wp_activeLoop {f : function} {Q : Post} {le : temp_env} {m : mem} {b : block}
    {ofs : ptrofs} {aw : Nat → Lib.Integers.int64} {M : Nat}
    (harr : ArrayAt m .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M)
    (hM : M < 2147483648) (hp : PTree.get dense.id.«active» le = some (.Vptr b ofs))
    (hm : PTree.get dense.id.«m» le = some (.Vint (ir M)))
    (hQ : ∀ le' m', (∀ x, x ≠ dense.id.«i» → PTree.get x le' = PTree.get x le) →
      ArrayAt m' .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M →
      PlainAt m' b (Ptrofs.unsigned ofs) (8 * M) → Unch m m' (· = b) → Alloc.KeepA m m' →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f activeLoop Q empty_env le m := by
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    (∀ x, x ≠ dense.id.«i» → PTree.get x le' = PTree.get x le) ∧
    ArrayAt m' .Mint64 b (intOfZ (Ptrofs.unsigned ofs)) (longs aw) M ∧
    PlainAt m' b (Ptrofs.unsigned ofs) (8 * k) ∧ Unch m m' (· = b) ∧ Alloc.KeepA m m'
  have hfit := harr.fits
  have hb0 := harr.base_nonneg
  refine wp_forLoop dense.id.«i» dense.id.«m» _ M hM
    (fun k le' m' => k ≤ M ∧ PTree.get dense.id.«i» le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < M ∧ PTree.get dense.id.«i» le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hm⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, fun x hx => temps_gso _ _ hx, harr,
      ⟨[], Mem.loadbytes_empty _ _ _ _ (by decide)⟩, Unch.refl _ _, Alloc.KeepA.refl _⟩
  · rintro k le' m' hk ⟨-, hi, ho, ha, ⟨ys, hys⟩, hu, hka⟩
    have hp' : PTree.get dense.id.«active» le' = some (.Vptr b ofs) := by
      rw [ho _ (by decide)]; exact hp
    wp_step; wp_step
    refine wp_selfStore ha hM hp' hk hi ?_
    intro m2 hst
    refine ⟨rfl, hk, hi, ho, ?_, ?_, hu.trans (Unch.store hst rfl),
      hka.trans (Alloc.KeepA.storeArr ha hst)⟩
    · obtain ⟨m3, hst3, harr3, -⟩ := store_array ha hk (.Vlong (aw k)) rfl
      rw [hst] at hst3
      cases hst3
      refine ArrayAt.congr harr3 ?_
      · intro j _
        by_cases e : j = k
        · subst e; simp [upd_same, longs]
        · simp [upd_ne _ _ e]
    · have he : elemOfs .Mint64 (intOfZ (Ptrofs.unsigned ofs)) k =
          ZArith.BinInt.Z.add (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k)) := by
        apply intOfZ_injective
        simp only [elemOfs, intOfZ_zOfInt, intOfZ_add, intOfZ_of_nat]
        rw [show csize .Mint64 = 8 from rfl]; push_cast; omega
      rw [he] at hst
      have h1 : Mem.loadbytes m2 b (Ptrofs.unsigned ofs) (ZArith.BinInt.Z.of_nat (8 * k)) =
          some (ys.map memval.Byte) := by
        rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inl ?_)))]
        · exact hys
        · show intOfZ _ ≤ intOfZ _
          simp only [intOfZ_add]; exact Int.le_refl _
      have h2 := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      rw [encode_long] at h2
      refine ⟨ys ++ encode_int 8 (Int64.unsigned (aw k)), ?_⟩
      rw [zofNat_8k, List.map_append]
      exact Mem.loadbytes_concat _ _ _ _ _ _ _ h1 h2
        (by show intOfZ _ ≤ intOfZ _; simp only [intOfZ_of_nat]; exact Int.natCast_nonneg _)
        (by decide)
  · rintro k le' m' ⟨hkn, hi, ho, rest⟩
    exact ⟨hi, hkn, temps_gss _ _ _, fun x hx => by rw [temps_gso _ _ hx, ho x hx], rest⟩
  · rintro le' m' ⟨-, -, ho, ha, hpl, hu, hka⟩
    exact hQ le' m' ho ha hpl hu hka

end NautyVerified.Proofs.Refine
