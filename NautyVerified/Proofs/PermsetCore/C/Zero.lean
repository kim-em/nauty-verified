import NautyVerified.Proofs.PermsetCore.C.Loops
import NautyVerified.Proofs.Refine.ActiveCopy

/-!
# `permset_core` clears `set2`

`wp_zeros`: `for (w = 0; w < m; ++w) set2[w] = 0;` from any `long`-readable, writable words
leaves `set2` holding `m` zero words as plain bytes (`PlainAt`), with every store inside
`set2`'s region.
-/

namespace NautyVerified.Proofs.PermsetCore

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word
open NautyVerified.Proofs.Set (sk pv longs)
open NautyVerified.Proofs.Isautom (Keep)
open NautyVerified.Proofs.RefineCells (base)
open NautyVerified.Proofs.Refine (PlainAt encode_long zofNat_8k)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- `set2[w] = 0;` at word `k < M`. -/
theorem wp_zero {f : function} {Q : Post} {le : temp_env} {m : mem} {b2 : block} {o2 : ptrofs}
    {vals : Nat → val} {M k : Nat} (harr : ArrayAt m .Mint64 b2 (base o2) vals M)
    (hM : M < 2147483648) (hp : PTree.get id.set2 le = some (.Vptr b2 o2)) (hk : k < M)
    (hw : PTree.get id.w le = some (.Vint (ir k)))
    (hQ : ∀ m', Mem.store .Mint64 m b2 (elemOfs .Mint64 (base o2) k) (.Vlong Int64.zero) = some m' →
      Q.normal E0 empty_env le m') :
    Wp xi ge f zero Q empty_env le m := by
  obtain ⟨m', hst, -, -⟩ := store_array harr hk (.Vlong Int64.zero) rfl
  wp_step; wp_step
  apply wp_assign_eval
  simp only [Exec.evalLvalue, Exec.evalExpr, pv, hp, hw, typeof, cop, Exec.assignLoc,
    Cfrontend.Ctypes.access_mode]
  show match Mem.store .Mint64 m b2 (Ptrofs.unsigned _) _ with
    | some m' => Q.normal E0 empty_env le m' | none => False
  rw [RefineCells.addr_word o2 harr hk hM]
  rw [show (Cfrontend.Cop.cast_int_long .Signed (Lib.Integers.Int.repr (zOfInt 0))) = Int64.zero from rfl,
    hst]
  exact hQ m' hst

/-- The words below `k` zero, the rest `v0`'s. -/
def zeroed (v0 : Nat → val) (k : Nat) : Nat → val :=
  fun j => if j < k then .Vlong Int64.zero else v0 j

/-- `for (w = 0; w < m; ++w) set2[w] = 0;` -/
theorem wp_zeros {Q : Post} {le : temp_env} {m : mem} {b2 : block} {o2 : ptrofs}
    {v0 : Nat → val} {M : Nat} (harr : ArrayAt m .Mint64 b2 (base o2) v0 M)
    (hM : M < 2147483648) (hp : PTree.get id.set2 le = some (.Vptr b2 o2))
    (hm : PTree.get id.m le = some (.Vint (ir M)))
    (hQ : ∀ le' m', Keep psTemps le le' →
      ArrayAt m' .Mint64 b2 (base o2) (longs fun _ => Int64.zero) M →
      PlainAt m' b2 (Ptrofs.unsigned o2) (8 * M) → Unch m m' (· = b2) →
      Hybrid.Footprint.Agrees m [loc2 b2 o2 M] m' → Q.normal E0 empty_env le' m') :
    Wp xi ge Source.dense.fn.permset_core (NautyVerified.Logic.forLoop id.w id.m zero) Q
      empty_env le m := by
  let A (k : Nat) (le' : temp_env) (m' : mem) : Prop :=
    Keep psTemps le le' ∧ ArrayAt m' .Mint64 b2 (base o2) (zeroed v0 k) M ∧
    PlainAt m' b2 (Ptrofs.unsigned o2) (8 * k) ∧ Unch m m' (· = b2) ∧
    Hybrid.Footprint.Agrees m [loc2 b2 o2 M] m'
  have hb0 := harr.base_nonneg
  refine wp_forLoop id.w id.m _ M hM
    (fun k le' m' => k ≤ M ∧ PTree.get id.w le' = some (.Vint (ir k)) ∧ A k le' m')
    (fun k le' m' => k < M ∧ PTree.get id.w le' = some (.Vint (ir k)) ∧ A (k + 1) le' m')
    ?_ ?_ ?_ ?_ ?_
  · rintro k le' m' ⟨hk, hi, ho, -⟩
    exact ⟨hk, hi, by rw [ho _ (by decide)]; exact hm⟩
  · exact ⟨Nat.zero_le _, temps_gss _ _ _, Keep.set (by decide) (Keep.refl _ _),
      harr.congr (fun j _ => by simp [zeroed]),
      ⟨[], Mem.loadbytes_empty _ _ _ _ (by decide)⟩, Unch.refl _ _,
      Hybrid.Footprint.Agrees.refl _ _⟩
  · rintro k le' m' hk ⟨-, hi, ho, ha, ⟨ys, hys⟩, hu, hag⟩
    have hp' : PTree.get id.set2 le' = some (.Vptr b2 o2) := by
      rw [ho _ (by decide)]; exact hp
    refine wp_zero ha hM hp' hk hi ?_
    intro m2 hst
    refine ⟨rfl, hk, hi, ho, ?_, ?_, hu.trans (Unch.store hst rfl),
      hag.trans (Hybrid.Footprint.agrees_storeArr ha hk hst true)⟩
    · obtain ⟨m3, hst3, harr3, -⟩ := store_array ha hk (.Vlong Int64.zero) rfl
      rw [hst] at hst3
      cases hst3
      refine ArrayAt.congr harr3 ?_
      intro j _
      simp only [upd, zeroed]
      by_cases e : j = k
      · subst e; simp
      · rw [if_neg e]
        by_cases h1 : j < k
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · have he : elemOfs .Mint64 (intOfZ (Ptrofs.unsigned o2)) k =
          ZArith.BinInt.Z.add (Ptrofs.unsigned o2) (ZArith.BinInt.Z.of_nat (8 * k)) := by
        apply intOfZ_injective
        simp only [elemOfs, intOfZ_zOfInt, intOfZ_add, intOfZ_of_nat]
        rw [show csize .Mint64 = 8 from rfl]; push_cast; omega
      rw [he] at hst
      have h1 : Mem.loadbytes m2 b2 (Ptrofs.unsigned o2) (ZArith.BinInt.Z.of_nat (8 * k)) =
          some (ys.map memval.Byte) := by
        rw [Mem.loadbytes_store_other _ _ _ _ _ _ hst _ _ _ (.inr (.inr (.inl ?_)))]
        · exact hys
        · show intOfZ _ ≤ intOfZ _
          simp only [intOfZ_add]; exact Int.le_refl _
      have h2 := Mem.loadbytes_store_same _ _ _ _ _ _ hst
      rw [encode_long] at h2
      refine ⟨ys ++ encode_int 8 (Int64.unsigned Int64.zero), ?_⟩
      rw [zofNat_8k, List.map_append]
      exact Mem.loadbytes_concat _ _ _ _ _ _ _ h1 h2
        (by show intOfZ _ ≤ intOfZ _; simp only [intOfZ_of_nat]; exact Int.natCast_nonneg _)
        (by decide)
  · rintro k le' m' ⟨hkn, hi, ho, rest⟩
    exact ⟨hi, hkn, temps_gss _ _ _, Keep.set (by decide) ho, rest⟩
  · rintro le' m' ⟨-, -, ho, ha, hpl, hu, hag⟩
    exact hQ le' m' ho (ha.congr fun j hj => by simp [zeroed, hj, longs]) hpl hu hag

end NautyVerified.Proofs.PermsetCore
