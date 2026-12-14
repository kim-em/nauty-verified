import NautyVerified.Proofs.Refine.ActiveCopy

/-!
# Plain bytes survive changes to other blocks

`PlainAt.unch`: bytes of a block that `Unch` keeps (every load unchanged) stay plain. A byte
load (`Mint8unsigned`) of a plain byte is an `int`; the same load after the change is an
`int` too, which only a plain byte decodes to.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Common.AST CompCert4Lean.Common.Memdata
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word

private theorem one_byte {m m' : mem} {S : block → Prop} {b : block} {o : Z} {x : byte}
    (hu : Unch m m' S) (hb : ¬ S b)
    (h : Mem.loadbytes m b o (ZArith.BinInt.Z.of_nat 1) = some [memval.Byte x]) :
    ∃ y, Mem.loadbytes m' b o (ZArith.BinInt.Z.of_nat 1) = some [memval.Byte y] := by
  have hl := Mem.loadbytes_load .Mint8unsigned m b o _ h (by
    show ZArith.BinInt.Z.divide _ _
    exact ⟨o, by apply (Z_eq_iff _ _).2; simp [align_chunk]⟩)
  rw [← hu.load _ _ _ hb] at hl
  obtain ⟨bs, hbs, hv⟩ := Mem.load_loadbytes _ _ _ _ _ hl
  have hlen : bs.length = 1 := by rw [Mem.loadbytes_length _ _ _ _ _ hbs]; rfl
  rcases bs with _ | ⟨mv, _ | ⟨_, _⟩⟩
  · simp at hlen
  · cases mv with
    | Byte y => exact ⟨y, hbs⟩
    | Undef => simp only [decode_val, proj_bytes] at hv <;> cases hv
    | Fragment _ _ _ => simp only [decode_val, proj_bytes] at hv <;> cases hv
  · simp at hlen

theorem PlainAt.unch {m m' : mem} {S : block → Prop} {b : block} (hu : Unch m m' S) (hb : ¬ S b) :
    ∀ (len : Nat) (o : Z), PlainAt m b o len → PlainAt m' b o len
  | 0, o, _ => ⟨[], Mem.loadbytes_empty _ _ _ _ (by simp)⟩
  | len + 1, o, ⟨ys, hys⟩ => by
    have e : ZArith.BinInt.Z.of_nat (len + 1) =
        ZArith.BinInt.Z.add (ZArith.BinInt.Z.of_nat 1) (ZArith.BinInt.Z.of_nat len) := by
      apply (Z_eq_iff _ _).2; simp; omega
    rw [e] at hys
    obtain ⟨b1, b2, h1, h2, hcat⟩ := Mem.loadbytes_split _ _ _ _ _ _ hys (by simp) (by simp)
    have hl1 : b1.length = 1 := by rw [Mem.loadbytes_length _ _ _ _ _ h1]; rfl
    rcases b1 with _ | ⟨x, _ | ⟨_, _⟩⟩
    · simp at hl1
    · rcases ys with _ | ⟨y0, ys'⟩
      · simp at hcat
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at hcat
      obtain ⟨rfl, hcat⟩ := hcat
      obtain ⟨y, hy⟩ := one_byte hu hb h1
      obtain ⟨zs, hzs⟩ := PlainAt.unch hu hb len _ ⟨ys', by rw [h2, hcat]⟩
      refine ⟨y :: zs, ?_⟩
      rw [e]
      have := Mem.loadbytes_concat _ _ _ _ _ _ _ hy hzs (by simp) (by simp)
      simpa using this
    · simp at hl1

end NautyVerified.Proofs.Refine
