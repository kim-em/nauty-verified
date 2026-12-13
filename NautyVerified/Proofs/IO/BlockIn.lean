import NautyVerified.Proofs.IO.BlockOut

/-!
# The input machine: `inRunS`, `SysOK` and `Cursor`

The events `nv_read` emits, as `inRunS` checks them against the input:

* `byteEv ib pos b`: the volatile byte load of `nv_inbuf[pos]` returning `b`;
* `readEv ib r`: `nv_sysread(nv_inbuf, nvCap)` returning `r`.

`Cursor` moves over the text: a load at `pos < len` reads the byte at the
cursor (`cursor_load`); at `pos = len` a read returns the next chunk
(`cursor_refill`), or 0 once the text is exhausted (`cursor_eof`).
-/

namespace NautyVerified.Proofs.IO

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Word
open NautyVerified.Statement (InState Cells offsetOf longOf nvCap inStep)

/-- The volatile byte load of `nv_inbuf[pos]` returning `b`. -/
abbrev byteEv (ib : ident) (pos b : Nat) : event :=
  .Event_vload .Mint8unsigned ib (Ptrofs.repr (zOfInt pos)) (.EVint (ir b))

/-- `nv_sysread(nv_inbuf, nvCap)` returning `r`. -/
abbrev readEv (ib : ident) (r : Nat) : event :=
  .Event_syscall Statement.nameSysread [.EVptr_global ib Ptrofs.zero, .EVlong (lr nvCap)]
    (.EVlong (lr r))

/-! ## Runs -/

theorem inRunS_append_of {σ σ₁ σ₂ : InState} {t₁ t₂ : trace} (h₁ : inRunS σ t₁ = some σ₁)
    (h₂ : inRunS σ₁ t₂ = some σ₂) : inRunS σ (t₁ ++ t₂) = some σ₂ := by
  rw [inRunS_append, h₁]; exact h₂

theorem SysOK.nil (ib ob : ident) : SysOK ib ob [] := fun _ h => absurd h List.not_mem_nil

theorem offsetOf_repr {p : Nat} (h : p < 2 ^ 64) : offsetOf (Ptrofs.repr (zOfInt p)) = p := by
  unfold offsetOf
  rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]
  have : (((2 ^ 64 : Nat) : Int)) = 2 ^ 64 := by norm_cast
  omega

theorem longOf_lr {r : Int} (h0 : -2 ^ 63 ≤ r) (h1 : r < 2 ^ 63) : longOf (lr r) = r := by
  unfold longOf
  rw [intOfZ_Int64_signed, bv64_repr, intOfZ_zOfInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le_mul_two (by simp; omega) (by simp; omega)

theorem inRunS_byte {σ : InState} {ib : ident} {pos b : Nat} (hp : pos < 2 ^ 64)
    (h : σ.cells ib pos = some b) : inRunS σ [byteEv ib pos b] = some σ := by
  show (inStepS σ (byteEv ib pos b)).bind (fun s => some s) = some σ
  simp only [inStepS, offsetOf_repr hp, h, inStep, if_pos rfl]
  rfl

theorem sysOK_byte (ib : ident) (pos b : Nat) : SysOK ib ib [byteEv ib pos b] := by
  intro e he name args res hev
  simp only [List.mem_singleton] at he
  subst he; cases hev

theorem sysOK_read (ib : ident) (r : Nat) : SysOK ib ib [readEv ib r] := by
  intro e he name args res hev
  simp only [List.mem_singleton] at he
  subst he
  simp only [event.Event_syscall.injEq] at hev
  obtain ⟨rfl, rfl, rfl⟩ := hev
  refine ⟨fun _ => rfl, fun h => absurd h (by decide +kernel)⟩

theorem InOnly.nil : InOnly [] := fun _ h => absurd h List.not_mem_nil

theorem InOnly.append {t₁ t₂ : trace} (h₁ : InOnly t₁) (h₂ : InOnly t₂) : InOnly (t₁ ++ t₂) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- The shim calls of `t` are accepted reads of `ib`, and `t` writes nothing. -/
def SysIn (ib : ident) (t : trace) : Prop := SysOK ib ib t ∧ InOnly t

theorem SysIn.nil (ib : ident) : SysIn ib [] := ⟨SysOK.nil ib ib, InOnly.nil⟩

theorem SysIn.append {ib : ident} {t₁ t₂ : trace} (h₁ : SysIn ib t₁) (h₂ : SysIn ib t₂) :
    SysIn ib (t₁ ++ t₂) := ⟨SysOK.append h₁.1 h₂.1, InOnly.append h₁.2 h₂.2⟩

theorem sysIn_byte (ib : ident) (pos b : Nat) : SysIn ib [byteEv ib pos b] := by
  refine ⟨sysOK_byte ib pos b, fun e he => ?_⟩
  simp only [List.mem_singleton] at he
  subst he; exact .inl ⟨_, _, _, _, rfl⟩

theorem sysIn_read (ib : ident) (r : Nat) : SysIn ib [readEv ib r] := by
  refine ⟨sysOK_read ib r, fun e he => ?_⟩
  simp only [List.mem_singleton] at he
  subst he; exact .inr ⟨_, _, rfl⟩

/-! ## `Cells` -/

theorem cells_set_get (c : Cells) (id : ident) (l : List Nat) {i : Nat} (hi : i < l.length) :
    c.set id 0 (l.map some) id (i : Int) = some l[i]! := by
  unfold Cells.set
  rw [if_pos ⟨rfl, by omega, by simp; omega⟩]
  simp only [Int.sub_zero, Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.join_some, getElem!_pos l i hi]

/-! ## The cursor -/

theorem Cursor.bytes {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) : ∀ b ∈ rem, b < 256 := h.2.2.2.1

theorem Cursor.chunks {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) : ∀ c ∈ σ.rest, c ≠ [] ∧ c.length ≤ nvCap := h.2.2.1

theorem Cursor.le {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) : pos ≤ len ∧ len ≤ nvCap := ⟨h.1, h.2.1⟩

/-- A load at `pos < len` returns the byte at the cursor. -/
theorem cursor_load {ib : ident} {σ : InState} {pos len : Nat} {b : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len (b :: rem)) (hlt : pos < len) :
    σ.cells ib pos = some b ∧ b < 256 ∧ Cursor ib σ (pos + 1) len rem := by
  obtain ⟨hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩ := h
  have hpc : pos < cur.length := by omega
  rw [List.drop_eq_getElem_cons hpc, List.cons_append] at hrem
  obtain ⟨rfl, rfl⟩ := List.cons.inj hrem
  refine ⟨?_, hby _ List.mem_cons_self, by omega, hln, hch, fun b hb => hby b (List.mem_cons_of_mem _ hb),
    cur, hcl, hcells, rfl⟩
  rw [hcells pos hlt, getElem!_pos cur pos hpc]

/-- Below `len` some text is left. -/
theorem cursor_ne_nil {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) (hlt : pos < len) : rem ≠ [] := by
  obtain ⟨-, -, -, -, cur, hcl, -, hrem⟩ := h
  have hp : pos < cur.length := by omega
  rw [hrem, List.drop_eq_getElem_cons hp]
  exact List.cons_ne_nil _ _

/-- At `pos = len` the text left is the chunks not yet returned. -/
theorem cursor_at_end {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) (he : pos = len) : rem = σ.rest.flatten := by
  obtain ⟨-, -, -, -, cur, hcl, -, hrem⟩ := h
  rw [hrem, List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- At `pos = len` with the chunk `c` next, `read` returns `c`. -/
theorem cursor_refill {ib : ident} {σ : InState} {pos len : Nat} {rem : List Nat}
    (h : Cursor ib σ pos len rem) (he : pos = len) {c : List Nat} {rest : List (List Nat)}
    (hr : σ.rest = c :: rest) :
    inRunS σ [readEv ib c.length] = some ⟨σ.cells.set ib 0 (c.map some), rest⟩ ∧
      Cursor ib ⟨σ.cells.set ib 0 (c.map some), rest⟩ 0 c.length rem ∧
      0 < c.length ∧ c.length ≤ nvCap := by
  have hflat := cursor_at_end h he
  obtain ⟨-, -, hch, hby, -⟩ := h
  have hc := hch c (by rw [hr]; exact List.mem_cons_self)
  have hc0 : 0 < c.length := List.length_pos_iff.2 hc.1
  have hcap : c.length ≤ nvCap := hc.2
  have hnv : nvCap = 32768 := rfl
  refine ⟨?_, ⟨Nat.zero_le _, hcap, fun d hd => hch d (by rw [hr]; exact List.mem_cons_of_mem _ hd),
    hby, c, rfl, fun i hi => cells_set_get _ _ _ hi, ?_⟩, hc0, hcap⟩
  · show (inStepS σ (readEv ib c.length)).bind (fun s => some s) = _
    have hl0 : longOf (lr (c.length : Int)) ≠ 0 := by
      rw [longOf_lr (by omega) (by omega)]; omega
    have hA : longOf (lr (c.length : Int)) = c.length := longOf_lr (by omega) (by omega)
    have hB : longOf (lr (nvCap : Int)) = nvCap := longOf_lr (by rw [hnv]; omega) (by rw [hnv]; omega)
    have hz : offsetOf Ptrofs.zero = 0 := rfl
    have hne : ¬ ((c.length : Int) = 0) := by omega
    have hle : (c.length : Int) ≤ (nvCap : Int) := by omega
    simp only [inStepS, inStep, if_pos rfl, if_neg hl0, hr, hA, hB, hz, hne, hle, ite_true, ite_false,
      true_and, and_self]
    rfl
  · rw [hflat, hr]; simp

/-- At the end of the text, the cursor is at `pos = len`, `read` returns 0 and
the cursor restarts at `(0, 0)`. -/
theorem cursor_eof {ib : ident} {σ : InState} {pos len : Nat} (h : Cursor ib σ pos len []) :
    pos = len ∧ σ.rest = [] ∧ inRunS σ [readEv ib 0] = some σ ∧ Cursor ib σ 0 0 [] := by
  obtain ⟨hpl, hln, hch, hby, cur, hcl, hcells, hrem⟩ := h
  have h1 := (List.append_eq_nil_iff.1 hrem.symm)
  have hpe : pos = len := by
    have := List.drop_eq_nil_iff.1 h1.1; omega
  have hrest : σ.rest = [] := by
    cases hr : σ.rest with
    | nil => rfl
    | cons c rest =>
      have hc := (hch c (by rw [hr]; exact List.mem_cons_self)).1
      rw [hr, List.flatten_cons] at h1
      exact absurd (List.append_eq_nil_iff.1 h1.2).1 hc
  refine ⟨hpe, hrest, ?_, Nat.le_refl _, Nat.zero_le _, hch, hby, [], rfl, fun i hi => absurd hi
    (Nat.not_lt_zero _), by simp [hrest]⟩
  show (inStepS σ (readEv ib 0)).bind (fun s => some s) = _
  have hl0 : longOf (lr ((0 : Nat) : Int)) = 0 := longOf_lr (by omega) (by omega)
  simp only [inStepS, inStep, if_pos rfl, hl0, hrest, true_or]
  rfl

end NautyVerified.Proofs.IO
