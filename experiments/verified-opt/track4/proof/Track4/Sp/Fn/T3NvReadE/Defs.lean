import Track4.Sp.Fn.T3NvRead.Spec

/-!
# `t3s_nv_read_e`: the contract's definitions and their pure facts

* `ReadsN I xs J`: `xs.length` successive `nv_read` readings (`ReadsAs`), in order, from the
  input `I` to `J` (a chain of `ReadsAs`; the input after each reading is the next one's input).
* `EFr S pe nde k ev`: the caller's (`main`'s) edge-loop state, with `S` the caller's `rsp`: the
  loop counter slot `16(S) = k`, the array pointer slot `96(S) = pe` and the `nde` 4-byte cells of
  `e` at `pe`.
* `fillE ev k ys`: `ev` with `e[k + j] = ys[j]` for `j < ys.length`.
* `NvReadEPre` / `NvReadEPost`: the contract (stated in `Spec.lean`).
-/

namespace Track3.SpNvReadE

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell CellsAt upd OS decimal)
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn

/-- `xs.length` successive `nv_read` readings: from `I`, reading `xs[0]` leaves the input from
which `xs[1]` is read, and so on; `J` is what is left after the last. -/
inductive ReadsN : List UInt8 → List Int → List UInt8 → Prop
  | nil (I : List UInt8) : ReadsN I [] I
  | cons {I mid J : List UInt8} {x : Int} {xs : List Int} :
      ReadsAs I x mid → ReadsN mid xs J → ReadsN I (x :: xs) J

/-- The caller's edge-loop state (`S` = the caller's `rsp`): `16(S) = k`, `96(S) = pe` and the
`nde` cells of `e` at `pe`. -/
def EFr (S : BitVec 64) (pe nde k : Nat) (ev : Nat → Int) : Mem 64 → Prop :=
  cell 8 (S + 16) (k : Int) ⋆ (cell 8 (S + 96) (pe : Int) ⋆ CellsAt 4 (BitVec.ofNat 64 pe) ev nde)

/-- `ev` with `e[k + j] = ys[j]` for `j < ys.length`. -/
def fillE (ev : Nat → Int) (k : Nat) (ys : List Int) : Nat → Int :=
  fun j => if k ≤ j ∧ j < k + ys.length then ys.getD (j - k) 0 else ev j

/-! ## `ReadsN` -/

theorem ReadsN.append : ∀ {I L M : List UInt8} {as bs : List Int},
    ReadsN I as L → ReadsN L bs M → ReadsN I (as ++ bs) M
  | _, _, _, [], _, .nil _, h => h
  | _, _, _, _ :: _, _, .cons h1 h2, h => .cons h1 (ReadsN.append h2 h)

theorem ReadsN.single {I J : List UInt8} {x : Int} (h : ReadsAs I x J) : ReadsN I [x] J :=
  .cons h (.nil _)

/-- Split a chain after `n` readings. -/
theorem ReadsN.split : ∀ (n : Nat) {I J : List UInt8} {xs : List Int}, ReadsN I xs J →
    ∃ L, ReadsN I (xs.take n) L ∧ ReadsN L (xs.drop n) J
  | 0, I, _, _, h => ⟨I, by simpa using ReadsN.nil I, by simpa using h⟩
  | _ + 1, I, _, [], h => ⟨I, by simpa using ReadsN.nil I, by cases h; simpa using ReadsN.nil I⟩
  | n + 1, _, _, _ :: _, .cons h1 h2 => by
    obtain ⟨L, hL1, hL2⟩ := ReadsN.split n h2
    exact ⟨L, by simpa using ReadsN.cons h1 hL1, by simpa using hL2⟩

/-- The whitespace before a number is the input's longest whitespace prefix, so a reading of a
given number from a given input leaves a determined rest. -/
theorem ws_eq : ∀ (ws ws' A B : List UInt8), (∀ c ∈ ws, IsSpace c) → (∀ c ∈ ws', IsSpace c) →
    (∀ c ∈ A.head?, ¬ IsSpace c) → (∀ c ∈ B.head?, ¬ IsSpace c) → ws ++ A = ws' ++ B →
    ws = ws' ∧ A = B
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: _, A, _, _, hws', hA, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (hws' c (List.mem_cons_self ..)) (hA c rfl)
  | c :: _, [], _, B, hws, _, _, hB, h => by
    simp only [List.nil_append, List.cons_append] at h
    subst h
    exact absurd (hws c (List.mem_cons_self ..)) (hB c rfl)
  | a :: ws, c :: ws', A, B, hws, hws', hA, hB, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := ws_eq ws ws' A B (fun x hx => hws x (List.mem_cons_of_mem _ hx))
      (fun x hx => hws' x (List.mem_cons_of_mem _ hx)) hA hB h
    exact ⟨by rw [h1], h2⟩

theorem decimal_head_ns (x : Int) (L : List UInt8) : ∀ c ∈ (decimal x ++ L).head?, ¬ IsSpace c := by
  obtain ⟨d, D, hdD, hd, -, -⟩ := Track3.SpNvRead.decimal_head x
  intro c hc
  rw [hdD] at hc
  simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
  subst hc
  rcases hd with hd | hd
  · subst hd; exact not_space_45
  · exact not_space_of_digit hd

theorem ReadsAs.det {I r r' : List UInt8} {x : Int} (h : ReadsAs I x r) (h' : ReadsAs I x r') :
    r = r' := by
  obtain ⟨ws, hws, hI, -⟩ := h
  obtain ⟨ws', hws', hI', -⟩ := h'
  rw [hI', List.append_assoc, List.append_assoc] at hI
  obtain ⟨-, h2⟩ := ws_eq _ _ _ _ hws hws' (decimal_head_ns x r) (decimal_head_ns x r') hI.symm
  exact List.append_cancel_left h2

theorem ReadsN.det : ∀ {I J J' : List UInt8} {xs : List Int}, ReadsN I xs J → ReadsN I xs J' →
    J = J'
  | _, _, _, [], .nil _, .nil _ => rfl
  | _, _, _, _ :: _, .cons h1 h2, .cons h1' h2' => by
    have := ReadsAs.det h1 h1'
    subst this
    exact ReadsN.det h2 h2'

/-- The input in `main`'s format, read by `nv_read` `ys.length` times. -/
theorem linesLeft_readsN : ∀ (ys : List Int) {zs : List Int} {I : List UInt8},
    LinesLeft (ys ++ zs) I → (∀ y ∈ ys, -2 ^ 63 ≤ y ∧ y < 2 ^ 63) →
    ∃ J, ReadsN I ys J ∧ LinesLeft zs J
  | [], _, I, h, _ => ⟨I, .nil I, by simpa using h⟩
  | y :: ys, zs, I, h, hb => by
    rw [List.cons_append] at h
    obtain ⟨h1, h2⟩ := readsAs_lines h (hb y (List.mem_cons_self ..)).1
      (hb y (List.mem_cons_self ..)).2
    obtain ⟨J, hJ1, hJ2⟩ := linesLeft_readsN ys h2 (fun z hz => hb z (List.mem_cons_of_mem _ hz))
    exact ⟨J, .cons h1 hJ1, hJ2⟩

/-! ## `fillE` -/

theorem fillE_nil (ev : Nat → Int) (k : Nat) : fillE ev k [] = ev := by
  funext j; simp only [fillE, List.length_nil, Nat.add_zero]; rw [if_neg (by omega)]

theorem fillE_snoc (ev : Nat → Int) (k : Nat) (ys : List Int) (y : Int) :
    upd (fillE ev k ys) (k + ys.length) y = fillE ev k (ys ++ [y]) := by
  funext j
  unfold upd fillE
  simp only [List.length_append, List.length_singleton]
  by_cases h : j = k + ys.length
  · subst h
    simp [List.getD_eq_getElem?_getD]
  · rw [if_neg h]
    by_cases h' : k ≤ j ∧ j < k + ys.length
    · rw [if_pos h', if_pos ⟨h'.1, by omega⟩]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j - k < ys.length by omega)]
    · rw [if_neg h', if_neg (by omega)]

theorem take_succ_getD {xs : List Int} {j : Nat} (h : j < xs.length) :
    xs.take (j + 1) = xs.take j ++ [xs.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem drop_getD {xs : List Int} {j : Nat} (h : j < xs.length) :
    xs.drop j = xs.getD j 0 :: xs.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

end Track3.SpNvReadE
