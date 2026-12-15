import Kraken.Tactics
import Kraken.X64.OmniSemantics

/-!
# Unrolled loops: per-copy proofs parametric in the copy index

The library for UR's design (`Sp/Fn/T3Unroll/Proto.lean`). An unrolled loop's copies differ only
in displacements and labels, so a literal program holds a block template `blk c` at directive
`I c` for every copy `c < U`. One `decide +kernel` lemma of the shape of `fetch_all` (resp.
`labels_all`) covers every copy; `fetch` (resp. `label_tbl`) turns it into the fetch hypothesis
of Kraken's `step_at` (resp. a `label!` rewrite) at a symbolic copy index. `chain` composes
per-copy steps by induction on the copy index.
-/

namespace Track4.Unroll
open Kraken (Layout WellFormedLayout)


/-- **The fetch of a block template at a symbolic copy index**: from the one kernel decision
`h` (every copy `c < U` of the program holds `blk c` at `I c`), directive `i` of copy `c`. -/
theorem fetch {p : Program} {blk : Nat → List Directive} {I : Nat → Nat} {U L : Nat}
    (h : ∀ c : Fin U, ∀ i : Fin L, p[I c + i]? = (blk c)[i]?)
    (hlen : ∀ c, (blk c).length = L) (c i : Nat) (hc : c < U) (hi : i < L) :
    p[I c + i]? = some ((blk c)[i]'(by rw [hlen]; exact hi)) := by
  rw [← List.getElem?_eq_getElem]; exact h ⟨c, hc⟩ ⟨i, hi⟩

/-- `fetch` at the block's first directive (`I c + 0` is not `I c` syntactically). -/
theorem fetch0 {p : Program} {blk : Nat → List Directive} {I : Nat → Nat} {U L : Nat}
    (h : ∀ c : Fin U, ∀ i : Fin L, p[I c + i]? = (blk c)[i]?)
    (hlen : ∀ c, (blk c).length = L) (c : Nat) (hc : c < U) (hi : 0 < L) :
    p[I c]? = some ((blk c)[0]'(by rw [hlen]; exact hi)) :=
  fetch h hlen c 0 hc hi

/-- **A label table at a symbolic index**: from the one kernel decision `h` (the first label
`lbl c` of the program is at `I c`, for every `c < U`), `label! (lbl c) = addrOf (I c)`. -/
theorem label_tbl {p : Program} [WellFormedLayout p] {lbl : Nat → String} {I : Nat → Nat} {U : Nat}
    (h : ∀ c : Fin U, p.findIdx? (·.isLabel (lbl c)) = some (I c)) (c : Nat) (hc : c < U) :
    @Kraken.Labels.label! p.toExecutable.labels (lbl c) = p.toExecutable.addrOf (I c) :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (h ⟨c, hc⟩))

/-- A single label (the concrete labels of a program). -/
theorem label_one {p : Program} [WellFormedLayout p] {l : String} {k : Nat}
    (h : p.findIdx? (·.isLabel l) = some k) :
    @Kraken.Labels.label! p.toExecutable.labels l = p.toExecutable.addrOf k :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf h)

/-- **Chain**: per-copy steps `I c → I (c + 1)` for `c < U` compose to `I c0 → I U`. -/
theorem chain {α : Type} {step : α → (α → Prop) → Prop} {I : Nat → α → Prop} {U : Nat}
    (h : ∀ c < U, ∀ s, I c s → Eventually step (I (c + 1)) s) :
    ∀ c ≤ U, ∀ s, I c s → Eventually step (I U) s := by
  suffices ∀ n c, c + n = U → ∀ s, I c s → Eventually step (I U) s from
    fun c hc => this (U - c) c (by omega)
  intro n
  induction n with
  | zero => intro c hc s hs; obtain rfl : c = U := by omega
            exact .done _ hs
  | succ n ih =>
    intro c hc s hs
    exact eventually_trans _ _ _ _ (h c (by omega) s hs) fun m hm => ih (c + 1) (by omega) m hm

/-- **Iterations**: a loop that from `I k` reaches `Q`, or `I (k + 1)` with `k + 1 < K`, reaches `Q`. -/
theorem iterate {α : Type} {step : α → (α → Prop) → Prop} {I : Nat → α → Prop} {Q : α → Prop} {K : Nat}
    (h : ∀ k, ∀ s, I k s → Eventually step (fun m => Q m ∨ (k + 1 < K ∧ I (k + 1) m)) s) :
    ∀ k, ∀ s, I k s → Eventually step Q s := by
  suffices ∀ n k, K - k ≤ n → ∀ s, I k s → Eventually step Q s from
    fun k s hs => this (K - k) k (Nat.le_refl _) s hs
  intro n
  induction n with
  | zero =>
    intro k hk s hs
    exact eventually_trans _ _ _ _ (h k s hs) fun m hm => by
      rcases hm with hq | ⟨hlt, _⟩
      · exact .done _ hq
      · omega
  | succ n ih =>
    intro k hk s hs
    exact eventually_trans _ _ _ _ (h k s hs) fun m hm => by
      rcases hm with hq | ⟨hlt, hi⟩
      · exact .done _ hq
      · exact ih (k + 1) (by omega) m hi

/-- The displacement `4 c` of copy `c` as the decoder writes it (`ConstExpr.int64 (Int64.ofNat n)`). -/
theorem disp_ofNat (n : Nat) : BitVec.ofInt 64 (Int64.ofNat n).toInt = BitVec.ofNat 64 n := by
  show BitVec.ofInt 64 (Int64.ofNat n).toBitVec.toInt = _
  rw [BitVec.ofInt_toInt]; rfl

end Track4.Unroll
