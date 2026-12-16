import Track4.Sp.Fn.T3Isautom.Head
import Track4.Sp.Fn.T3Isautom.Back
import Track4.Sp.Fn.T3Isautom.Disp
import Track4.Sp.Fn.T3Isautom.Exit

/-!
# `t3s_isautom`: the body (22..122)

The two x4 loops of row `c` (measure `2 (d - j) + [s = 4]`), the row loop (`n - c`), the exits:
from `Head v0 0` to gcc's `Fin0`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 100000

namespace Track3.SpIsautom

open Track4 (CellsAt cell cellAddr arrInt)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg

section
variable (t : MachineData) (ra : Int64) {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64)
  (L : SgLoc) (pp : BitVec 64) (perm : Array Nat) (Z : Mem 64 → Prop) (b : NausparseF → Int)
variable [WellFormedLayout iaProg]

theorem ev_pc {Q : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (k : Eventually (step1 iaProg.toExecutable) Q ⟨st.data, a⟩) :
    Eventually (step1 iaProg.toExecutable) Q st := by
  obtain ⟨sd, pc⟩ := st
  dsimp only at h
  subst h
  exact k

theorem ev_then {P Q : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 iaProg.toExecutable) P st)
    (k : ∀ s, P s → Eventually (step1 iaProg.toExecutable) Q s) :
    Eventually (step1 iaProg.toExecutable) Q st :=
  eventually_trans _ _ _ _ h k

theorem mloop (v0 c : Nat) : ∀ (μ s j : Nat) (st : MachineState),
    MarkS t ra G sg L pp perm Z b v0 c s j st →
    2 * ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j) + (if s = 4 then 1 else 0) ≤ μ →
    Eventually (step1 iaProg.toExecutable) (ChkE t ra G sg L pp perm Z b v0 c) st := by
  intro μ
  induction μ with
  | zero =>
    intro s j st h hμ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs4, hjd, hjl, -⟩ := h
    split at hμ
    · omega
    · have := hjl (by omega); omega
  | succ μ ih =>
    intro s j st h hμ
    have h' := h
    obtain ⟨hpc, -, -, -, -, -, -, -, -, -, -, hs4, hjd, hjl, -⟩ := h
    by_cases hs : s = 4
    · subst hs
      refine ev_pc hpc (ev_then (mback t ra G sg L pp perm Z b v0 c j st.data
        (by rw [← hpc]; exact h')) fun s' hs' => ?_)
      rcases hs' with hs' | hs'
      · exact ih 0 j s' hs' (by split at hμ <;> split <;> omega)
      · exact .done _ hs'
    · have hj := hjl (by omega)
      refine ev_pc hpc (ev_then (mslot t ra G sg L pp perm Z b v0 c s j (by omega) st.data
        (by rw [← hpc]; exact h')) fun s' hs' => ih (s + 1) (j + 1) s' hs' ?_)
      split at hμ <;> split <;> omega

theorem cloop (v0 c : Nat) : ∀ (μ s j : Nat) (st : MachineState),
    ChkS t ra G sg L pp perm Z b v0 c s j st →
    2 * ((Hex.GraphIso.Nauty.Sparse.Graph.ofGraph G).degree c - j) + (if s = 4 then 1 else 0) ≤ μ →
    Eventually (step1 iaProg.toExecutable)
      (fun st => Next t ra G sg L pp perm Z b v0 c st ∨
        ExitAt t ra G sg L pp perm Z b v0 113 false st) st := by
  intro μ
  induction μ with
  | zero =>
    intro s j st h hμ
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hs4, hjd, hjl, -⟩ := h
    split at hμ
    · omega
    · have := hjl (by omega); omega
  | succ μ ih =>
    intro s j st h hμ
    have h' := h
    obtain ⟨hpc, -, -, -, -, -, -, -, -, -, hs4, hjd, hjl, -⟩ := h
    by_cases hs : s = 4
    · subst hs
      refine ev_pc hpc (ev_then (cback t ra G sg L pp perm Z b v0 c j st.data
        (by rw [← hpc]; exact h')) fun s' hs' => ?_)
      rcases hs' with hs' | hs'
      · exact ih 0 j s' hs' (by split at hμ <;> split <;> omega)
      · exact .done _ (Or.inl hs')
    · have hj := hjl (by omega)
      refine ev_pc hpc (ev_then (cslot t ra G sg L pp perm Z b v0 c s j (by omega) st.data
        (by rw [← hpc]; exact h')) fun s' hs' => ?_)
      rcases hs' with hs' | hs'
      · exact ih (s + 1) (j + 1) s' hs' (by split at hμ <;> split <;> omega)
      · exact .done _ (Or.inr hs')

/-- Row `c`: from `.Lia_i` to `.Lia_next` or the false exit. -/
theorem row_spec (v0 c : Nat) (st : MachineState) (h : Head t ra G sg L pp perm Z b v0 c st) :
    Eventually (step1 iaProg.toExecutable)
      (fun st => Next t ra G sg L pp perm Z b v0 c st ∨
        ExitAt t ra G sg L pp perm Z b v0 113 false st) st := by
  refine ev_pc h.1 (ev_then (head_a t ra G sg L pp perm Z b v0 c st.data (by rw [← h.1]; exact h))
    fun s0 h0 => ?_)
  rcases h0 with h0 | h0
  · exact .done _ (Or.inl h0)
  refine ev_pc h0.1 (ev_then (head_b t ra G sg L pp perm Z b v0 c s0.data (by rw [← h0.1]; exact h0))
    fun s1 h1 => ?_)
  rcases h1 with h1 | h1 | h1
  · exact .done _ (Or.inl h1)
  · exact .done _ (Or.inr h1)
  refine ev_pc h1.1 (ev_then (mdisp t ra G sg L pp perm Z b v0 c s1.data (by rw [← h1.1]; exact h1))
    fun s2 ⟨s, h2⟩ => ?_)
  refine ev_then (mloop t ra G sg L pp perm Z b v0 c _ s 0 s2 h2 (Nat.le_refl _)) fun s3 h3 => ?_
  refine ev_pc h3.1 (ev_then (cdisp t ra G sg L pp perm Z b v0 c s3.data (by rw [← h3.1]; exact h3))
    fun s4 ⟨s', h4⟩ => ?_)
  exact cloop t ra G sg L pp perm Z b v0 c _ s' 0 s4 h4 (Nat.le_refl _)

/-- The exits: `ExitAt 111 true` or `ExitAt 113 false` to `Fin0`. -/
theorem exit_spec (v0 : Nat) (st : MachineState)
    (h : ExitAt t ra G sg L pp perm Z b v0 111 true st ∨
      ExitAt t ra G sg L pp perm Z b v0 113 false st) :
    Eventually (step1 iaProg.toExecutable) (Fin0 t ra G sg L pp perm Z b) st := by
  rcases h with h | h
  · refine ev_pc h.1 (ev_then (tru_spec t ra G sg L pp perm Z b v0 st.data (by rw [← h.1]; exact h))
      fun s1 h1 => ?_)
    exact ev_pc h1.1 (ret_spec t ra G sg L pp perm Z b v0 true s1.data (by rw [← h1.1]; exact h1))
  · refine ev_pc h.1 (ev_then (fls_spec t ra G sg L pp perm Z b v0 st.data (by rw [← h.1]; exact h))
      fun s1 h1 => ?_)
    exact ev_pc h1.1 (ret_spec t ra G sg L pp perm Z b v0 false s1.data (by rw [← h1.1]; exact h1))

/-- The row loop: from `Head v0 c` to `Fin0`. -/
theorem rows_spec (v0 : Nat) : ∀ (k c : Nat) (st : MachineState), n - c ≤ k →
    Head t ra G sg L pp perm Z b v0 c st →
    Eventually (step1 iaProg.toExecutable) (Fin0 t ra G sg L pp perm Z b) st := by
  intro k
  induction k with
  | zero =>
    intro c st hk h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcn, -⟩ := h
    omega
  | succ k ih =>
    intro c st hk h
    refine ev_then (row_spec t ra G sg L pp perm Z b v0 c st h) fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · refine ev_pc h1.1 (ev_then (next_spec t ra G sg L pp perm Z b v0 c s1.data
        (by rw [← h1.1]; exact h1)) fun s2 h2 => ?_)
      rcases h2 with h2 | h2
      · exact ih (c + 1) s2 (by omega) h2
      · exact exit_spec t ra G sg L pp perm Z b v0 s2 (Or.inl h2)
    · exact exit_spec t ra G sg L pp perm Z b v0 s1 (Or.inr h1)

end

end Track3.SpIsautom
