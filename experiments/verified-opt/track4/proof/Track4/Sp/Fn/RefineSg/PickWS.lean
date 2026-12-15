import Track4.Sp.Fn.RefineSg.PickC

/-!
# `refine_sg`'s splitter choice (sparse iteration 7): the states at the eleven trapped jccs

In the sparse ELF the pick's eleven jccs (`refineSgProg` 344, 353..417 step 8, 442) jump into
sparse F (`t3s_tp963` / `t3s_tp887` / `t3s_tp950`); in `refineSgProg` they are traps. The
`refineSgProg` runs of the pick therefore stop at them, in a state giving both outcomes:

* `T344` (the `jle` at 344): taken, `SegPick963`'s hypotheses; not taken, `pk_345`'s;
* `TP j` (the `jge` of probe `j`, at `345 + 8 j`): taken, `SegPick887`'s hypotheses at `i = j`;
  not taken, `ProbeIn (j + 1)` (probe `j + 1`'s hypotheses; for `j = 9`, `pk_last`'s);
* `T442` (the `jle` at 442): `PassIn`; taken, the trivial pass's condition; not taken, the
  nontrivial pass's.

`PkStop A k`: the finish (692), or one of the traps (344 only for `k = 0`; probe `j ≥ k`), with
the addresses `A`.
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

/-- Probe `k`'s hypotheses (at directive `338 + 8 k`). -/
structure ProbeIn (t : MachineData) (P : RP) (st : RefineSt P.n) (k : Nat) (V : BV)
    (m : MachineData) : Prop where
  scan : PkScan t P st V m
  hk : k ≤ st.queue.size
  hb : ∀ j < k, ¬ st.ptn[st.queue[j]!]! ≤ P.level
  rbx : m.regs.rbx.toBitVec = P.p2
  rdi : m.regs.rdi.toBitVec.setWidth 32 = BitVec.ofNat 32 st.queue.size

/-- `SegPick963`'s (`pk_748`'s) hypotheses. -/
structure In963 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (m : MachineData) :
    Prop where
  scan : PkScan t P st V m
  hc : st.ptn[st.queue[0]!]! ≤ P.level
  rbx : m.regs.rbx.toBitVec = P.p2
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[0]!
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[0]!
  rbp : m.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[0]!)

/-- `SegPick887`'s (`pk_hit`'s) hypotheses at `i`. -/
structure In887 (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (i : Nat)
    (m : MachineData) : Prop where
  scan : PkScan t P st V m
  hi : i < min st.queue.size 10
  hc : st.ptn[st.queue[i]!]! ≤ P.level
  hb : ∀ j < i, ¬ st.ptn[st.queue[j]!]! ≤ P.level
  rcx : m.regs.rcx.toBitVec = cellAddr 4 P.p2 i
  rdx : m.regs.rdx.toBitVec = BitVec.ofNat 64 st.queue[i]!
  rax : m.regs.rax.toBitVec = BitVec.ofNat 64 st.queue[i]!
  rbp : m.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[i]!)

/-- The state at the `jle` 344 (`jle L40de80`, `t3s_tp963`). -/
def T344 (t : MachineData) (P : RP) (st : RefineSt P.n) (m : MachineData) : Prop :=
  (CondCode.le.interp m.status = true → ∃ V, In963 t P st V m) ∧
  (CondCode.le.interp m.status = false → ∃ V, PkScan t P st V m ∧
    ¬ st.ptn[st.queue[0]!]! ≤ P.level ∧ m.regs.rbx.toBitVec = P.p2)

/-- The state at probe `j`'s `jge` (`345 + 8 j`, `jge L40de83`, `t3s_tp887`). -/
def TP (t : MachineData) (P : RP) (st : RefineSt P.n) (j : Nat) (m : MachineData) : Prop :=
  (CondCode.ge.interp m.status = true → ∃ V, In887 t P st V j m) ∧
  (CondCode.ge.interp m.status = false → ∃ V, ProbeIn t P st (j + 1) V m)

/-- The state at the `jle` 442 (`jle L40deda`, `t3s_tp950`). -/
def T442 (t : MachineData) (P : RP) (st : RefineSt P.n) (m : MachineData) : Prop :=
  st.numcells < P.n ∧
  ∃ V', PassIn t P (preSplit (RefineSt.position P.level st) st)
      st.queue[RefineSt.position P.level st]! V' m ∧
    (CondCode.le.interp m.status = true →
      st.ptn[st.queue[RefineSt.position P.level st]!]! ≤ P.level) ∧
    (CondCode.le.interp m.status = false →
      P.level < st.ptn[st.queue[RefineSt.position P.level st]!]! ∧
      m.regs.r9.toBitVec.setWidth 16 = BitVec.ofInt 16 (V'.st1 + 1))

/-- Where the pick's `refineSgProg` runs stop (from probe `k` on). -/
def PkStop (t : MachineData) (P : RP) (st : RefineSt P.n) (A : Nat → Int64) (k : Nat)
    (s' : MachineState) : Prop :=
  (s'.pc = A 692 ∧ P.n ≤ st.numcells ∧ ∃ V', FinEntry t P st V' s'.data) ∨
  (k = 0 ∧ s'.pc = A 344 ∧ T344 t P st s'.data) ∨
  (∃ j, k ≤ j ∧ 1 ≤ j ∧ j ≤ 9 ∧ s'.pc = A (345 + 8 * j) ∧ TP t P st j s'.data) ∨
  (s'.pc = A 442 ∧ T442 t P st s'.data)

theorem pkStop_mono {t : MachineData} {P : RP} {st : RefineSt P.n} {A : Nat → Int64} {k k' : Nat}
    (hk : k ≤ k') {s' : MachineState} (h : PkStop t P st A k' s') : PkStop t P st A k s' := by
  rcases h with h | ⟨h0, h⟩ | ⟨j, hj, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by omega, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, by omega, h⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem pkStop_tp {t : MachineData} {P : RP} {st : RefineSt P.n} {A : Nat → Int64} {k : Nat}
    (j : Nat) (hk : k ≤ j) (h1 : 1 ≤ j) (h9 : j ≤ 9) {s' : MachineState}
    (hpc : s'.pc = A (345 + 8 * j)) (h : TP t P st j s'.data) : PkStop t P st A k s' :=
  Or.inr (Or.inr (Or.inl ⟨j, hk, h1, h9, hpc, h⟩))

theorem pkStop_442 {t : MachineData} {P : RP} {st : RefineSt P.n} {A : Nat → Int64} {k : Nat}
    {s' : MachineState} (hpc : s'.pc = A 442) (h : T442 t P st s'.data) : PkStop t P st A k s' :=
  Or.inr (Or.inr (Or.inr ⟨hpc, h⟩))

theorem pk_evBind {e : Kraken.Executable Instr ConstExpr} {P Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (step1 e) P s) (k : ∀ m, P m → Eventually (step1 e) Q m) :
    Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h k

theorem pk_evPost {e : Kraken.Executable Instr ConstExpr} {P Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (step1 e) P s) (k : ∀ m, P m → Q m) :
    Eventually (step1 e) Q s :=
  eventually_trans _ _ _ _ h fun m hm => .done _ (k m hm)

/-! ## Condition codes after `cmp` of two values below `2^31` -/

theorem pk_cc_le {a b : Nat} {s : StatusFlags} (hsf : s.sf = decide (a < b)) (hof : s.of = false)
    (hzf : s.zf = decide (a = b)) : CondCode.le.interp s = decide (a ≤ b) := by
  simp only [CondCode.interp, hsf, hof, hzf]
  by_cases h : a < b
  · have h2 : a ≤ b := Nat.le_of_lt h
    simp [h, h2]
  · by_cases h' : a = b
    · subst h'; simp
    · have h2 : ¬ a ≤ b := by omega
      simp [h, h', h2]

theorem pk_cc_ge {a b : Nat} {s : StatusFlags} (hsf : s.sf = decide (a < b)) (hof : s.of = false) :
    CondCode.ge.interp s = decide (b ≤ a) := by
  simp only [CondCode.interp, hsf, hof]
  by_cases h : a < b
  · have h2 : ¬ b ≤ a := by omega
    simp [h, h2]
  · have h2 : b ≤ a := by omega
    simp [h, h2]

/-- `PassIn` after the choice of `pos` (`pk_out`'s body). -/
theorem pk_passIn {t : MachineData} {P : RP} {st : RefineSt P.n} {d : MachineData} {V : BV}
    {pos : Nat}
    (hpos : RefineSt.position P.level st = pos) (hp : pos < st.queue.size)
    (hsti : StI P st) (hrep : Rep P V st)
    (fr' : RSF → Int) (w2' : Nat → Int)
    (hw2 : ∀ i < st.queue.size - 1,
      w2' i = if i = pos then V.w2 (st.queue.size - 1) else V.w2 i)
    (h24 : BitVec.ofInt 32 (fr' .s24) = BitVec.ofNat 32 (st.queue.size - 1))
    (h28 : BitVec.ofInt 64 (fr' .s28) = BitVec.ofNat 64 (mash st.longcode st.queue[pos]!))
    (h40 : BitVec.ofInt 64 (fr' .s40) = P.p2)
    (hat : At t P { V with fr := fr', w2 := w2', aw := pkAw V.aw st.queue[pos]! } d)
    (hregs : LoopRegs P d)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 (4 * st.queue[pos]!))
    (hrax : d.regs.rax.toBitVec = BitVec.ofInt 64 V.st1) :
    PassIn t P (preSplit (RefineSt.position P.level st) st) st.queue[RefineSt.position P.level st]!
      { V with fr := fr', w2 := w2', aw := pkAw V.aw st.queue[pos]! } d := by
  rw [hpos]
  exact ⟨hat, pk_rep hrep hp fr' w2' hw2 h24, pk_sti hsti hp, hregs,
    pk_queue_lt hsti hp, hrbp, by rw [pk_preSplit_lc]; exact h28, hrax, h40,
    by rw [pk_preSplit_lc]; unfold mash; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide),
    hsti.valid.queue.starts _ ((hsti.valid.queue.set.mem _).1
      (by rw [getElem!_pos st.queue pos hp]; exact Array.getElem_mem_toList ..))⟩

end Track4.Sp.Fn.RefineSg
