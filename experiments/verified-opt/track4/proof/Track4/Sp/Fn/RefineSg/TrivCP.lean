import Track4.Sp.Fn.RefineSg.TrivPure

/-!
# `refine_sg`'s trivial pass: the scan's machine/model relations (pure)

`MkRel`: a mark array holds the stamp exactly where the model's array holds `1`. `W4Rel`: `HITCELL`
holds the touched cells. `markStep_skip`/`markStep_mark`: the two cases of one neighbour.
-/

namespace Track4.Sp.Fn.RefineSg
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep)
open Track4.Sparse Track4.NautyState Track4.SparseDispatch

/-- `mk` holds `stv` exactly at the model's `1`s (below `n`). -/
def MkRel (mc n : Nat) (mk : Nat → Int) (stv : Int) (a : Array Nat) : Prop :=
  ∀ i < mc, (mk i = stv ↔ i < n ∧ a[i]! = 1)

/-- `HITCELL` holds the touched cells. -/
def W4Rel (w4 : Nat → Int) (a : Array Nat) : Prop := ∀ i < a.size, w4 i = (a[i]! : Int)

theorem mkRel_init {mc n : Nat} {mk : Nat → Int} {stv : Int} (h : ∀ i < mc, mk i < stv) :
    MkRel mc n mk stv (Array.replicate n 0) := fun i hi => by
  rw [getElem!_replicate0]
  have := h i hi
  constructor
  · intro e; omega
  · intro ⟨_, e⟩; cases e

theorem w4Rel_init (w4 : Nat → Int) : W4Rel w4 #[] := fun i hi => by simp at hi

theorem mkRel_set {mc n : Nat} {mk : Nat → Int} {stv : Int} {a : Array Nat}
    (h : MkRel mc n mk stv a) (hs : a.size = n) {j : Nat} (hj : j < n) :
    MkRel mc n (upd mk j stv) stv (a.set! j 1) := fun i hi => by
  rw [set!_get (by omega)]
  simp only [upd]
  by_cases e : i = j
  · subst e; simp [hj]
  · simp only [e, if_false]; exact h i hi

theorem w4Rel_push {w4 : Nat → Int} {a : Array Nat} (h : W4Rel w4 a) (x : Nat) :
    W4Rel (upd w4 a.size x) (a.push x) := fun i hi => by
  simp only [Array.size_push] at hi
  rw [push_get (by omega)]
  simp only [upd]
  by_cases e : i = a.size
  · simp [e]
  · simp only [e, if_false]; exact h i (by omega)

/-- The marked test of one neighbour: `mk1[k] = stamp` iff the model's mark is `1`. -/
theorem mkRel_get {mc n : Nat} {mk : Nat → Int} {stv : Int} {a : Array Nat}
    (h : MkRel mc n mk stv a) (hn : n ≤ mc) {k : Nat} (hk : k < n) :
    (mk k = stv ↔ a[k]! = 1) := by
  rw [h k (by omega)]; simp [hk]

theorem markStep_skip {n : Nat} (g : Graph n) (starts : Array Nat) (r : Array Nat × Array Nat × Array Nat)
    (e : Nat) (hc : ¬ (starts[g.neighbor e]! ≠ n ∧ r.1[starts[g.neighbor e]!]! ≠ 1)) :
    markStep g starts 1 r e = (r.1, r.2.1, r.2.2.set! (g.neighbor e) 1) := by
  unfold markStep
  rw [if_neg]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact hc

theorem markStep_mark {n : Nat} (g : Graph n) (starts : Array Nat) (r : Array Nat × Array Nat × Array Nat)
    (e : Nat) (hc : starts[g.neighbor e]! ≠ n ∧ r.1[starts[g.neighbor e]!]! ≠ 1) :
    markStep g starts 1 r e = (r.1.set! starts[g.neighbor e]! 1, r.2.1.push starts[g.neighbor e]!,
      r.2.2.set! (g.neighbor e) 1) := by
  unfold markStep
  rw [if_pos]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact hc

/-- The scan state after `k` edges of the splitter's row. -/
abbrev tsc (P : RP) (st : RefineSt P.n) (split k : Nat) : Array Nat × Array Nat × Array Nat :=
  scanAt P.g st.cellstart P.G.offsets[st.lab[split]!]! k

/-- The scan's registers and slots that stay fixed (`rsi` the row's end). -/
structure TCore (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV)
    (s : MachineData) : Prop where
  at_ : At t P V s
  rep : Rep P V st
  regs : LoopRegs P s
  lc : st.longcode < 32768
  s08 : BitVec.ofInt 64 (V.fr .s08) = BitVec.ofNat 64 (st.longcode ^^^ 0x6b1d)
  s30 : BitVec.ofInt 64 (V.fr .s30) = P.p4
  rbx : s.regs.rbx.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st1
  r13 : s.regs.r13.toBitVec.setWidth 16 = BitVec.ofInt 16 V.st2
  rsi : s.regs.rsi.toBitVec = P.L.e + BitVec.ofNat 64
    (4 * (P.G.offsets[st.lab[split]!]! + P.g.degree st.lab[split]!))
  r9 : s.regs.r9.toBitVec = P.p4
  r14 : s.regs.r14.toBitVec = P.pm2
  rbp : s.regs.rbp.toBitVec = P.p1
  rdi : s.regs.rdi.toBitVec = P.pm1
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 P.n

/-- **The scan head `L40b6e0`** (804), `k` edges done. -/
structure TS (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V : BV) (k : Nat)
    (s : MachineData) : Prop where
  c : TCore t P st split V s
  sp : ScanP P.n (tsc P st split k)
  mk1 : MkRel P.mc1 P.n V.mk1 V.st1 (tsc P st split k).1
  mk2 : MkRel P.mc2 P.n V.mk2 V.st2 (tsc P st split k).2.2
  w4 : W4Rel V.w4 (tsc P st split k).2.1
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (tsc P st split k).2.1.size
  rax : s.regs.rax.toBitVec = P.L.e + BitVec.ofNat 64 (4 * (P.G.offsets[st.lab[split]!]! + k))
  hk : k < P.g.degree st.lab[split]!

end Track4.Sp.Fn.RefineSg
