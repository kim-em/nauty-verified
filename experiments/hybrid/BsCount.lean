import BsLoops
import BsHits

/-!
# The run-length neighbour loop of `bestcell_sg_core`

The neighbour loop after the first hit (`.Lnb`, heads 115 and 126, unrolled by 2) keeps the
hits of the current cell `cur` in a register: memory holds `W`, the model's `HITS` is
`M = upd W cur (W cur + run)` (`NB`). `step_nb`: one neighbour from either head, to the
head's post-point (123 or 133), following one step of `hitPass` (`hp_skip`, `hp_inc`,
`hp_push`), with `HInv` kept.
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd i32)

set_option linter.deprecated false

theorem add32 (q : Nat) (x : Int) : BitVec.ofNat 32 q + BitVec.ofInt 32 x = BitVec.ofInt 32 (x + q) := by
  rw [BitVec.ofInt_add, BitVec.add_comm, ofInt_nat32]

theorem ofInt32_eq0 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) : BitVec.ofInt 32 x = 0#32 ↔ x = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toInt e
    rw [toInt_ofInt32 _ (by omega) h1] at this
    simpa using this
  · rintro rfl; rfl

theorem addr_off (W : BitVec 64) (a o : Nat) :
    W + BitVec.ofNat 64 a + BitVec.ofNat 64 o = W + BitVec.ofNat 64 (a + o) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The neighbour loop's registers. -/
def nbR (r1 : Reg64s) (ax : UInt64) (rem : Nat) (si : BitVec 64) (hc cur run : Nat) : Reg64s :=
  { r1 with
      rax := ax, rdx := .ofBitVec (BitVec.ofNat 64 rem), rsi := .ofBitVec si, rbx := .ofBitVec (BitVec.ofNat 64 hc),
      rbp := .ofBitVec (BitVec.ofNat 64 cur), rdi := .ofBitVec (BitVec.ofNat 64 run) }

/-- The run-length state after `q` neighbours: memory `W`, the model's counts
    `upd W cur (W cur + run)`. -/
structure NB (P : Par) (nnt q : Nat) (W : Nat → Int) (hc cur run : Nat) : Prop where
  inv : HInv P nnt q (upd W cur (W cur + run)) hc
  run1 : 1 ≤ run
  wcur : 0 ≤ W cur
  cur : cur < nnt

section nb
variable [Kraken.WellFormedLayout bs]
variable {E : Ctx} (h : E.Ok) (hD : Dom E.P) (r1 : Reg64s) (z : RegZmms) (df : Bool) (Q : MachineState → Prop)
  (s : St) (nnt : Nat) (hF : Facts E.P nnt s) (hnnt : 0 < nnt)
  (hr8 : r1.r8.toBitVec = E.w2) (hr9 : r1.r9.toBitVec = E.w3)
  (hr10 : r1.r10.toBitVec = E.w3 + BitVec.ofNat 64 (4 * (E.P.n / 2)))
  (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 E.P.n)
include h hD hF hnnt hr8 hr9 hr10 hrcx

/-- The `NNTCELL` value of a neighbour, as read. -/
theorem nb_read (W : Nat → Int) (m : DataMem) (himg : E.Img { s with w3 := W } m) (k j : Nat) (hk : k < E.P.n)
    (hj : j < (E.P.d k).toNat) :
    (E.P.e (E.P.v k + j)).toNat < E.P.n ∧
      Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * (E.P.v k + j))) 4 =
        some ((BitVec.ofNat 32 (E.P.e (E.P.v k + j)).toNat).toNat : Int) ∧
      Mem.loadInt m (E.w2 + BitVec.ofNat 64 (4 * (E.P.e (E.P.v k + j)).toNat)) 4 =
        some ((BitVec.ofNat 32 (s.w2 (E.P.e (E.P.v k + j)).toNat).toNat).toNat : Int) ∧
      (s.w2 (E.P.e (E.P.v k + j)).toNat = E.P.n ∨
        (0 ≤ s.w2 (E.P.e (E.P.v k + j)).toNat ∧ s.w2 (E.P.e (E.P.v k + j)).toNat < nnt)) := by
  generalize hp : E.P.v k + j = p
  generalize hx' : (E.P.e p).toNat = x
  obtain ⟨e0, e1⟩ := hD.e k hk j hj
  rw [hp] at e0 e1
  have hdeg := (hD.deg k hk).2
  have hx : x < E.P.n := by omega
  have hg := hF.gd x hx
  have hc0 : 0 ≤ s.w2 x := by rcases hg with hg | hg <;> omega
  refine ⟨hx, ?_, ?_, hg⟩
  · rw [h.load_e himg p (by omega), ofInt_eq_ofNat32 _ e0, hx']
  · rw [h.load_w2 himg x hx, ofInt_eq_ofNat32 _ hc0]

end nb

end NautyVerified.Hybrid.BsAsm
