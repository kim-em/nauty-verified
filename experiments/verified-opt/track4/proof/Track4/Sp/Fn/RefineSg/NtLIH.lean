import Track4.Sp.Fn.RefineSg.NtLIA

/-!
# `refine_sg`'s cell loop, `NtInsSeg`: generic states for the machine lemmas

The machine lemmas take the model state as a variable `s` (so `kstep` does not unfold it):
`csL s v2 k` the starts after the loop over `[v2, k)` from `s.cellstart`; `ILg` the loop head;
`insM` the install of `numcells` and `ptn` (and `cellend`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Proofs.Sparse.Refine.Count (startsLit startsLit_eq)

set_option linter.unusedSimpArgs false

/-- The second fragment's starts after `[v2, k)`. -/
def csL {n : Nat} (s : RefineSt n) (v2 k : Nat) : Array Nat :=
  (List.range' v2 (k - v2)).foldl (fun a q => a.set! s.lab[q]! v2) s.cellstart

theorem csL_succ {n : Nat} (s : RefineSt n) {v2 k : Nat} (hk : v2 ≤ k) :
    csL s v2 (k + 1) = (csL s v2 k).set! s.lab[k]! v2 := by
  simp only [csL]
  rw [show k + 1 - v2 = (k - v2) + 1 by omega, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, show v2 + 1 * (k - v2) = k by omega]

theorem csL_self {n : Nat} (s : RefineSt n) (v2 : Nat) : csL s v2 v2 = s.cellstart := by
  simp [csL]

theorem csL_eq {n : Nat} (s : RefineSt n) (v2 v3 : Nat) :
    csL s v2 v3 = startsLit s.lab s.cellstart v2 v3 := by
  rw [startsLit_eq]; rfl

theorem ni_foldl_size (lab : Array Nat) (v : Nat) :
    ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a q => a.set! lab[q]! v) a).size = a.size
  | [], _ => rfl
  | x :: l, a => by
    rw [List.foldl_cons, ni_foldl_size lab v l]
    simp

theorem csL_size {n : Nat} (s : RefineSt n) (v2 k : Nat) : (csL s v2 k).size = s.cellstart.size := by
  simp only [csL]; rw [ni_foldl_size]

/-- `numcells`, `ptn` and `cellend` of the install. -/
def insM {n : Nat} (level : Nat) (s : RefineSt n) (first v2 v3 : Nat) : RefineSt n :=
  { s with ptn := s.ptn.set! (v2 - 1) level, numcells := s.numcells + 1, cellend := (s.cellend.set! first (v2 - 1)).set! v2 (v3 - 1) }

theorem insM_queue {n : Nat} (level : Nat) (s : RefineSt n) (first v2 v3 : Nat) :
    (insM level s first v2 v3).queue = s.queue := rfl

theorem ins_eq {n : Nat} (level : Nat) (b : RefineSt n) (first : Nat) (st : MinSt) :
    nlIns level b first st =
      insM level { niH b first st with cellstart := niB b first st } first st.2.1 st.2.2.2.1 := rfl

/-- **The starts loop's head `L40b998` (992)** at `k` (generic): `rax = &lab[k]`,
`rdi = &lab[v3]`. -/
structure ILg (t : MachineData) (P : RP) (T : Array Nat) (i : Nat) (s : RefineSt P.n)
    (first v2 v3 last k : Nat) (V : BV) (m : MachineData) : Prop where
  is : IS4 t P T i { s with cellstart := csL s v2 k } first v2 v3 last V m
  rax : m.regs.rax.toBitVec = P.pl + BitVec.ofNat 64 (4 * k)
  rdi : m.regs.rdi.toBitVec = P.pl + BitVec.ofNat 64 (4 * v3)

theorem IS.cs {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} {a : Array Nat}
    (h : IS t P T i { s with cellstart := a } first v2 v3 last V m) (c : Array Nat) (hc : a = c) :
    IS t P T i { s with cellstart := c } first v2 v3 last V m := by
  subst hc; exact h

theorem IS4.cs {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} {a : Array Nat}
    (h : IS4 t P T i { s with cellstart := a } first v2 v3 last V m) (c : Array Nat) (hc : a = c) :
    IS4 t P T i { s with cellstart := c } first v2 v3 last V m := by
  subst hc; exact h

theorem IS4.recs {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} (h : IS4 t P T i s first v2 v3 last V m)
    (cs : Array Nat) (hcs : cs = s.cellstart) :
    IS4 t P T i { s with cellstart := cs } first v2 v3 last V m := by
  subst hcs; exact h

theorem IS.to4 {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} (h : IS t P T i s first v2 v3 last V m)
    (hcx : m.regs.rcx.toBitVec = BitVec.ofNat 64 (4 * v2)) : IS4 t P T i s first v2 v3 last V m :=
  ⟨h.cm, h.rg, hcx⟩

theorem IS4.toS {t : MachineData} {P : RP} {T : Array Nat} {i : Nat} {s : RefineSt P.n}
    {first v2 v3 last : Nat} {V : BV} {m : MachineData} (h : IS4 t P T i s first v2 v3 last V m) :
    IS t P T i s first v2 v3 last V m :=
  ⟨h.cm, h.rg⟩

/-- `n` as `refine_sg` stores it to `CELLSTART`. -/
theorem ni_nval {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))).toNat).toNat).toInt
      = (n : Int) := by
  have : BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32 (n : Int))).toNat).toNat
      = BitVec.ofNat 32 n := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  rw [this, toInt_ofNat32 hn]

end Track4.Sp.Fn.RefineSg
