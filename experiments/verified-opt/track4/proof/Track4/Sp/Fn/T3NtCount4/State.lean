import Track4.Sp.Fn.T3NtCount.State
import Track4.Sp.Fn.T3NtCount4.Blk

/-!
# `t3s_ntc4`: the loop's states

As `T3NtCount/State.lean` (whose `FH`, `FN`, `rdxA`, `rbpA` are reused), with the neighbour loop
unrolled 16 times: at copy `c < 16` (`.Ln_s{c}`, `sI c`) the `r`-th neighbour of position `q` is
read at `4 c + rdx`, `rdx = &e[v[lab q] + r] - 4 c`, and `deg - r + c` is a multiple of 16 (so
copy `c < 15` is never the row's last neighbour). `GI q r c` (`sI c`), `GJ` (`hIx c`), `GM`
(`tI c`), `GL` (`zI c`), `GS q r c` (`sI (c + 1)`, neighbour `r` done at copy `c`).
-/

namespace Track4.Sp.Fn.T3NtCount4
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg
open Track4.Sp.Fn.T3NtCount (off dg rdxA rbpA FH FN)

/-- **`.Ln_s{c}`** (`sI c`): neighbour `r` of position `q` at copy `c`. -/
structure GI (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 16 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q r).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q r)
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_h{c}`** (`hIx c`): `HITS[j]++` next, `rax = j`; `d` the count state before it. -/
structure GJ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (d : CS) (j : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 16 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 d.2.2.size
  crel : CR P V0 V d
  hj : j < P.n
  edge : cE P st V0.w3 split q (r + 1) = (d.1, d.2.1.set! j (d.2.1[j]! + 1), d.2.2)
  small : d.2.1[j]! + 1 < 2 ^ 31
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 j
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_t{c}`** (`tI c`): `k = CELLSTART[j]` a fresh cell; `rax = j`, `rcx = k`. -/
structure GM (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (j k : Nat) (s : MachineData) : Prop where
  fi : GI t P st split V0 V q r c s
  fr : Fr P st V0.w3 split q r j k
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 j
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k

/-- **`.Ln_z{c}`** (`zI c`): clearing `HITS` over `k`'s cell at position `p`
(`rcx = p`); `k` marked and pushed, `r8` already incremented. -/
structure GL (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (j k p : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 16 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  fr : Fr P st V0.w3 split q r j k
  hkp : k ≤ p
  hpe : p ≤ (sX P st V0.w3).cellend[k]!
  crel : CRel P V0.st1 V0.w3 ((cE P st V0.w3 split q r).1.set! k ((sX P st V0.w3).stamp + 1))
    (clearTo (sX P st V0.w3).lab (cE P st V0.w3 split q r).2.1 k p)
    ((cE P st V0.w3 split q r).2.2.push k) V.w3 V.w4 V.mk1
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 p
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 j
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 ((cE P st V0.w3 split q r).2.2.size + 1)
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_s{c+1}`** (`sI (c + 1)`): neighbour `r` done at copy `c`. -/
structure GS (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 16 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q (r + 1)).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q (r + 1))
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

-- `nS i` / `tT i`: step directive `i` of test copy / touch block `c` (`hc : c < 16` in scope).
set_option hygiene false in
macro "nS" i:num : tactic => `(tactic| (refine step_at (k := sI c + $i) (ntc_blkS c $i hc (by omega)) ?_; simp only [blkS, List.getElem_cons_zero, List.getElem_cons_succ]))

set_option hygiene false in
macro "tT" i:num : tactic => `(tactic| (refine step_at (k := tI c + $i) (ntc_blkT c $i hc (by omega)) ?_; simp only [blkT, List.getElem_cons_zero, List.getElem_cons_succ]))

/-- Move the start index of a run (`hIx c` is `sI c + 7` only up to `omega`, not by `whnf`). -/
theorem ev_at [WellFormedLayout ntcProg] {post : MachineState → Prop} {s : MachineData} {k k' : Nat}
    (e : k = k') (h : Eventually (step1 ntcProg.toExecutable) post ⟨s, ntcProg.toExecutable.addrOf k'⟩) :
    Eventually (step1 ntcProg.toExecutable) post ⟨s, ntcProg.toExecutable.addrOf k⟩ := e ▸ h

/-! ## Address arithmetic -/

theorem rdxA_step (P : RP) (st : RefineSt P.n) (q r c : Nat) (_h : off P st q + r < 2 ^ 40) :
    rdxA P st q r c = rdxA P st q (r + 1) (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rdxA_add64 (P : RP) (st : RefineSt P.n) (q r : Nat) (_h : off P st q + r < 2 ^ 40) :
    64#64 + rdxA P st q r 15 = rdxA P st q (r + 1) 0 := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rdxA_addr16 (P : RP) (st : RefineSt P.n) (q r c : Nat) (_hc : c < 16) (_h : off P st q + r < 2 ^ 40) :
    rdxA P st q r c + BitVec.ofNat 64 (4 * c) = P.L.e + 4#64 * BitVec.ofNat 64 (off P st q + r) := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- After copy `c < 15` the next copy holds neighbour `r + 1`. -/
theorem GS.next {t : MachineData} {P : RP} {st : RefineSt P.n} {split : Nat} {V0 V : BV}
    {q r c : Nat} {s : MachineData} (h : GS t P st split V0 V q r c s) (hc : c < 15)
    (hrow : off P st q + r < 2 ^ 40) : GI t P st split V0 V q (r + 1) (c + 1) s := by
  have h1 := h.hr
  have h2 := h.par
  refine ⟨h.nc, h.hq, h.hsq, by omega, by omega, h.rdi, h.r8, h.crel, ?_, h.rbp⟩
  rw [h.rdx]; exact rdxA_step P st q r c hrow

end Track4.Sp.Fn.T3NtCount4
