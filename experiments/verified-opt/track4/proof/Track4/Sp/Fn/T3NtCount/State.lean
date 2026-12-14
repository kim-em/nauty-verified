import Track4.Sp.Fn.RefineSg.NtCntL
import Track4.Sp.Fn.T3NtCount.Prog

/-!
# `t3s_ntcount`: the loop's states

The slice keeps `refine_sg`'s count-phase registers (`NC`: `r15 = lab`, `r12 = ptn`,
`r11d = level`, `r14 = CELLSTART`, `r10 = vmark1`, `rbx = HITS`, `r13d = n`, `r9w = stamp`,
slot `0x18 = HITCELL`) and never writes the frame; `rdi = 4 q` replaces gcc's slot `0x10`.
The neighbour loop is unrolled twice: at half `c` (`0`: `.Ln_in`, directive 19; `1`: `.Ln_s1`, 28)
the `r`-th neighbour of position `q` is read at `c * 4 + rdx`, `rdx = &e[v[lab q] + r] - 4 c`,
and `deg - r + c` is even (so half `0` is never the row's last neighbour).

`FH q` (2, `.Ln_out`), `FI q r c` (19 / 28), `FJ` (26 / 35, `HITS[j]++` next, `rax = j`),
`FM` (46 / 58, a fresh cell `k`, `rcx = k`), `FL` (51 / 63, clearing `k`'s cell at `p`,
`rcx = p`), `FS q r` (37, `.Ln_s2`, after neighbour `r` at half `1`), `FN q` (41, `.Ln_next`).
-/

namespace Track4.Sp.Fn.T3NtCount
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)
open NautyVerified.Proofs.Sparse.Refine.Nontrivial
open Track4.Sp.Fn.RefineSg

/-- The row start of position `q`: `v[lab q]`. -/
abbrev off (P : RP) (st : RefineSt P.n) (q : Nat) : Nat := P.G.offsets[st.lab[q]!]!

/-- The degree of position `q`'s vertex. -/
abbrev dg (P : RP) (st : RefineSt P.n) (W : Nat → Int) (q : Nat) : Nat := deg P.g (sX P st W) q

/-- `rdx` at half `c` of neighbour `r`. -/
abbrev rdxA (P : RP) (st : RefineSt P.n) (q r c : Nat) : BitVec 64 :=
  P.L.e + 4#64 * BitVec.ofNat 64 (off P st q + r) - 4#64 * BitVec.ofNat 64 c

/-- `rbp`: the row's end. -/
abbrev rbpA (P : RP) (st : RefineSt P.n) (W : Nat → Int) (q : Nat) : BitVec 64 :=
  P.L.e + 4#64 * BitVec.ofNat 64 (off P st q + dg P st W q)

/-- **`.Ln_out`** (2): position `q`, `rdi = 4 q`, the arrays hold `countTo q`. -/
structure FH (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (countTo P.g (withScrX st V0.w3) split q).2.2.size
  crel : CR P V0 V (countTo P.g (withScrX st V0.w3) split q)

/-- **`.Ln_in` / `.Ln_s1`** (19 / 28): neighbour `r` of position `q` at half `c`. -/
structure FI (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 2 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q r).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q r)
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_h0` / `.Ln_h1`** (26 / 35): `HITS[j]++` next, `rax = j`; `d` the count state before it. -/
structure FJ (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (d : CS) (j : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 2 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 d.2.2.size
  crel : CR P V0 V d
  hj : j < P.n
  edge : cE P st V0.w3 split q (r + 1) = (d.1, d.2.1.set! j (d.2.1[j]! + 1), d.2.2)
  small : d.2.1[j]! + 1 < 2 ^ 31
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 j
  rdx : s.regs.rdx.toBitVec = rdxA P st q r c
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_t0` / `.Ln_t1`** (46 / 58): `k = CELLSTART[j]` a fresh cell; `rax = j`, `rcx = k`. -/
structure FM (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (j k : Nat) (s : MachineData) : Prop where
  fi : FI t P st split V0 V q r c s
  fr : Fr P st V0.w3 split q r j k
  rax : s.regs.rax.toBitVec = BitVec.ofNat 64 j
  rcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 k

/-- **`.Ln_z0` / `.Ln_z1`** (51 / 63): clearing `HITS` over `k`'s cell at position `p`
(`rcx = p`); `k` marked and pushed, `r8` already incremented. -/
structure FL (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r c : Nat)
    (j k p : Nat) (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + c) % 2 = 0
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

/-- **`.Ln_s2`** (37): neighbour `r` done at half `1`. -/
structure FS (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q r : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  hr : r < dg P st V0.w3 q
  par : (dg P st V0.w3 q - r + 1) % 2 = 0
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (cE P st V0.w3 split q (r + 1)).2.2.size
  crel : CR P V0 V (cE P st V0.w3 split q (r + 1))
  rdx : s.regs.rdx.toBitVec = rdxA P st q r 1
  rbp : s.regs.rbp.toBitVec = rbpA P st V0.w3 q

/-- **`.Ln_next`** (41): position `q` done, the arrays hold `countTo (q + 1)`. -/
structure FN (t : MachineData) (P : RP) (st : RefineSt P.n) (split : Nat) (V0 V : BV) (q : Nat)
    (s : MachineData) : Prop where
  nc : NC t P st V0 V s
  hq : q < P.n
  hsq : split ≤ q
  rdi : s.regs.rdi.toBitVec = BitVec.ofNat 64 (4 * q)
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 (countTo P.g (withScrX st V0.w3) split (q + 1)).2.2.size
  crel : CR P V0 V (countTo P.g (withScrX st V0.w3) split (q + 1))

/-! ## Address arithmetic -/

theorem rdxA_next (P : RP) (st : RefineSt P.n) (q r : Nat) (_h : off P st q + r < 2 ^ 40) :
    rdxA P st q r 0 = rdxA P st q (r + 1) 1 := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rdxA_add8 (P : RP) (st : RefineSt P.n) (q r : Nat) (_h : off P st q + r < 2 ^ 40) :
    8#64 + rdxA P st q r 1 = rdxA P st q (r + 1) 0 := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rdxA_addr (P : RP) (st : RefineSt P.n) (q r c : Nat) (_hc : c ≤ 1) (_h : off P st q + r < 2 ^ 40) :
    rdxA P st q r c + BitVec.ofNat 64 (4 * c) = P.L.e + 4#64 * BitVec.ofNat 64 (off P st q + r) := by
  apply BitVec.eq_of_toNat_eq
  have := P.L.e.isLt
  simp only [rdxA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The loop end test: `rbp - (rdx + 8) = 0` iff `r + 1` is the degree. -/
theorem fs_zf (e : BitVec 64) {a b : Nat} (_ha : a < b) (hb : b < 2 ^ 40) :
    ((e + 4#64 * BitVec.ofNat 64 b) - (e + 4#64 * BitVec.ofNat 64 (a + 1) - 4#64 * BitVec.ofNat 64 0)
      == BitVec.zero 64) = decide (a + 1 = b) := by
  have e1 : (e + 4#64 * BitVec.ofNat 64 b) - (e + 4#64 * BitVec.ofNat 64 (a + 1) - 4#64 * BitVec.ofNat 64 0) =
      BitVec.ofNat 64 (4 * b - 4 * a - 4) := by
    apply BitVec.eq_of_toNat_eq
    have := e.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e1]
  by_cases h : a + 1 = b
  · rw [decide_eq_true h, show 4 * b - 4 * a - 4 = 0 by omega]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h2
    rw [show BitVec.zero 64 = 0#64 from rfl] at h2
    have := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_ofNat] at this
    have hb' : b < 1099511627776 := hb
    omega

end Track4.Sp.Fn.T3NtCount
