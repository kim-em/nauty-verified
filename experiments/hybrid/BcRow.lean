import BcLoops

/-!
# The `v2` loop head of `bestcell_core`

`Row E nnt v2 d`: the machine data `d` at `.Lv2` (instruction 60) for round `v2`: the struct in
`rdi`, `v2` in `r8`, `nnt` in `r9`, `r10 = workperm + nnt + v2`, `m` in `r12`, `g` in `r13`,
`r14 = bucket + v2`, the entry `rsp` and DF, the callee-saved registers parked in `xmm0-5`,
the struct in `xmm6`. `Model E nnt v2 st` is what the model state keeps at the head (starts,
cached rows, counts). `WinPath E` is the window path's contract, from `.Lwin` (124) after the
path choice (`blk_round`) to the next head; the pair path (`pair_path`) is `PathFrom 69`.
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit)

set_option linter.deprecated false

structure Row (E : Ctx) (nnt v2 : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 v2
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 nnt
  r10 : d.regs.r10.toBitVec = E.wp + BitVec.ofNat 64 (4 * (nnt + v2))
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 E.P.m
  r13 : d.regs.r13.toBitVec = E.g
  r14 : d.regs.r14.toBitVec = E.bk + BitVec.ofNat 64 (4 * v2)
  rsp : d.regs.rsp = E.s0.regs.rsp
  z0 : d.zmms.zmm0 = vx E.s0.regs.rbx.toBitVec
  z1 : d.zmms.zmm1 = vx E.s0.regs.rbp.toBitVec
  z2 : d.zmms.zmm2 = vx E.s0.regs.r12.toBitVec
  z3 : d.zmms.zmm3 = vx E.s0.regs.r13.toBitVec
  z4 : d.zmms.zmm4 = vx E.s0.regs.r14.toBitVec
  z5 : d.zmms.zmm5 = vx E.s0.regs.r15.toBitVec
  z6 : d.zmms.zmm6 = vx E.A
  df : d.df = E.s0.df

/-- What the model state keeps at the head of round `v2`. -/
structure Model (E : Ctx) (nnt v2 : Nat) (st : St) : Prop where
  nnt_le : 2 * nnt ≤ E.P.n
  v2_pos : 1 ≤ v2
  v2_lt : v2 < nnt
  starts : Starts E.P nnt st.workperm
  cached : Cached E.P nnt st.workperm
  bnd : Bnd nnt v2 st.bucket

/-- The path contract from `pc` for round `v2` with start `i = workperm[v2]`, after
    `blk_round` (`rax = i`, `rdx = ptn`, `ecx = level`), on the side `side ptn[i + 1]` of the
    path choice: the next head with the round's state. -/
def PathFrom [Kraken.WellFormedLayout bc] (pc : Nat) (E : Ctx) (side : Int → Prop) : Prop :=
  ∀ (nnt v2 : Nat) (st st' : St) (d : MachineData) (Q : MachineState → Prop),
    E.Ok → Dom E.P → Model E nnt v2 st → round E.P nnt v2 st = some st' →
    side (E.P.ptn ((st.workperm v2).toNat + 1)) →
    Row E nnt v2 d →
    d.regs.rax.toBitVec = BitVec.ofNat 64 (st.workperm v2).toNat →
    d.regs.rdx.toBitVec = E.ptn → d.regs.rcx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 →
    E.Img st d.dmem →
    (∀ d' : MachineData, Row E nnt (v2 + 1) d' → E.Img st' d'.dmem → At 60 d' Q) →
    At pc d Q

/-- The window path (`.Lwin`, 124), taken when `ptn[i + 1] > level`. -/
def WinPath [Kraken.WellFormedLayout bc] (E : Ctx) : Prop := PathFrom 124 E (fun p => E.P.level < p)

/-! ## Arithmetic of the row loops -/

theorem m4 (c v : Nat) : BitVec.ofNat 64 (4 * (c + v)) = BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 v * 4#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- `r10 + 4k` and `r14 + 4k` for `k = v1 - v2`. -/
theorem addr_k (W : BitVec 64) (c v1 v2 : Nat) :
    W + BitVec.ofNat 64 (4 * (c + v2)) + (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) * 4#64 =
      W + BitVec.ofNat 64 (4 * (c + v1)) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul, m4 c v1, m4 c v2]
  generalize BitVec.ofNat 64 v1 * 4#64 = p
  generalize BitVec.ofNat 64 v2 * 4#64 = q
  generalize BitVec.ofNat 64 (4 * c) = r
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm p, ← BitVec.add_assoc q,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

theorem addr_k0 (W : BitVec 64) (v1 v2 : Nat) :
    W + BitVec.ofNat 64 (4 * v2) + (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2) * 4#64 =
      W + BitVec.ofNat 64 (4 * v1) := by
  have := addr_k W 0 v1 v2
  simpa using this

theorem k_succ (v1 v2 : Nat) :
    BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 + 1#64 = BitVec.ofNat 64 (v1 + 1) - BitVec.ofNat 64 v2 := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm (-_)]

theorem k_zero (v1 v2 : Nat) (h1 : v1 < 2 ^ 63) (h2 : v2 < 2 ^ 63) :
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 = 0#64) ↔ v1 = v2 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_sub] at this
    omega
  · rintro rfl; simp

theorem ofInt_bump (b : Int) (t : Bool) :
    BitVec.ofInt 32 (b + if t then 1 else 0) = (if t then 1#32 else 0#32) + BitVec.ofInt 32 b := by
  rw [BitVec.ofInt_add]
  cases t <;> simp [BitVec.add_comm]

theorem ofNat_bump (c : Nat) (t : Bool) :
    ((if t then 1#32 else 0#32) + ((BitVec.ofNat 32 c).setWidth 64).setWidth 32).setWidth 64 =
      (BitVec.ofNat 32 (c + if t then 1 else 0)).setWidth 64 := by
  have e : ((BitVec.ofNat 32 c).setWidth 64).setWidth 32 = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]
  congr 1
  cases t <;> simp [BitVec.ofNat_add, BitVec.add_comm]

end NautyVerified.Hybrid.BcAsm
