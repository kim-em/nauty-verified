import IaStep
import IaBits

/-!
# The native state of `isautom_core`

`Ctx` fixes the graph and `perm` bases, `digraph`'s bits, the model's inputs and the native entry
state; `Ctx.Ok` says the entry memory holds the graph's words and `perm`'s `int`s and that the
model's domain holds. The routine writes no memory, so every load reads the entry memory.

`Fr E sk i d`: the registers fixed through phase 1 (`rdi g`, `rsi perm`, `r8 n`, `r9 m`, `r13`
the `digraph` bits, `r15` the skip offset `sk`, the parked callee-saved registers in `xmm0-5`, the
entry `rsp`, memory and DF; `r14` is the bits loop's scratch `x - 1`) and the row's (`r12 = i`,
`rbp = pgend = g + m (i + 1)`). `Wd E sk i w d` adds the word loop's: `r10 = pgp = g + m perm[i]`,
`r11 = pw = perm + 64 w`, `rbx = k = w - m`. `St` is the state before the rows, `Cn` the count
loop's. Phase 2: `W2` (word `w`), `Mk` (the mask loop), `Rw` (the row loops), `Bt` (the bits
loops). `Fin0` is what the return needs.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore

set_option linter.deprecated false

structure Ctx where
  g : BitVec 64
  perm : BitVec 64
  dg : BitVec 32
  P : Par
  s0 : MachineData

/-- The vector registers after the entry block. -/
def Ctx.Z (E : Ctx) : RegZmms :=
  { E.s0.zmms with
      zmm0 := vx E.s0.regs.rbx.toBitVec, zmm1 := vx E.s0.regs.rbp.toBitVec,
      zmm2 := vx E.s0.regs.r12.toBitVec, zmm3 := vx E.s0.regs.r13.toBitVec,
      zmm4 := vx E.s0.regs.r14.toBitVec, zmm5 := vx E.s0.regs.r15.toBitVec }

structure Ctx.Ok (E : Ctx) : Prop where
  dom : Dom E.P
  dig : E.P.digraph = E.dg.toInt
  gw : ∀ k < E.P.m * E.P.n, Mem.loadInt E.s0.dmem (E.g + BitVec.ofNat 64 (8 * k)) 8 =
    some ((E.P.g k).toNat : Int)
  pw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.perm + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.perm k % 2 ^ 32)

/-- What the restores and the return need: the entry `rsp`, the parked registers, memory and DF. -/
structure Fin0 (E : Ctx) (d : MachineData) : Prop where
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.Z
  mem : d.dmem = E.s0.dmem
  df : d.df = E.s0.df

/-- Before the rows (`.Lstart`): the fixed registers and the skip offset `r15 = sk`. -/
structure St (E : Ctx) (sk : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.g
  rsi : d.regs.rsi.toBitVec = E.perm
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 E.P.n
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 E.P.m
  r13 : d.regs.r13.toBitVec = E.dg.setWidth 64
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 sk
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.Z
  mem : d.dmem = E.s0.dmem
  df : d.df = E.s0.df

/-- The count loop `.Lcnt` at `i` with the budget `b` (the skip offset still `n`). -/
structure Cn (E : Ctx) (i b : Nat) (d : MachineData) : Prop where
  st : St E E.P.n d
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 i
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 b

/-- The fixed registers and the row's, with the skip offset `sk` in `r15`. -/
structure Fr (E : Ctx) (sk : Nat) (i : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.g
  rsi : d.regs.rsi.toBitVec = E.perm
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 E.P.n
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 E.P.m
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 i
  r13 : d.regs.r13.toBitVec = E.dg.setWidth 64
  rbp : d.regs.rbp.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * (i + 1)))
  rsp : d.regs.rsp = E.s0.regs.rsp
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 sk
  zmm : d.zmms = E.Z
  mem : d.dmem = E.s0.dmem
  df : d.df = E.s0.df

/-- The word loop's registers for word `w` of row `i`. -/
structure Wd (E : Ctx) (sk : Nat) (i w : Nat) (d : MachineData) : Prop where
  fr : Fr E sk i d
  r10 : d.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * (E.P.perm i).toNat))
  r11 : d.regs.r11.toBitVec = E.perm + BitVec.ofNat 64 (256 * w)
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 w - BitVec.ofNat 64 E.P.m

/-- Phase 2 at word `w` (`.Lw`): `r11 = 8 m`, `r12 = 64 w`, `r14 = pw = perm + 64 w`. -/
structure W2 (E : Ctx) (w : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.g
  rsi : d.regs.rsi.toBitVec = E.perm
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 E.P.n
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 E.P.m
  r11 : d.regs.r11.toBitVec = BitVec.ofNat 64 (8 * E.P.m)
  r12 : d.regs.r12.toBitVec = BitVec.ofNat 64 (64 * w)
  r14 : d.regs.r14.toBitVec = E.perm + BitVec.ofNat 64 (256 * w)
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.Z
  mem : d.dmem = E.s0.dmem
  df : d.df = E.s0.df

/-- The mask loop `.Lm` of word `w` at `jj` with the mask so far `acc`, the limit `l` in `r15`. -/
structure Mk (E : Ctx) (w l j : Nat) (acc : BitVec 64) (d : MachineData) : Prop where
  w2 : W2 E w d
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 l
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 j
  r13 : d.regs.r13.toBitVec = acc

/-- The row loops `.LiA`/`.LiB` of word `w` at row `i`: `M` in `r13`, `rbp = &g[i][w]`. -/
structure Rw (E : Ctx) (w l : Nat) (M : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  w2 : W2 E w d
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 l
  rbx : d.regs.rbx.toBitVec = BitVec.ofNat 64 i
  r13 : d.regs.r13.toBitVec = M
  rbp : d.regs.rbp.toBitVec = E.g + BitVec.ofNat 64 (8 * (i * E.P.m + w))

/-- The bits loops `.LbA`/`.LbB`: `r10 = pgp = g + m perm[i]`. -/
structure Bt (E : Ctx) (w l : Nat) (M : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  rw : Rw E w l M i d
  r10 : d.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * (E.P.perm i).toNat))

theorem Fr.fin {E : Ctx} {sk i : Nat} {d : MachineData} (h : Fr E sk i d) : Fin0 E d := ⟨h.rsp, h.zmm, h.mem, h.df⟩
theorem St.fin {E : Ctx} {sk : Nat} {d : MachineData} (h : St E sk d) : Fin0 E d := ⟨h.rsp, h.zmm, h.mem, h.df⟩
theorem W2.fin {E : Ctx} {w : Nat} {d : MachineData} (h : W2 E w d) : Fin0 E d := ⟨h.rsp, h.zmm, h.mem, h.df⟩

/-! ## Address arithmetic -/

theorem addr_word (G : BitVec 64) (m i w : Nat) :
    G + BitVec.ofNat 64 (8 * (m * (i + 1))) + (BitVec.ofNat 64 w - BitVec.ofNat 64 m) * 8#64 =
      G + BitVec.ofNat 64 (8 * (i * m + w)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mul_succ, Nat.mul_comm m i]
  generalize i * m = t
  omega

theorem addr_dig (G : BitVec 64) (m i : Nat) :
    G + BitVec.ofNat 64 (8 * (m * (i + 1))) + (-BitVec.ofNat 64 m) * 8#64 =
      G + BitVec.ofNat 64 (8 * (i * m + 0)) := by
  have := addr_word G m i 0
  rw [← this]
  congr 2

theorem addr_perm (Q : BitVec 64) (w c : Nat) :
    Q + BitVec.ofNat 64 (256 * w) + BitVec.ofNat 64 (4 * c) = Q + BitVec.ofNat 64 (4 * (64 * w + c)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

theorem addr_row (G : BitVec 64) (m q j : Nat) :
    G + BitVec.ofNat 64 (8 * (m * q)) + BitVec.ofNat 64 (8 * j) = G + BitVec.ofNat 64 (8 * (q * m + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm m q]
  congr 2
  omega

theorem addr_pw (Q : BitVec 64) (w : Nat) :
    Q + BitVec.ofNat 64 (256 * w) + 256#64 = Q + BitVec.ofNat 64 (256 * (w + 1)) := by
  rw [BitVec.add_assoc, show (256#64) = BitVec.ofNat 64 256 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem addr_pgend (G : BitVec 64) (m i : Nat) :
    G + BitVec.ofNat 64 (8 * (m * (i + 1))) + BitVec.ofNat 64 (8 * m) =
      G + BitVec.ofNat 64 (8 * (m * (i + 1 + 1))) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.mul_succ m (i + 1)]
  omega

theorem addr_p2row (G : BitVec 64) (m i w : Nat) :
    G + BitVec.ofNat 64 (8 * (i * m + w)) + BitVec.ofNat 64 (8 * m) = G + BitVec.ofNat 64 (8 * ((i + 1) * m + w)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem addr_p2start (G : BitVec 64) (m w : Nat) :
    G + BitVec.ofNat 64 (64 * w / 8) = G + BitVec.ofNat 64 (8 * (0 * m + w)) := by
  congr 2
  omega

theorem k_succ (w m : Nat) :
    BitVec.ofNat 64 w - BitVec.ofNat 64 m + 1 = BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 m := by
  rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm (-_)]
  rfl

theorem k_zero (v1 v2 : Nat) (h1 : v1 < 2 ^ 63) (h2 : v2 < 2 ^ 63) :
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 = 0#64) ↔ v1 = v2 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_sub] at this
    omega
  · rintro rfl; simp

/-! ## Facts from the domain -/

section
variable {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.n_pos : 0 < E.P.n := h.dom.n_pos
theorem Ctx.Ok.n_le : E.P.n ≤ 64 * E.P.m := h.dom.n_le
theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := by have := h.dom.n_le; have := h.dom.m_lt; omega
theorem Ctx.Ok.m_lt : E.P.m < 2 ^ 25 := by have := h.dom.m_lt; omega
theorem Ctx.Ok.m_pos : 0 < E.P.m := by have := h.dom.n_le; have := h.dom.n_pos; omega

theorem Ctx.Ok.perm_lt (i : Nat) (hi : i < E.P.n) : (E.P.perm i).toNat < E.P.n := by
  have := h.dom.perm i hi; omega

/-- `perm[k]`, loaded natively. -/
theorem Ctx.Ok.load_perm (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt E.s0.dmem (E.perm + BitVec.ofNat 64 (4 * k)) 4 =
      some ((BitVec.ofNat 32 (E.P.perm k).toNat).toNat : Int) := by
  rw [h.pw k hk]
  have := h.dom.perm k hk
  have := h.n_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

/-- The word `j` of row `q`, loaded natively. -/
theorem Ctx.Ok.load_row (q j : Nat) (hq : q < E.P.n) (hj : j < E.P.m) :
    Mem.loadInt E.s0.dmem (E.g + BitVec.ofNat 64 (8 * (q * E.P.m + j))) 8 =
      some ((row E.P q j).toNat : Int) := by
  have : q * E.P.m + j < E.P.m * E.P.n := by
    have : (q + 1) * E.P.m ≤ E.P.n * E.P.m := Nat.mul_le_mul_right _ hq
    rw [Nat.succ_mul] at this
    rw [Nat.mul_comm E.P.m]; omega
  rw [h.gw _ this]
  rfl

/-- An element of a row lies below `n`. -/
theorem Ctx.Ok.elt_lt (v w c : Nat) (hv : v < E.P.n) (hw : w < E.P.m) (hc : c < 64)
    (hb : (row E.P v w).getMsbD c = true) : 64 * w + c < E.P.n := by
  apply Nat.lt_of_not_le
  intro hle
  have := h.dom.tail v hv (64 * w + c - E.P.n) (by omega)
  rw [show E.P.n + (64 * w + c - E.P.n) = 64 * w + c by omega, show (64 * w + c) / 64 = w by omega,
    show (64 * w + c) % 64 = c by omega, hb] at this
  cases this

end

end NautyVerified.Hybrid.IaAsm
