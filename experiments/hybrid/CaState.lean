import CaBlocks
import NautyVerified.Proofs.CheapautomLeaf.Hex

/-!
# The native state of `cheapautom`

`Ctx` fixes the base `A` of `ptn`, the model's inputs, the entry state and the return address.
`Ctx.Ok`: the model's domain holds, the entry memory holds `ptn`'s `int`s below `n`, and the
return slot holds `ra`. The routine writes no memory, so every later state has the entry memory.

`Fx E d`: the registers fixed through the routine (`rdi = A`, `esi = level`, the callee-saved
registers, `rsp`, the vector registers, DF and memory). `Sg E i ex nnt d` adds the scan's
(`rax = i`, `rcx = n`, `r8 = ex`, `r9 = nnt`). `Fin E r u`: returned to `ra` with `rax = r`
and everything `Fx` fixes intact (`rsp + 8`).

`val P i ex nnt` is the model's verdict from a cell boundary `i`, as `1` or `0`.
-/

namespace NautyVerified.Hybrid.CaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.CheapautomLeaf

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  P : Par
  s0 : MachineData
  ra : _root_.Int64

structure Ctx.Ok (E : Ctx) : Prop where
  dom : Dom E.P
  load : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 (4 * k)) 4 =
    some ((BitVec.ofInt 32 (E.P.ptn k)).toNat : Int)
  ret : Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 = some (E.ra.toBitVec.toNat : Int)

/-- The registers fixed through the routine. -/
structure Fx (E : Ctx) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  rsi : d.regs.rsi.toBitVec.setWidth 32 = BitVec.ofInt 32 E.P.level
  rbx : d.regs.rbx = E.s0.regs.rbx
  rbp : d.regs.rbp = E.s0.regs.rbp
  r12 : d.regs.r12 = E.s0.regs.r12
  r13 : d.regs.r13 = E.s0.regs.r13
  r14 : d.regs.r14 = E.s0.regs.r14
  r15 : d.regs.r15 = E.s0.regs.r15
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.s0.zmms
  df : d.df = E.s0.df
  mem : d.dmem = E.s0.dmem

/-- The scan's registers at index `i`. -/
structure Sg (E : Ctx) (i ex nnt : Nat) (d : MachineData) : Prop where
  fx : Fx E d
  rax : d.regs.rax.toBitVec = BitVec.ofNat 64 i
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 E.P.n
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 ex
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 nnt

/-- Returned with `r`. -/
def Fin (E : Ctx) (r : Int) (u : MachineState) : Prop :=
  u.pc = E.ra ∧ u.data.regs.rax.toBitVec = BitVec.ofInt 64 r ∧
    u.data.regs.rsp = E.s0.regs.rsp + 8 ∧
    (u.data.regs.rbx = E.s0.regs.rbx ∧ u.data.regs.rbp = E.s0.regs.rbp ∧
      u.data.regs.r12 = E.s0.regs.r12 ∧ u.data.regs.r13 = E.s0.regs.r13 ∧
      u.data.regs.r14 = E.s0.regs.r14 ∧ u.data.regs.r15 = E.s0.regs.r15) ∧
    u.data.df = E.s0.df ∧ u.data.dmem = E.s0.dmem

/-- The model's verdict from the cell boundary `i`. -/
def val (P : Par) (i ex nnt : Nat) : Int := if scan P (P.n - i) i ex nnt 0 then 1 else 0

/-- A block's `Post` writing only `rax, rcx, rdx, r8, r9`. -/
theorem Fx.of_regs {E : Ctx} {d d' : MachineData} {a c x e f : UInt64} (h : Fx E d)
    (hr : d'.regs = { d.regs with rax := a, rcx := c, rdx := x, r8 := e, r9 := f })
    (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Fx E d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  constructor <;> simp only [hr, hz, hdf, hm] <;> assumption

/-- A return with `r` from a state with the fixed registers. -/
theorem Fin.of_ret {E : Ctx} {d : MachineData} {r : Int} (h : Fx E d) {u : MachineState}
    (hpc : u.pc = E.ra) (hrax : u.data.regs.rax.toBitVec = BitVec.ofInt 64 r)
    (hr : u.data.regs = { d.regs with rax := u.data.regs.rax, rsp := d.regs.rsp + 8 })
    (hm : u.data.dmem = d.dmem) (hdf : u.data.df = d.df) : Fin E r u := by
  refine ⟨hpc, hrax, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hdf, h.df], by rw [hm, h.mem]⟩ <;>
    rw [hr] <;> simp only [h.rsp, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15]

section
variable {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := h.dom.n_lt

theorem Ctx.Ok.lv_toInt : (BitVec.ofInt 32 E.P.level).toInt = E.P.level :=
  toInt_ofInt32 _ h.dom.level_ge h.dom.level_lt

theorem Ctx.Ok.ptn_toInt (k : Nat) (hk : k < E.P.n) : (BitVec.ofInt 32 (E.P.ptn k)).toInt = E.P.ptn k :=
  toInt_ofInt32 _ (h.dom.ptn_ge k hk) (h.dom.ptn_lt k hk)

theorem Ctx.Ok.load' {d : MachineData} (hf : Fx E d) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt d.dmem (E.A + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.ptn k)).toNat : Int) := by
  rw [hf.mem]; exact h.load k hk

theorem Ctx.Ok.ret' {d : MachineData} (hf : Fx E d) :
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some (E.ra.toBitVec.toNat : Int) := by
  rw [hf.mem, hf.rsp]; exact h.ret

end

/-! ## The model, between cell boundaries -/

/-- Singletons: `ptn[i..t) <= level` leave the scan's state alone. -/
theorem scan_sing (P : Par) (n ex nnt t : Nat) (ht : t ≤ n) :
    ∀ d i, i + d = t → (∀ j, i ≤ j → j < t → ¬ P.level < P.ptn j) →
      scan P (n - i) i ex nnt 0 = scan P (n - t) t ex nnt 0
  | 0, i, hi, _ => by rw [show i = t by omega]
  | d + 1, i, hi, hle => by
    rw [show n - i = (n - (i + 1)) + 1 by omega, scan, if_neg (hle i (Nat.le_refl _) (by omega)), if_pos rfl]
    exact scan_sing P n ex nnt t ht d (i + 1) (by omega) fun j h1 h2 => hle j (by omega) h2

/-- A nontrivial cell starts at `t`. -/
theorem scan_start (P : Par) (n ex nnt t : Nat) (ht : t < n) (hgt : P.level < P.ptn t) :
    scan P (n - t) t ex nnt 0 = scan P (n - (t + 1)) (t + 1) ex nnt (t + 1 - t) := by
  rw [show n - t = (n - (t + 1)) + 1 by omega, scan, if_pos hgt, show t + 1 - t = 0 + 1 by omega]

/-- A nontrivial cell from `st` ends at `e`. -/
theorem scan_end (P : Par) (n ex nnt st e : Nat) (he : e < n) (hst : st < e) (hle : ¬ P.level < P.ptn e) :
    scan P (n - e) e ex nnt (e - st) =
      if nnt + 2 < ex + (e - st) ∧ 4 < ex + (e - st) then false
      else scan P (n - (e + 1)) (e + 1) (ex + (e - st)) (nnt + 1) 0 := by
  rw [show n - e = (n - (e + 1)) + 1 by omega, scan, if_neg hle, if_neg (by omega)]

end NautyVerified.Hybrid.CaAsm
