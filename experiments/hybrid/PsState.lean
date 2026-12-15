import PsStep
import PsBits
import CellsBytes

/-!
# The native state of `permset_core`

`Ctx` fixes the bases of `set1` (`A`), `set2` (`B`) and `perm` (`Q`), the entry bytes of `set1`
and `perm`, the model's inputs and the native entry state. `Ctx.Img E g m`: native memory `m`
holds the three regions with `set2`'s bytes `g` and the entry memory elsewhere. `Ctx.Ok`: the
model's domain holds, the regions are apart and the return slot lies outside them, and the entry
bytes of `set1` and `perm` decode to the model's words and `int`s.

`Fx E d`: the registers fixed through the routine (`rdi A`, `rsi B`, `rdx m`, the callee-saved
registers, `rsp`, the vector registers and DF). `Zr E j d` adds the zero loop's (`r8 = j`,
`rax = 0`, `r11 = Q`), `Fr E w d` the word loop's (`r8 = w`, `r11 = pw = Q + 256 w`).
-/

namespace NautyVerified.Hybrid.PsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PermsetCore

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  B : BitVec 64
  Q : BitVec 64
  f1 : Nat → UInt8
  f3 : Nat → UInt8
  P : Par
  s0 : MachineData

/-- The regions with `set2`'s bytes `g`. -/
def Ctx.regions (E : Ctx) (g : Nat → UInt8) : List Region :=
  [(E.A, 8 * E.P.m, E.f1), (E.B, 8 * E.P.m, g), (E.Q, 4 * E.P.n, E.f3)]

def Ctx.Img (E : Ctx) (g : Nat → UInt8) (m : DataMem) : Prop :=
  Holds m (view (E.regions g) (E.s0.dmem[·]?))

structure Ctx.Ok (E : Ctx) : Prop where
  dom : Dom E.P
  apart : ∀ g, (E.regions g).Pairwise Apart
  slot : ∀ g, ∀ r ∈ E.regions g, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - E.s0.regs.rsp.toBitVec).toNat
  w1 : ∀ k < E.P.m, Int.ofBytes ((List.range 8).map fun j => E.f1 (8 * k + j)) = ((E.P.set1 k).toNat : Int)
  w3 : ∀ k < E.P.n, Int.ofBytes ((List.range 4).map fun j => E.f3 (4 * k + j)) = E.P.perm k % 2 ^ 32

/-- The registers fixed through the routine. -/
structure Fx (E : Ctx) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  rsi : d.regs.rsi.toBitVec = E.B
  rdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 E.P.m
  rbx : d.regs.rbx = E.s0.regs.rbx
  rbp : d.regs.rbp = E.s0.regs.rbp
  r12 : d.regs.r12 = E.s0.regs.r12
  r13 : d.regs.r13 = E.s0.regs.r13
  r14 : d.regs.r14 = E.s0.regs.r14
  r15 : d.regs.r15 = E.s0.regs.r15
  rsp : d.regs.rsp = E.s0.regs.rsp
  zmm : d.zmms = E.s0.zmms
  df : d.df = E.s0.df

/-- The zero loop's registers at word `j`. -/
structure Zr (E : Ctx) (j : Nat) (d : MachineData) : Prop where
  fx : Fx E d
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 j
  rax : d.regs.rax.toBitVec = 0#64
  r11 : d.regs.r11.toBitVec = E.Q

/-- The word loop's registers at word `w`. -/
structure Fr (E : Ctx) (w : Nat) (d : MachineData) : Prop where
  fx : Fx E d
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 w
  r11 : d.regs.r11.toBitVec = E.Q + BitVec.ofNat 64 (256 * w)

/-- A block's `Post` writing only `rax, rcx, r8, r9, r10, r11`. -/
theorem Fx.of_regs {E : Ctx} {d d' : MachineData} {a c e f t u : UInt64} (h : Fx E d)
    (hr : d'.regs = { d.regs with rax := a, rcx := c, r8 := e, r9 := f, r10 := t, r11 := u })
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) : Fx E d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  constructor <;> simp only [hr, hz, hdf] <;> assumption

theorem Fx.same {E : Ctx} {d d' : MachineData} (h : Fx E d) (hr : d'.regs = d.regs) (hz : d'.zmms = d.zmms)
    (hdf : d'.df = d.df) : Fx E d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  constructor <;> simp only [hr, hz, hdf] <;> assumption

theorem Zr.same {E : Ctx} {j : Nat} {d d' : MachineData} (h : Zr E j d) (hr : d'.regs = d.regs)
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) : Zr E j d' :=
  ⟨h.fx.same hr hz hdf, by rw [hr]; exact h.r8, by rw [hr]; exact h.rax, by rw [hr]; exact h.r11⟩

theorem Fr.same {E : Ctx} {w : Nat} {d d' : MachineData} (h : Fr E w d) (hr : d'.regs = d.regs)
    (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) : Fr E w d' :=
  ⟨h.fx.same hr hz hdf, by rw [hr]; exact h.r8, by rw [hr]; exact h.r11⟩

/-! ## Address arithmetic -/

theorem addr_perm (Q : BitVec 64) (w c : Nat) :
    Q + BitVec.ofNat 64 (256 * w) + BitVec.ofNat 64 (4 * c) = Q + BitVec.ofNat 64 (4 * (64 * w + c)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

theorem addr_pw (Q : BitVec 64) (w : Nat) :
    Q + BitVec.ofNat 64 (256 * w) + 256#64 = Q + BitVec.ofNat 64 (256 * (w + 1)) := by
  rw [BitVec.add_assoc, show (256#64) = BitVec.ofNat 64 256 from rfl, ← BitVec.ofNat_add]
  congr 2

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

/-- An element of `set1` lies below `n`. -/
theorem Ctx.Ok.elt_lt (w c : Nat) (hw : w < E.P.m) (hc : c < 64)
    (hb : (E.P.set1 w).getMsbD c = true) : 64 * w + c < E.P.n := by
  apply Nat.lt_of_not_le
  intro hle
  have := h.dom.tail (64 * w + c - E.P.n) (by omega)
  rw [show E.P.n + (64 * w + c - E.P.n) = 64 * w + c by omega, show (64 * w + c) / 64 = w by omega,
    show (64 * w + c) % 64 = c by omega, hb] at this
  cases this

/-- The word `k` of `set1`, loaded natively. -/
theorem Ctx.Ok.load_set1 {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (k : Nat) (hk : k < E.P.m) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 (8 * k)) 8 = some ((E.P.set1 k).toNat : Int) := by
  have hl := h.m_lt
  have := load_region hm (h.apart g) (k := 0) (by simp [Ctx.regions]) (o := 8 * k) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [this, h.w1 k hk]

/-- `perm[k]`, loaded natively. -/
theorem Ctx.Ok.load_perm {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.Q + BitVec.ofNat 64 (4 * k)) 4 =
      some ((BitVec.ofNat 32 (E.P.perm k).toNat).toNat : Int) := by
  have hl := h.n_lt
  have := load_region hm (h.apart g) (k := 2) (by simp [Ctx.regions]) (o := 4 * k) (n := 4)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, h.w3 k hk]
  have := h.dom.perm k hk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  congr 1
  omega

/-- The word `k` of `set2`, loaded natively. -/
theorem Ctx.Ok.load_set2 {s : Nat → BitVec 64} {m : DataMem} (hm : E.Img (wb s) m) (k : Nat)
    (hk : k < E.P.m) : Mem.loadInt m (E.B + BitVec.ofNat 64 (8 * k)) 8 = some ((s k).toNat : Int) := by
  have hl := h.m_lt
  have := load_region hm (h.apart _) (k := 1) (by simp [Ctx.regions]) (o := 8 * k) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, ofBytes_wb]

/-- An 8-byte store at word `k` of `set2`. -/
theorem Ctx.Ok.store_set2 {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (k : Nat) (hk : k < E.P.m)
    (v : Int) :
    E.Img (fun j => if 8 * k ≤ j ∧ j < 8 * k + 8 then (Int.toBytes 8 v)[j - 8 * k]! else g j)
      (Mem.storeInt m (E.B + BitVec.ofNat 64 (8 * k)) 8 v) := by
  have hl := h.m_lt
  have := holds_store hm (h.apart g) (k := 1) (by simp [Ctx.regions]) (o := 8 * k) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega) v
  simpa [Ctx.regions, Ctx.Img] using this

/-- The return slot reads its entry contents. -/
theorem Ctx.Ok.load_ret {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply load_outside hm
  intro j hj r hr hin
  have := h.slot g r hr _ hin
  rw [show E.s0.regs.rsp.toBitVec + BitVec.ofNat 64 j - E.s0.regs.rsp.toBitVec = BitVec.ofNat 64 j by
    bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  omega

end

/-- Views with `set2` bytes agreeing below `8 m` agree. -/
theorem Ctx.img_congr {E : Ctx} {g g' : Nat → UInt8} {m : DataMem} (hm : E.Img g m)
    (hg : ∀ j < 8 * E.P.m, g j = g' j) : E.Img g' m := by
  intro a
  rw [hm a]
  have hs : AllSame (E.regions g) (E.regions g') :=
    ⟨⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, hg⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, trivial⟩
  exact view_congr _ _ _ hs a

end NautyVerified.Hybrid.PsAsm
