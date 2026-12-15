import PuStep
import PuArith
import CellsBytes

/-!
# The native state of `nv_put_core`

`Ctx` fixes the bases of `a` (`A`) and `buf` (`B`), the entry bytes of `a`, the model's
inputs and the native entry state. `Ctx.Img E g m`: native memory `m` holds the two regions,
`a` (`4n` bytes, its entry bytes) and `buf` (`NV_CAP` bytes `g`), and the entry memory
elsewhere. `Ctx.Ok`: the model's domain holds, the regions are apart and the return slot lies
outside them, and the entry bytes of `a` decode to the model's `int`s.

`Lr E k len d`: the loop's registers after `k` numbers and `len` bytes of text: `rdi = &a[j]`,
`rsi = &a[n]`, `r9 = &a[j+k]`, `r10 = buf + NV_CAP - 24 - pos`, `r14 = buf`,
`r8 = buf + len`, the five constants, the callee-saved registers parked in `xmm0-3` (`Z E`),
and the untouched `rsp`, `rbp`, `r15`, DF.
-/

namespace NautyVerified.Hybrid.PuAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.PutCore

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  B : BitVec 64
  fa : Nat → UInt8
  P : Par
  s0 : MachineData

/-- The bytes of a model buffer. -/
def bufOf (l : List Nat) (j : Nat) : UInt8 := UInt8.ofNat (l.getD j 0)

/-- The regions with `buf`'s bytes `g`. -/
def Ctx.regions (E : Ctx) (g : Nat → UInt8) : List Region :=
  [(E.A, 4 * E.P.n, E.fa), (E.B, cap, g)]

def Ctx.Img (E : Ctx) (g : Nat → UInt8) (m : DataMem) : Prop :=
  Holds m (view (E.regions g) (E.s0.dmem[·]?))

structure Ctx.Ok (E : Ctx) : Prop where
  dom : Dom E.P
  apart : ∀ g, (E.regions g).Pairwise Apart
  slot : ∀ g, ∀ r ∈ E.regions g, ∀ a, Inside r.1 r.2.1 a → 8 ≤ (a - E.s0.regs.rsp.toBitVec).toNat
  wa : ∀ k < E.P.n, Int.ofBytes ((List.range 4).map fun i => E.fa (4 * k + i)) = E.P.a k % 2 ^ 32
  ar : ∀ k < E.P.n, -2 ^ 31 ≤ E.P.a k ∧ E.P.a k < 2 ^ 31

/-- The vector registers after the entry block: `rbx, r12, r13, r14` in `xmm0-3`. -/
def Ctx.Z (E : Ctx) : RegZmms :=
  { E.s0.zmms with
      zmm0 := vx E.s0.regs.rbx.toBitVec, zmm1 := vx E.s0.regs.r12.toBitVec,
      zmm2 := vx E.s0.regs.r13.toBitVec, zmm3 := vx E.s0.regs.r14.toBitVec }

/-- The loop's registers after `k` numbers and `len` bytes. -/
structure Lr (E : Ctx) (k len : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A + BitVec.ofNat 64 (4 * E.P.j)
  rsi : d.regs.rsi.toBitVec = E.A + BitVec.ofNat 64 (4 * E.P.n)
  r9 : d.regs.r9.toBitVec = E.A + BitVec.ofNat 64 (4 * (E.P.j + k))
  r10 : d.regs.r10.toBitVec = E.B + (32744#64 - BitVec.ofNat 64 E.P.pos)
  r14 : d.regs.r14.toBitVec = E.B
  r8 : d.regs.r8.toBitVec = E.B + BitVec.ofNat 64 len
  rdx : d.regs.rdx.toBitVec = 5243#64
  r11 : d.regs.r11.toBitVec = 18446744073702998017#64
  rbx : d.regs.rbx.toBitVec = 103#64
  r12 : d.regs.r12.toBitVec = 18446744073709549057#64
  r13 : d.regs.r13.toBitVec = 43758137392#64
  rsp : d.regs.rsp = E.s0.regs.rsp
  rbp : d.regs.rbp = E.s0.regs.rbp
  r15 : d.regs.r15 = E.s0.regs.r15
  zmm : d.zmms = E.Z
  df : d.df = E.s0.df

/-! ## Facts from the domain -/

section
variable {E : Ctx} (h : E.Ok)
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := h.dom.n_lt
theorem Ctx.Ok.j_lt : E.P.j < E.P.n := h.dom.j_lt
theorem Ctx.Ok.pos_le : E.P.pos ≤ limit := h.dom.pos_le

/-- `a[k]`, loaded natively. -/
theorem Ctx.Ok.load_a {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 (4 * k)) 4 =
      some ((BitVec.ofInt 32 (E.P.a k)).toNat : Int) := by
  have hl := h.n_lt
  have := load_region hm (h.apart g) (k := 0) (by simp [Ctx.regions]) (o := 4 * k) (n := 4)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [this, h.wa k hk, BitVec.toNat_ofInt]
  congr 1
  omega

/-- An 8-byte store at offset `o` of `buf`. -/
theorem Ctx.Ok.store_buf {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (o : Nat) (ho : o + 8 ≤ cap)
    (v : Int) :
    E.Img (fun j => if o ≤ j ∧ j < o + 8 then (Int.toBytes 8 v)[j - o]! else g j)
      (Mem.storeInt m (E.B + BitVec.ofNat 64 o) 8 v) := by
  have := holds_store hm (h.apart g) (k := 1) (by simp [Ctx.regions]) (o := o) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions, cap]) v
  simpa [Ctx.regions, Ctx.Img] using this

/-- A store at offset `o` of `buf` is to mapped memory. -/
theorem Ctx.Ok.mapped_buf {g : Nat → UInt8} {m : DataMem} (hm : E.Img g m) (o : Nat) (ho : o + 8 ≤ cap) :
    (Mem.loadInt m (E.B + BitVec.ofNat 64 o) 8).isSome := by
  have := load_region hm (h.apart g) (k := 1) (by simp [Ctx.regions]) (o := o) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions, cap])
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this]; rfl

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

/-- Views with `buf` bytes agreeing below `NV_CAP` agree. -/
theorem Ctx.img_congr {E : Ctx} {g g' : Nat → UInt8} {m : DataMem} (hm : E.Img g m)
    (hg : ∀ j < cap, g j = g' j) : E.Img g' m := by
  intro a
  rw [hm a]
  have hs : AllSame (E.regions g) (E.regions g') :=
    ⟨⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, hg⟩, trivial⟩
  exact view_congr _ _ _ hs a

/-! ## The model's buffer -/

theorem put_length (b : List Nat) (o : Nat) (c : List Nat) (h : o + c.length ≤ b.length) :
    (put b o c).length = b.length := by
  unfold put; simp; omega

theorem put_getD (b : List Nat) (o : Nat) (c : List Nat) (h : o + c.length ≤ b.length) (i : Nat) :
    (put b o c).getD i 0 = if o ≤ i ∧ i < o + c.length then c.getD (i - o) 0 else b.getD i 0 := by
  unfold put
  have ht : (b.take o).length = o := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : i < o
  · rw [if_neg (by omega), List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1]
  · rw [List.getElem?_append_right (by omega), ht]
    by_cases h2 : i < o + c.length
    · rw [if_pos ⟨by omega, h2⟩, List.getElem?_append_left (by omega)]
    · rw [if_neg (by omega), List.getElem?_append_right (by omega), List.getElem?_drop]
      congr 2
      omega

theorem word_length (x : Nat) (hx : x ≤ 9999) : (word x).length = 8 := by
  unfold word; rw [List.length_append, List.length_replicate, text_length]; have := zN_le x; omega

/-- The bytes of the 8-byte store of `v x`: the model's `put` of `word x`. -/
theorem bufOf_put (b : List Nat) (o x : Nat) (hx : x ≤ 9999) (h : o + 8 ≤ b.length) :
    (fun j => if o ≤ j ∧ j < o + 8 then (Int.toBytes 8 (BitVec.ofNat 64 (vN x)).toInt)[j - o]! else bufOf b j) =
      bufOf (put b o (word x)) := by
  funext j
  have hw := word_length x hx
  unfold bufOf
  rw [put_getD _ _ _ (by omega), hw]
  split
  · rw [store8_byte _ _ (by omega), wordByte, toNat_ofNat_lt _ ?_, vN_byte x hx _ (by omega)]
    unfold vN; apply Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
    obtain ⟨d0, d1, d2, d3, h0, h1, h2, h3, rfl⟩ := digits x hx
    rw [dN_dg h0 h1 h2 h3]; unfold ascii; omega
  · rfl

end NautyVerified.Hybrid.PuAsm
