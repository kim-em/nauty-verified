import IgStep
import CellsBytes
import NautyVerified.Proofs.Sparse.IsautomSgCore.Model

/-!
# The native image of the `isautom_sg_core` model state

`Ctx` fixes the struct address `A`, the region bases (`v`, `d`, `e`, `p`, `M` the marks),
the read-only model inputs, the entry counter `val0` and the native entry state. The two
written regions are the marks (`2 marksz` bytes) and the struct's `val` (4 bytes at
`A + 56`). `Ctx.Img E s m` says that native memory `m` holds the marks `s.mark` and the
counter `s.val` there and the entry memory elsewhere. The read-only inputs (the struct's
fields `0..55`, `v`, `d`, `e`, `p`) and the return-address slot are `Ctx.Fixed`: no written
region meets them, so they read as at entry (`Ctx.Ok`).
-/

namespace NautyVerified.Hybrid.IgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.IsautomSgCore
open NautyVerified.Sparse.RefineSg (upd)

set_option linter.deprecated false

/-- Byte `j` of a 16-bit array. -/
def mb (f : Nat → Nat) (j : Nat) : UInt8 := UInt8.ofNat (f (j / 2) / 256 ^ (j % 2) % 256)

structure Ctx where
  A : BitVec 64
  v : BitVec 64
  d : BitVec 64
  e : BitVec 64
  p : BitVec 64
  M : BitVec 64
  P : Par
  s0 : MachineData

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.M, 2 * E.P.marksz, mb s.mark), (E.A + 56, 4, ib fun _ => s.val)]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct fields (`0..55`), `v`, `d`, `e`,
    `p` and the return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  Inside E.A 56 a ∨ Inside E.v (8 * E.P.n) a ∨ Inside E.d (4 * E.P.n) a ∨ Inside E.e (4 * E.P.elen) a ∨
    Inside E.p (4 * E.P.n) a ∨ Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) : Prop where
  dom : Dom E.P
  dg : -2 ^ 31 ≤ E.P.digraph ∧ E.P.digraph < 2 ^ 31
  apart : ∀ s, (E.regions s).Pairwise Apart
  out : ∀ a, E.Fixed a → ∀ s, ∀ r ∈ E.regions s, ¬ Inside r.1 r.2.1 a
  p_v : Mem.loadInt E.s0.dmem E.A 8 = some (E.v.toNat : Int)
  p_d : Mem.loadInt E.s0.dmem (E.A + 8) 8 = some (E.d.toNat : Int)
  p_e : Mem.loadInt E.s0.dmem (E.A + 16) 8 = some (E.e.toNat : Int)
  p_p : Mem.loadInt E.s0.dmem (E.A + 24) 8 = some (E.p.toNat : Int)
  p_M : Mem.loadInt E.s0.dmem (E.A + 32) 8 = some (E.M.toNat : Int)
  f_marksz : Mem.loadInt E.s0.dmem (E.A + 40) 8 = some (E.P.marksz : Int)
  f_dg : Mem.loadInt E.s0.dmem (E.A + 48) 4 = some (E.P.digraph % 2 ^ 32)
  f_n : Mem.loadInt E.s0.dmem (E.A + 52) 4 = some (E.P.n : Int)
  vw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.v + BitVec.ofNat 64 (8 * k)) 8 = some (E.P.v k : Int)
  dw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.d + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.d k % 2 ^ 32)
  ew : ∀ q < E.P.elen, Mem.loadInt E.s0.dmem (E.e + BitVec.ofNat 64 (4 * q)) 4 = some (E.P.e q % 2 ^ 32)
  pw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.p + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.p k % 2 ^ 32)
  dI : ∀ k < E.P.n, E.P.d k < 2 ^ 31

theorem toNat_ofInt32 (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

theorem inside_add (b : BitVec 64) (L o j : Nat) (hj : o + j < L) (hL : L < 2 ^ 64) :
    Inside b L (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  simp only [Inside]
  rw [show b + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b = BitVec.ofNat 64 (o + j) by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-! ## Two-byte marks -/

theorem ofBytes_mb (f : Nat → Nat) (x : Nat) (hf : f x < 65536) :
    Int.ofBytes ((List.range 2).map fun j => mb f (2 * x + j)) = (f x : Int) := by
  have h0 : (2 * x + 0) / 2 = x ∧ (2 * x + 0) % 2 = 0 := ⟨by omega, by omega⟩
  have h1 : (2 * x + 1) / 2 = x ∧ (2 * x + 1) % 2 = 1 := ⟨by omega, by omega⟩
  simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, Int.ofBytes,
    List.foldr_cons, List.foldr_nil, mb, h0.1, h0.2, h1.1, h1.2]
  simp only [UInt8.toNat_ofNat', Nat.pow_zero, Nat.pow_one, Nat.div_one]
  omega

theorem toBytes2 (x : Int) : Int.toBytes 2 x = [(x % 256).toNat.toUInt8, (x / 256 % 256).toNat.toUInt8] := by
  simp [Int.toBytes, Int.take]

/-- The bytes a 2-byte store of `BitVec.ofInt 16 y` writes. -/
theorem store2_byte (y : Int) (k : Nat) (hk : k < 2) :
    (Int.toBytes 2 (BitVec.ofInt 16 y).toInt)[k]! = UInt8.ofNat (lo y / 256 ^ k % 256) := by
  rw [toBytes2, BitVec.toInt_ofInt]
  have hb : ∀ z : Int, z.bmod (2 ^ 16) = if z % 2 ^ 16 < 2 ^ 15 then z % 2 ^ 16 else z % 2 ^ 16 - 2 ^ 16 := by
    intro z; simp [Int.bmod]
  rw [hb y]
  have h0 : 0 ≤ y % 2 ^ 16 := Int.emod_nonneg _ (by decide)
  have h1 : y % 2 ^ 16 < 2 ^ 16 := Int.emod_lt_of_pos _ (by decide)
  simp only [lo, show (65536 : Int) = 2 ^ 16 from rfl]
  generalize y % 2 ^ 16 = u at h0 h1
  have : (u.toNat : Int) = u := Int.toNat_of_nonneg h0
  generalize u.toNat = w at this
  subst this
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    split <;> simp [UInt8.toNat_ofNat', CellsAsm.toUInt8_eq] <;> omega

theorem mb_store (f : Nat → Nat) (x : Nat) (y : Int) :
    (fun j => if 2 * x ≤ j ∧ j < 2 * x + 2 then (Int.toBytes 2 (BitVec.ofInt 16 y).toInt)[j - 2 * x]!
      else mb f j) = mb (upd f x (lo y)) := by
  funext j
  split
  · rename_i h
    rw [store2_byte _ _ (by omega), mb, upd, if_pos (by omega), show j - 2 * x = j % 2 by omega]
  · rename_i h
    rw [mb, mb, upd, if_neg (by omega)]

theorem lo_lt (y : Int) : lo y < 65536 := by unfold lo; omega

/-! ## Facts from the domain -/

section
variable {E : Ctx} (h : E.Ok) {s : St} {m : DataMem}
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := h.dom.n_lt
theorem Ctx.Ok.n_pos : 0 < E.P.n := h.dom.n_pos
theorem Ctx.Ok.marksz_lt : E.P.marksz < 2 ^ 61 := h.dom.marksz_lt
theorem Ctx.Ok.elen_lt : E.P.elen < 2 ^ 61 := h.dom.elen_lt

theorem Ctx.Ok.vI (k : Nat) (hk : k < E.P.n) : E.P.v k < 2 ^ 61 := by
  have := h.dom.deg k hk; have := h.elen_lt; omega

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 56) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w :=
  h.load_fixed hm _ _ fun j hj => .inl (inside_add _ _ _ _ (by omega) (by decide))

theorem Ctx.Ok.load_v (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.v + BitVec.ofNat 64 (8 * k)) 8 = some ((BitVec.ofNat 64 (E.P.v k)).toNat : Int) := by
  have := h.vI k hk
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inl (inside_add _ _ _ _ ?_ ?_)), h.vw k hk,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_d (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.d + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.d k)).toNat : Int) := by
  rw [toNat_ofInt32, h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_))), h.dw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_e (hm : E.Img s m) (q : Nat) (hq : q < E.P.elen) :
    Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * q)) 4 = some ((BitVec.ofInt 32 (E.P.e q)).toNat : Int) := by
  rw [toNat_ofInt32, h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_)))),
    h.ew q hq]
  · omega
  · have := h.elen_lt; omega

theorem Ctx.Ok.load_p (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.p + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.p k)).toNat : Int) := by
  rw [toNat_ofInt32, h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_))))),
    h.pw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_ret (hm : E.Img s m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inr (.inr (.inr (.inr ?_))))
  have := inside_add E.s0.regs.rsp.toBitVec 8 0 j (by omega) (by decide)
  simpa using this

/-! ## The written regions -/

theorem Ctx.Ok.regions_len (k : Nat) (hk : k < (E.regions s).length) : (E.regions s)[k].2.1 < 2 ^ 64 := by
  have := h.marksz_lt
  have hl : (E.regions s).length = 2 := rfl
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [Ctx.regions] <;> omega

/-- `mark[x]`, loaded natively. -/
theorem Ctx.Ok.load_mark (hm : E.Img s m) (x : Nat) (hx : x < E.P.marksz) (hf : s.mark x < 65536) :
    Mem.loadInt m (E.M + BitVec.ofNat 64 (2 * x)) 2 = some ((BitVec.ofNat 16 (s.mark x)).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 2 * x) (n := 2)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [this, ofBytes_mb _ _ hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]

/-- `mark[x] = (short)y`, stored natively. -/
theorem Ctx.Ok.store_mark (hm : E.Img s m) (x : Nat) (hx : x < E.P.marksz) (y : Int) :
    E.Img { s with mark := upd s.mark x (lo y) }
      (Mem.storeInt m (E.M + BitVec.ofNat 64 (2 * x)) 2 (BitVec.ofInt 16 y).toInt) := by
  have := holds_store hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 2 * x) (n := 2)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions])) (BitVec.ofInt 16 y).toInt
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [mb_store] at this
  exact this

theorem Ctx.Ok.mapped_mark (hm : E.Img s m) (x : Nat) (hx : x < E.P.marksz) :
    (Mem.loadInt m (E.M + BitVec.ofNat 64 (2 * x)) 2).isSome := by
  have := load_region hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 2 * x) (n := 2)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [this]; rfl

/-- The final store of the counter. -/
theorem Ctx.Ok.store_val (hm : E.Img s m) (y : Int) :
    E.Img { s with val := y } (Mem.storeInt m (E.A + 56) 4 (BitVec.ofInt 32 y).toInt) := by
  have := holds_store hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 0) (n := 4)
    (by simp [Ctx.regions]) (h.regions_len 1 (by simp [Ctx.regions])) (BitVec.ofInt 32 y).toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero, List.set_cons_succ,
    List.set_cons_zero] at this
  rw [show E.A + 56 + BitVec.ofNat 64 0 = E.A + 56 by simp] at this
  intro a
  rw [this a]
  apply view_congr
  refine ⟨⟨rfl, rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, fun j hj => ?_⟩, trivial⟩
  show (if 0 ≤ j ∧ j < 0 + 4 then (Int.toBytes 4 (BitVec.ofInt 32 y).toInt)[j - 0]! else _) =
    ib (fun _ => y) j
  rw [if_pos ⟨Nat.zero_le _, by simpa using hj⟩, Nat.sub_zero, store4_byte _ _ (by simpa using hj), ib,
    Nat.mod_eq_of_lt (by simpa using hj)]

/-- The counter, loaded natively. -/
theorem Ctx.Ok.load_val (hm : E.Img s m) :
    Mem.loadInt m (E.A + 56#64) 4 = some ((BitVec.ofInt 32 s.val).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 0) (n := 4)
    (by simp [Ctx.regions]) (h.regions_len 1 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero] at this
  rw [this, toNat_ofInt32]
  exact congrArg some (ofBytes_ib (fun _ => s.val) 0)

theorem Ctx.Ok.mapped_val (hm : E.Img s m) : (Mem.loadInt m (E.A + 56) 4).isSome := by
  have := load_region hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 0) (n := 4)
    (by simp [Ctx.regions]) (h.regions_len 1 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.ofNat_eq_ofNat,
    BitVec.add_zero] at this
  rw [show (E.A + 56) = E.A + 56#64 from rfl, this]; rfl

end

theorem Ctx.img_congr {E : Ctx} {s s' : St} {m : DataMem} (h : E.regions s = E.regions s')
    (hm : E.Img s m) : E.Img s' m := by
  unfold Ctx.Img at *; rw [← h]; exact hm

end NautyVerified.Hybrid.IgAsm
