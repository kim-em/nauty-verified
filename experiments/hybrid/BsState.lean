import CellsStep
import NautyVerified.Proofs.Sparse.BestcellSgCore.Model

/-!
# The native image of the `bestcell_sg_core` model state

`Ctx` fixes the struct address, the region bases, the read-only model inputs and the native
entry state. `Ctx.Img E s m` says that native memory `m` holds the model contents `s` in the
four written regions (`w1 .. w4`, each `4n` bytes) and the entry memory elsewhere. The
read-only inputs (the struct's fields `0..87`, `v`, `d`, `e`, `lab`, `ptn`) and the
return-address slot are `Ctx.Fixed`: no written region meets them, so they read as at entry
(`Ctx.Ok`).
-/

namespace NautyVerified.Hybrid.BsAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse.BestcellSgCore
open NautyVerified.Sparse.RefineSg (upd)

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  v : BitVec 64
  d : BitVec 64
  e : BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  P : Par
  s0 : MachineData

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.w1, 4 * E.P.n, ib s.w1), (E.w2, 4 * E.P.n, ib s.w2), (E.w3, 4 * E.P.n, ib s.w3),
   (E.w4, 4 * E.P.n, ib s.w4)]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct fields (`0..87`), `v`, `d`, `e`,
    `lab`, `ptn` and the return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  Inside E.A 88 a ∨ Inside E.v (8 * E.P.n) a ∨ Inside E.d (4 * E.P.n) a ∨ Inside E.e (4 * E.P.elen) a ∨
    Inside E.lab (4 * E.P.n) a ∨ Inside E.ptn (4 * E.P.n) a ∨ Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) : Prop where
  n_lt : E.P.n < 2 ^ 31
  elen_lt : 4 * E.P.elen < 2 ^ 64
  level : -2 ^ 31 ≤ E.P.level ∧ E.P.level < 2 ^ 31
  apart : ∀ s, (E.regions s).Pairwise Apart
  out : ∀ a, E.Fixed a → ∀ s, ∀ r ∈ E.regions s, ¬ Inside r.1 r.2.1 a
  p_v : Mem.loadInt E.s0.dmem E.A 8 = some (E.v.toNat : Int)
  p_d : Mem.loadInt E.s0.dmem (E.A + 8) 8 = some (E.d.toNat : Int)
  p_e : Mem.loadInt E.s0.dmem (E.A + 16) 8 = some (E.e.toNat : Int)
  p_lab : Mem.loadInt E.s0.dmem (E.A + 24) 8 = some (E.lab.toNat : Int)
  p_ptn : Mem.loadInt E.s0.dmem (E.A + 32) 8 = some (E.ptn.toNat : Int)
  p_w1 : Mem.loadInt E.s0.dmem (E.A + 40) 8 = some (E.w1.toNat : Int)
  p_w2 : Mem.loadInt E.s0.dmem (E.A + 48) 8 = some (E.w2.toNat : Int)
  p_w3 : Mem.loadInt E.s0.dmem (E.A + 56) 8 = some (E.w3.toNat : Int)
  p_w4 : Mem.loadInt E.s0.dmem (E.A + 64) 8 = some (E.w4.toNat : Int)
  f_level : Mem.loadInt E.s0.dmem (E.A + 80) 4 = some (E.P.level % 2 ^ 32)
  f_n : Mem.loadInt E.s0.dmem (E.A + 84) 4 = some (E.P.n : Int)
  vw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.v + BitVec.ofNat 64 (8 * k)) 8 = some (E.P.v k : Int)
  dw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.d + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.d k % 2 ^ 32)
  ew : ∀ p < E.P.elen, Mem.loadInt E.s0.dmem (E.e + BitVec.ofNat 64 (4 * p)) 4 = some (E.P.e p % 2 ^ 32)
  lw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.lab k % 2 ^ 32)
  pw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.ptn + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.ptn k % 2 ^ 32)
  vI : ∀ k, E.P.v k < 2 ^ 64
  dI : ∀ k, -2 ^ 31 ≤ E.P.d k ∧ E.P.d k < 2 ^ 31
  ptn_rng : ∀ k < E.P.n, -2 ^ 31 ≤ E.P.ptn k ∧ E.P.ptn k < 2 ^ 31

theorem toNat_ofInt32' (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

theorem inside_add' (b : BitVec 64) (L o j : Nat) (hj : o + j < L) (hL : L < 2 ^ 64) :
    Inside b L (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  simp only [Inside]
  rw [show b + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b = BitVec.ofNat 64 (o + j) by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A nonnegative `int` below `2 ^ 31` as the 32-bit value read. -/
theorem ofInt_nat_lt (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    x % 2 ^ 32 = ((BitVec.ofNat 32 x.toNat).toNat : Int) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

section
variable {E : Ctx} (h : E.Ok) {s : St} {m : DataMem}
include h

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 88) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w :=
  h.load_fixed hm _ _ fun j hj => .inl (inside_add' _ _ _ _ (by omega) (by decide))

theorem Ctx.Ok.load_struct0 (hm : E.Img s m) : Mem.loadInt m E.A 8 = Mem.loadInt E.s0.dmem E.A 8 := by
  have := h.load_struct hm 0 8 (by omega)
  simpa using this

theorem Ctx.Ok.load_v (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.v + BitVec.ofNat 64 (8 * k)) 8 = some ((BitVec.ofNat 64 (E.P.v k)).toNat : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inl (inside_add' _ _ _ _ ?_ ?_)), h.vw k hk,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.vI k)]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_d (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.d + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.d k)).toNat : Int) := by
  rw [toNat_ofInt32', h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_))), h.dw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_e (hm : E.Img s m) (p : Nat) (hp : p < E.P.elen) :
    Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * p)) 4 = some ((BitVec.ofInt 32 (E.P.e p)).toNat : Int) := by
  rw [toNat_ofInt32', h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_)))),
    h.ew p hp]
  · omega
  · have := h.elen_lt; omega

theorem Ctx.Ok.load_lab (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.lab k)).toNat : Int) := by
  rw [toNat_ofInt32', h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_))))),
    h.lw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_ptn (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.ptn k)).toNat : Int) := by
  rw [toNat_ofInt32',
    h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_)))))),
    h.pw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_ret (hm : E.Img s m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
  have := inside_add' E.s0.regs.rsp.toBitVec 8 0 j (by omega) (by decide)
  simpa using this

/-! ## Loads and stores in the written regions -/

theorem Ctx.Ok.regions_len (k : Nat) (hk : k < (E.regions s).length) : (E.regions s)[k].2.1 < 2 ^ 64 := by
  have := h.n_lt
  have hl : (E.regions s).length = 4 := rfl
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega

/-- The written region `k` (`w1 .. w4`) of the state. -/
def wOf (s : St) : Nat → Nat → Int
  | 0 => s.w1
  | 1 => s.w2
  | 2 => s.w3
  | _ => s.w4

def Ctx.wb (E : Ctx) : Nat → BitVec 64
  | 0 => E.w1
  | 1 => E.w2
  | 2 => E.w3
  | _ => E.w4

theorem Ctx.Ok.load_w (hm : E.Img s m) (k : Nat) (hk : k < 4) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.wb k + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (wOf s k i)).toNat : Int) := by
  have := load_region hm (h.apart s) (k := k) (by simp [Ctx.regions]; omega) (o := 4 * i) (n := 4)
    (by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          simp [Ctx.regions] <;> omega)
    (h.regions_len k (by simp [Ctx.regions]; omega))
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
  · simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
    simp only [Ctx.wb, wOf]
    rw [this, ofBytes_ib, toNat_ofInt32']

theorem Ctx.Ok.load_w1 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.w1 + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.w1 i)).toNat : Int) :=
  h.load_w hm 0 (by decide) i hi
theorem Ctx.Ok.load_w2 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.w2 + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.w2 i)).toNat : Int) :=
  h.load_w hm 1 (by decide) i hi
theorem Ctx.Ok.load_w3 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.w3 + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.w3 i)).toNat : Int) :=
  h.load_w hm 2 (by decide) i hi

theorem Ctx.Ok.load_w4 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.w4 + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.w4 i)).toNat : Int) :=
  h.load_w hm 3 (by decide) i hi

theorem Ctx.Ok.store_w1 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with w1 := upd s.w1 i x }
      (Mem.storeInt m (E.w1 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.store_w2 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with w2 := upd s.w2 i x }
      (Mem.storeInt m (E.w2 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 1 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.store_w3 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with w3 := upd s.w3 i x }
      (Mem.storeInt m (E.w3 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 2) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 2 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.store_w4 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with w4 := upd s.w4 i x }
      (Mem.storeInt m (E.w4 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 3) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 3 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.mapped_w1 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.w1 + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_w1 hm i hi]; rfl
theorem Ctx.Ok.mapped_w2 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.w2 + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_w2 hm i hi]; rfl
theorem Ctx.Ok.mapped_w3 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.w3 + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_w3 hm i hi]; rfl
theorem Ctx.Ok.mapped_w4 (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.w4 + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_w4 hm i hi]; rfl

end

theorem Ctx.img_congr {E : Ctx} {s s' : St} {m : DataMem} (h : E.regions s = E.regions s')
    (hm : E.Img s m) : E.Img s' m := by
  unfold Ctx.Img at *; rw [← h]; exact hm

end NautyVerified.Hybrid.BsAsm
