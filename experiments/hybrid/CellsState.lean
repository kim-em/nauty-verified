import CellsBytes
import CellsFlags
import CellsCount
import Kraken.Tactics
import Kraken.X64.OmniSemantics

/-!
# The native image of the model state

`Ctx` fixes the struct address, the region bases, the read-only model inputs and
the native entry state. `Ctx.Img E s m` says that native memory `m` holds the
model contents `s` in the nine written regions (`posp` is the ninth, in `bucket`'s block) and the entry memory elsewhere.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  g : BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  nc : BitVec 64
  count : BitVec 64
  active : BitVec 64
  ws : BitVec 64
  bucket : BitVec 64
  wp : BitVec 64
  P : Par
  s0 : MachineData

/-- `*numcells` as a one-element array. -/
def ncf (s : St) (i : Nat) : Int := if i = 0 then s.numcells else 0
/-- `hint` and `maxpos` as a two-element array. -/
def hmf (s : St) (i : Nat) : Int := if i = 0 then s.hint else if i = 1 then s.maxpos else 0

/-- `posp = bucket + (n + 2)`: each listed cell's end, after `bucket`'s `n + 2` entries. -/
def Ctx.posp (E : Ctx) : BitVec 64 := E.bucket + BitVec.ofNat 64 (4 * (E.P.n + 2))

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.lab, 4 * E.P.n, ib s.lab), (E.ptn, 4 * E.P.n, ib s.ptn), (E.nc, 4, ib (ncf s)),
   (E.count, 4 * E.P.n, ib s.count), (E.active, 8 * E.P.m, wb s.active),
   (E.bucket, 4 * (E.P.n + 2), ib s.bucket), (E.wp, 4 * E.P.n, ib s.workperm),
   (E.A + 92, 8, ib (hmf s)), (E.posp, 4 * E.P.n, ib s.posp)]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct fields, the graph,
    `workset` and the return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  Inside E.A 92 a ∨ Inside (E.A + 104) 8 a ∨ Inside E.g (8 * E.P.m * E.P.n) a ∨
    Inside E.ws (8 * E.P.m) a ∨ Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) (lc : Nat) : Prop where
  n_pos : 0 < E.P.n
  n_le : E.P.n ≤ 64 * E.P.m
  m_lt : 64 * E.P.m < 2 ^ 31
  wn_pos : 0 < E.P.wn
  window : E.P.wlo + E.P.wn ≤ E.P.m
  level : -2 ^ 31 ≤ E.P.level ∧ E.P.level < 2 ^ 31
  lc_lt : lc < 32768
  apart : ∀ s, (E.regions s).Pairwise Apart
  out : ∀ a, E.Fixed a → ∀ s, ∀ r ∈ E.regions s, ¬ Inside r.1 r.2.1 a
  p_g : Mem.loadInt E.s0.dmem (E.A + 0) 8 = some (E.g.toNat : Int)
  p_lab : Mem.loadInt E.s0.dmem (E.A + 8) 8 = some (E.lab.toNat : Int)
  p_ptn : Mem.loadInt E.s0.dmem (E.A + 16) 8 = some (E.ptn.toNat : Int)
  p_nc : Mem.loadInt E.s0.dmem (E.A + 24) 8 = some (E.nc.toNat : Int)
  p_count : Mem.loadInt E.s0.dmem (E.A + 32) 8 = some (E.count.toNat : Int)
  p_active : Mem.loadInt E.s0.dmem (E.A + 40) 8 = some (E.active.toNat : Int)
  p_ws : Mem.loadInt E.s0.dmem (E.A + 48) 8 = some (E.ws.toNat : Int)
  p_bucket : Mem.loadInt E.s0.dmem (E.A + 56) 8 = some (E.bucket.toNat : Int)
  p_wp : Mem.loadInt E.s0.dmem (E.A + 64) 8 = some (E.wp.toNat : Int)
  f_level : Mem.loadInt E.s0.dmem (E.A + 72) 4 = some (E.P.level % 2 ^ 32)
  f_m : Mem.loadInt E.s0.dmem (E.A + 76) 4 = some (E.P.m : Int)
  f_n : Mem.loadInt E.s0.dmem (E.A + 80) 4 = some (E.P.n : Int)
  f_wlo : Mem.loadInt E.s0.dmem (E.A + 84) 4 = some (E.P.wlo : Int)
  f_wn : Mem.loadInt E.s0.dmem (E.A + 88) 4 = some (E.P.wn : Int)
  f_lc : Mem.loadInt E.s0.dmem (E.A + 104) 8 = some (lc : Int)
  gw : ∀ k < E.P.m * E.P.n, Mem.loadInt E.s0.dmem (E.g + BitVec.ofNat 64 (8 * k)) 8 =
    some ((E.P.g k).toNat : Int)
  ww : ∀ k < E.P.m, Mem.loadInt E.s0.dmem (E.ws + BitVec.ofNat 64 (8 * k)) 8 =
    some ((E.P.ws k).toNat : Int)

theorem inside_add (b : BitVec 64) (L o j : Nat) (hj : o + j < L) (hL : L < 2 ^ 64) :
    Inside b L (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  simp only [Inside]
  rw [show b + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b = BitVec.ofNat 64 (o + j) by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

section
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) {s : St} {m : DataMem}
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := by have := h.n_le; have := h.m_lt; omega
theorem Ctx.Ok.m_lt' : E.P.m < 2 ^ 25 := by have := h.m_lt; omega

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 92) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w :=
  h.load_fixed hm _ _ fun j hj => .inl (inside_add _ _ _ _ (by omega) (by decide))

theorem Ctx.Ok.load_g (hm : E.Img s m) (k : Nat) (hk : k < E.P.m * E.P.n) :
    Mem.loadInt m (E.g + BitVec.ofNat 64 (8 * k)) 8 = some ((E.P.g k).toNat : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_))), h.gw k hk]
  · rw [Nat.mul_assoc]; have : k + 1 ≤ E.P.m * E.P.n := hk; omega
  · have := h.n_lt; have := h.m_lt'
    calc 8 * E.P.m * E.P.n ≤ 8 * 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ < 2 ^ 64 := by decide

theorem Ctx.Ok.load_ws (hm : E.Img s m) (k : Nat) (hk : k < E.P.m) :
    Mem.loadInt m (E.ws + BitVec.ofNat 64 (8 * k)) 8 = some ((E.P.ws k).toNat : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_)))), h.ww k hk]
  · omega
  · have := h.m_lt'; omega

theorem Ctx.Ok.load_ret (hm : E.Img s m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inr (.inr (.inr ?_)))
  have := inside_add E.s0.regs.rsp.toBitVec 8 0 j (by omega) (by decide)
  simpa using this

/-! ## Loads and stores in the written regions -/

theorem Ctx.Ok.load_int (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = ib f) (i : Nat) (hi : 4 * i + 4 ≤ (E.regions s)[k].2.1) :
    Mem.loadInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (4 * i)) 4 = some (f i % 2 ^ 32) := by
  have hL : (E.regions s)[k].2.1 < 2 ^ 64 := by
    have := h.n_lt; have := h.m_lt'
    have hl : (E.regions s).length = 9 := rfl
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega
  rw [load_region hm (h.apart s) hk hi hL, hf, ofBytes_ib]

theorem Ctx.Ok.load_word (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) :
    Mem.loadInt m (E.active + BitVec.ofNat 64 (8 * i)) 8 = some ((s.active i).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 4) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; have := h.m_lt'; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, ofBytes_wb]

theorem Ctx.Ok.store_int (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = ib f) (i : Nat) (hi : 4 * i + 4 ≤ (E.regions s)[k].2.1) (x : Int)
    (s' : St) (hs' : E.regions s' = (E.regions s).set k ((E.regions s)[k].1, (E.regions s)[k].2.1,
      ib (upd f i x))) :
    E.Img s' (Mem.storeInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have hL : (E.regions s)[k].2.1 < 2 ^ 64 := by
    have := h.n_lt; have := h.m_lt'
    have hl : (E.regions s).length = 9 := rfl
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega
  have := holds_store hm (h.apart s) hk hi hL (BitVec.ofInt 32 x).toInt
  rw [hf, ib_store] at this
  unfold Ctx.Img
  rw [hs']
  exact this

end

end NautyVerified.Hybrid.CellsAsm
