import CellsStep
import NautyVerified.Proofs.RefineTrivial.Model

/-!
# The native image of the `refine_trivial` model state

`Ctx` fixes the struct address, the region bases, the read-only model inputs and the
native entry state. `Ctx.Img E s m` says that native memory `m` holds the model contents
`s` in the six written regions (`lab`, `ptn`, `*numcells`, `count`, `active` and the
struct's `hint`) and the entry memory elsewhere. As `CellsState`, on `CellsMem` views.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial
open NautyVerified.RefineCells (upd)

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  g : BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  nc : BitVec 64
  count : BitVec 64
  active : BitVec 64
  P : Par
  s0 : MachineData

/-- `*numcells` as a one-element array. -/
def ncf (s : St) (i : Nat) : Int := if i = 0 then s.numcells else 0
/-- `hint` as a one-element array. -/
def hf (s : St) (i : Nat) : Int := if i = 0 then s.hint else 0

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.lab, 4 * E.P.n, ib s.lab), (E.ptn, 4 * E.P.n, ib s.ptn), (E.nc, 4, ib (ncf s)),
   (E.count, 4 * E.P.n, ib s.count), (E.active, 8 * E.P.m, wb s.active), (E.A + 72, 4, ib (hf s))]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct fields it loads (`0..47` and
    `56..71`; the `bucket` pointer at `48` is not loaded), `longcode`, the graph and the
    return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  (Inside E.A 48 a ∨ Inside (E.A + 56) 16 a) ∨ Inside (E.A + 80) 8 a ∨ Inside E.g (8 * E.P.m * E.P.n) a ∨
    Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) (lc : Nat) : Prop where
  n_pos : 0 < E.P.n
  n_le : E.P.n ≤ 64 * E.P.m
  m_lt : 64 * E.P.m < 2 ^ 31
  split1 : E.P.split1 < E.P.n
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
  f_level : Mem.loadInt E.s0.dmem (E.A + 56) 4 = some (E.P.level % 2 ^ 32)
  f_m : Mem.loadInt E.s0.dmem (E.A + 60) 4 = some (E.P.m : Int)
  f_n : Mem.loadInt E.s0.dmem (E.A + 64) 4 = some (E.P.n : Int)
  f_split1 : Mem.loadInt E.s0.dmem (E.A + 68) 4 = some (E.P.split1 : Int)
  f_lc : Mem.loadInt E.s0.dmem (E.A + 80) 8 = some (lc : Int)
  gw : ∀ k < E.P.m * E.P.n, Mem.loadInt E.s0.dmem (E.g + BitVec.ofNat 64 (8 * k)) 8 =
    some ((E.P.g k).toNat : Int)

section
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) {s : St} {m : DataMem}
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := by have := h.n_le; have := h.m_lt; omega
theorem Ctx.Ok.m_lt' : E.P.m < 2 ^ 25 := by have := h.m_lt; omega

theorem Ctx.Ok.regions_len (k : Nat) (hk : k < (E.regions s).length) : (E.regions s)[k].2.1 < 2 ^ 64 := by
  have := h.n_lt; have := h.m_lt'
  have hl : (E.regions s).length = 6 := rfl
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 48 ∨ 56 ≤ o ∧ o + w ≤ 72) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w := by
  apply h.load_fixed hm
  intro j hj
  rcases hw with hw | hw
  · exact .inl (.inl (inside_add _ _ _ _ (by omega) (by decide)))
  · refine .inl (.inr ?_)
    have e : E.A + BitVec.ofNat 64 o = E.A + 56 + BitVec.ofNat 64 (o - 56) := by
      rw [BitVec.add_assoc]; congr 1
      rw [show o = 56 + (o - 56) by omega, BitVec.ofNat_add]
      simp
    rw [e]
    exact inside_add _ _ _ _ (by omega) (by decide)

theorem Ctx.Ok.load_lc (hm : E.Img s m) :
    Mem.loadInt m (E.A + 80#64) 8 = Mem.loadInt E.s0.dmem (E.A + 80#64) 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inl ?_)
  have := inside_add (E.A + 80) 8 0 j (by omega) (by decide)
  simpa using this

theorem Ctx.Ok.load_g (hm : E.Img s m) (k : Nat) (hk : k < E.P.m * E.P.n) :
    Mem.loadInt m (E.g + BitVec.ofNat 64 (8 * k)) 8 = some ((E.P.g k).toNat : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add _ _ _ _ ?_ ?_))), h.gw k hk]
  · rw [Nat.mul_assoc]; have : k + 1 ≤ E.P.m * E.P.n := hk; omega
  · have := h.n_lt; have := h.m_lt'
    calc 8 * E.P.m * E.P.n ≤ 8 * 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ < 2 ^ 64 := by decide

theorem Ctx.Ok.load_ret (hm : E.Img s m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inr (.inr ?_))
  have := inside_add E.s0.regs.rsp.toBitVec 8 0 j (by omega) (by decide)
  simpa using this

/-! ## Loads and stores in the written regions -/

theorem Ctx.Ok.load_int (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = ib f) (i : Nat) (hi : 4 * i + 4 ≤ (E.regions s)[k].2.1) :
    Mem.loadInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (4 * i)) 4 = some (f i % 2 ^ 32) := by
  rw [load_region hm (h.apart s) hk hi (h.regions_len k hk), hf, ofBytes_ib]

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
  have := holds_store hm (h.apart s) hk hi (h.regions_len k hk) (BitVec.ofInt 32 x).toInt
  rw [hf, ib_store] at this
  unfold Ctx.Img
  rw [hs']
  exact this

theorem Ctx.Ok.store_word (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) (x : BitVec 64) (s' : St)
    (hs' : E.regions s' = (E.regions s).set 4 (E.active, 8 * E.P.m, wb (upd s.active i x))) :
    E.Img s' (Mem.storeInt m (E.active + BitVec.ofNat 64 (8 * i)) 8 x.toInt) := by
  have := holds_store hm (h.apart s) (k := 4) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; have := h.m_lt'; omega) x.toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [wb_store] at this
  unfold Ctx.Img
  rw [hs']
  simpa only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] using this

end

theorem Ctx.img_congr {E : Ctx} {s s' : St} {m : DataMem} (h : E.regions s = E.regions s')
    (hm : E.Img s m) : E.Img s' m := by
  unfold Ctx.Img at *; rw [← h]; exact hm

theorem ncf_upd (s : St) (x : Int) : ncf { s with numcells := x } = upd (ncf s) 0 x := by
  funext i; simp only [ncf, upd]; split <;> rfl

theorem hf_upd (s : St) (x : Int) : hf { s with hint := x } = upd (hf s) 0 x := by
  funext i; simp only [hf, upd]; split <;> rfl

end NautyVerified.Hybrid.TrivAsm
