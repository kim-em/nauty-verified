import CellsStep
import NautyVerified.Proofs.BestcellCore.Model

/-!
# The native image of the `bestcell_core` model state

`Ctx` fixes the struct address, the region bases, the read-only model inputs and the native
entry state. `Ctx.Img E s m` says that native memory `m` holds the model contents `s` in the
three written regions (`workperm`, `workset`, `bucket`) and the entry memory elsewhere. The
read-only inputs (the struct's fields `0..59`, the graph, `lab`, `ptn`) and the return-address
slot are `Ctx.Fixed`: no written region meets them, so they read as at entry (`Ctx.Ok`).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd)

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  g : BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  wp : BitVec 64
  ws : BitVec 64
  bk : BitVec 64
  P : Par
  s0 : MachineData

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.wp, 4 * E.P.n, ib s.workperm), (E.ws, 8 * E.P.m, wb s.workset), (E.bk, 4 * E.P.n, ib s.bucket)]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct fields (`0..59`), the graph,
    `lab`, `ptn` and the return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  Inside E.A 60 a ∨ Inside E.g (8 * E.P.m * E.P.n) a ∨ Inside E.lab (4 * E.P.n) a ∨
    Inside E.ptn (4 * E.P.n) a ∨ Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) : Prop where
  n_pos : 0 < E.P.n
  n_le : E.P.n ≤ 64 * E.P.m
  m_lt : 64 * E.P.m < 2 ^ 31
  level : -2 ^ 31 ≤ E.P.level ∧ E.P.level < 2 ^ 31
  apart : ∀ s, (E.regions s).Pairwise Apart
  out : ∀ a, E.Fixed a → ∀ s, ∀ r ∈ E.regions s, ¬ Inside r.1 r.2.1 a
  p_g : Mem.loadInt E.s0.dmem E.A 8 = some (E.g.toNat : Int)
  p_lab : Mem.loadInt E.s0.dmem (E.A + 8) 8 = some (E.lab.toNat : Int)
  p_ptn : Mem.loadInt E.s0.dmem (E.A + 16) 8 = some (E.ptn.toNat : Int)
  p_wp : Mem.loadInt E.s0.dmem (E.A + 24) 8 = some (E.wp.toNat : Int)
  p_ws : Mem.loadInt E.s0.dmem (E.A + 32) 8 = some (E.ws.toNat : Int)
  p_bk : Mem.loadInt E.s0.dmem (E.A + 40) 8 = some (E.bk.toNat : Int)
  f_level : Mem.loadInt E.s0.dmem (E.A + 48) 4 = some (E.P.level % 2 ^ 32)
  f_m : Mem.loadInt E.s0.dmem (E.A + 52) 4 = some (E.P.m : Int)
  f_n : Mem.loadInt E.s0.dmem (E.A + 56) 4 = some (E.P.n : Int)
  gw : ∀ k < E.P.m * E.P.n, Mem.loadInt E.s0.dmem (E.g + BitVec.ofNat 64 (8 * k)) 8 =
    some ((E.P.g k).toNat : Int)
  lw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.lab k % 2 ^ 32)
  pw : ∀ k < E.P.n, Mem.loadInt E.s0.dmem (E.ptn + BitVec.ofNat 64 (4 * k)) 4 = some (E.P.ptn k % 2 ^ 32)
  ptn_rng : ∀ k < E.P.n, -2 ^ 31 ≤ E.P.ptn k ∧ E.P.ptn k < 2 ^ 31

theorem toNat_ofInt32' (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

theorem inside_add' (b : BitVec 64) (L o j : Nat) (hj : o + j < L) (hL : L < 2 ^ 64) :
    Inside b L (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  simp only [Inside]
  rw [show b + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b = BitVec.ofNat 64 (o + j) by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

section
variable {E : Ctx} (h : E.Ok) {s : St} {m : DataMem}
include h

theorem Ctx.Ok.n_lt : E.P.n < 2 ^ 31 := by have := h.n_le; have := h.m_lt; omega
theorem Ctx.Ok.m_lt' : E.P.m < 2 ^ 25 := by have := h.m_lt; omega
theorem Ctx.Ok.m_pos : 0 < E.P.m := by have := h.n_le; have := h.n_pos; omega

theorem Ctx.Ok.mn_lt : 8 * E.P.m * E.P.n < 2 ^ 64 := by
  have := h.n_lt; have := h.m_lt'
  calc 8 * E.P.m * E.P.n ≤ 8 * 2 ^ 25 * 2 ^ 31 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ < 2 ^ 64 := by decide

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 60) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w :=
  h.load_fixed hm _ _ fun j hj => .inl (inside_add' _ _ _ _ (by omega) (by decide))

theorem Ctx.Ok.load_struct0 (hm : E.Img s m) : Mem.loadInt m E.A 8 = Mem.loadInt E.s0.dmem E.A 8 := by
  have := h.load_struct hm 0 8 (by omega)
  simpa using this

theorem Ctx.Ok.load_g (hm : E.Img s m) (k : Nat) (hk : k < E.P.m * E.P.n) :
    Mem.loadInt m (E.g + BitVec.ofNat 64 (8 * k)) 8 = some ((E.P.g k).toNat : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inl (inside_add' _ _ _ _ ?_ h.mn_lt)), h.gw k hk]
  rw [Nat.mul_assoc]; have : k + 1 ≤ E.P.m * E.P.n := hk; omega

theorem Ctx.Ok.load_lab (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.lab + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.lab k)).toNat : Int) := by
  rw [toNat_ofInt32', h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_))), h.lw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_ptn (hm : E.Img s m) (k : Nat) (hk : k < E.P.n) :
    Mem.loadInt m (E.ptn + BitVec.ofNat 64 (4 * k)) 4 = some ((BitVec.ofInt 32 (E.P.ptn k)).toNat : Int) := by
  rw [toNat_ofInt32', h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inl (inside_add' _ _ _ _ ?_ ?_)))),
    h.pw k hk]
  · omega
  · have := h.n_lt; omega

theorem Ctx.Ok.load_ret (hm : E.Img s m) :
    Mem.loadInt m E.s0.regs.rsp.toBitVec 8 = Mem.loadInt E.s0.dmem E.s0.regs.rsp.toBitVec 8 := by
  apply h.load_fixed hm
  intro j hj
  refine .inr (.inr (.inr (.inr ?_)))
  have := inside_add' E.s0.regs.rsp.toBitVec 8 0 j (by omega) (by decide)
  simpa using this

/-! ## Loads and stores in the written regions -/

theorem Ctx.Ok.regions_len (k : Nat) (hk : k < (E.regions s).length) : (E.regions s)[k].2.1 < 2 ^ 64 := by
  have := h.n_lt; have := h.m_lt'
  have hl : (E.regions s).length = 3 := rfl
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega

theorem Ctx.Ok.load_wp (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.wp + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.workperm i)).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [this, ofBytes_ib, toNat_ofInt32']

theorem Ctx.Ok.load_bk (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.bk + BitVec.ofNat 64 (4 * i)) 4 = some ((BitVec.ofInt 32 (s.bucket i)).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 2) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 2 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, ofBytes_ib, toNat_ofInt32']

theorem Ctx.Ok.load_ws (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) :
    Mem.loadInt m (E.ws + BitVec.ofNat 64 (8 * i)) 8 = some ((s.workset i).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
    (by simp [Ctx.regions]; omega) (h.regions_len 1 (by simp [Ctx.regions]))
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, ofBytes_wb]

theorem Ctx.Ok.store_wp (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with workperm := upd s.workperm i x }
      (Mem.storeInt m (E.wp + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 0) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 0 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.store_bk (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with bucket := upd s.bucket i x }
      (Mem.storeInt m (E.bk + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) (k := 2) (by simp [Ctx.regions]) (o := 4 * i) (n := 4)
    (by simp [Ctx.regions]; omega) (h.regions_len 2 (by simp [Ctx.regions])) (BitVec.ofInt 32 x).toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [ib_store] at this
  exact this

theorem Ctx.Ok.store_ws (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) (x : BitVec 64) :
    E.Img { s with workset := upd s.workset i x }
      (Mem.storeInt m (E.ws + BitVec.ofNat 64 (8 * i)) 8 x.toInt) := by
  have := holds_store hm (h.apart s) (k := 1) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
    (by simp [Ctx.regions]; omega) (h.regions_len 1 (by simp [Ctx.regions])) x.toInt
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [wb_store] at this
  exact this

theorem Ctx.Ok.mapped_wp (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.wp + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_wp hm i hi]; rfl
theorem Ctx.Ok.mapped_bk (hm : E.Img s m) (i : Nat) (hi : i < E.P.n) :
    (Mem.loadInt m (E.bk + BitVec.ofNat 64 (4 * i)) 4).isSome := by rw [h.load_bk hm i hi]; rfl
theorem Ctx.Ok.mapped_ws (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) :
    (Mem.loadInt m (E.ws + BitVec.ofNat 64 (8 * i)) 8).isSome := by rw [h.load_ws hm i hi]; rfl

end

theorem Ctx.img_congr {E : Ctx} {s s' : St} {m : DataMem} (h : E.regions s = E.regions s')
    (hm : E.Img s m) : E.Img s' m := by
  unfold Ctx.Img at *; rw [← h]; exact hm

end NautyVerified.Hybrid.BcAsm
