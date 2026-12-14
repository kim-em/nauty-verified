import SgBytes
import CellsFlags
import Kraken.Tactics
import Kraken.X64.OmniSemantics

/-!
# The native image of `refine_sg_pure`'s model state

`Ctx` fixes the struct address, the region bases, the read-only model inputs and the
native entry state. `Ctx.Img E s m` says that native memory `m` holds the model contents
`s` in the ten written regions (`lab`, `ptn`, `active`, `cst`, `act`, `hits`, `hcl`,
`vm1`, `vm2` and the struct's tail `numcells`, `mv1`, `mv2`, `stk`, `bm`) and the entry memory
elsewhere.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

structure Ctx where
  A : BitVec 64
  lab : BitVec 64
  ptn : BitVec 64
  active : BitVec 64
  v : BitVec 64
  d : BitVec 64
  e : BitVec 64
  cst : BitVec 64
  act : BitVec 64
  hits : BitVec 64
  hcl : BitVec 64
  vm1 : BitVec 64
  vm2 : BitVec 64
  /-- the `init` field -/
  init : BitVec 32
  P : Par
  s0 : MachineData

/-- The struct's tail `numcells, mv1, mv2, stk[80], bm[64]` as one `int` array: `bm`, the
    bitmap sort's scratch (`int`s 83 to 210), is zero at the phase boundaries. -/
def tailf (s : St) (i : Nat) : Int :=
  if i = 0 then s.numcells else if i = 1 then s.mv1 else if i = 2 then s.mv2 else
    if i < 83 then s.stk (i - 3) else 0

def Ctx.regions (E : Ctx) (s : St) : List Region :=
  [(E.lab, 4 * E.P.n, ib s.lab), (E.ptn, 4 * E.P.n, ib s.ptn), (E.active, 8 * E.P.m, wb s.active),
   (E.cst, 4 * E.P.n, ib s.cst), (E.act, 4 * E.P.n, ib s.act), (E.hits, 4 * E.P.n, ib s.hits),
   (E.hcl, 4 * E.P.n, ib s.hcl), (E.vm1, 2 * E.P.vm1sz, hb s.vm1), (E.vm2, 2 * E.P.vm2sz, hb s.vm2),
   (E.A + 148, 12 + 4 * 80 + 8 * 64, ib (tailf s))]

def Ctx.Img (E : Ctx) (s : St) (m : DataMem) : Prop := Holds m (view (E.regions s) (E.s0.dmem[·]?))

/-- Addresses the routine reads but never writes: the struct's fields, the graph and the
    return address slot. -/
def Ctx.Fixed (E : Ctx) (a : BitVec 64) : Prop :=
  Inside E.A 148 a ∨ Inside E.v (8 * E.P.n) a ∨ Inside E.d (4 * E.P.n) a ∨ Inside E.e (4 * E.P.elen) a ∨
    Inside E.s0.regs.rsp.toBitVec 8 a

structure Ctx.Ok (E : Ctx) : Prop where
  n_pos : 0 < E.P.n
  n_le : E.P.n ≤ 64 * E.P.m
  m_lt : 64 * E.P.m < 2 ^ 31
  vm1_le : E.P.n ≤ E.P.vm1sz
  vm2_le : E.P.n ≤ E.P.vm2sz
  vm1_lt : 2 * E.P.vm1sz < 2 ^ 64
  vm2_lt : 2 * E.P.vm2sz < 2 ^ 64
  elen_lt : 4 * E.P.elen < 2 ^ 64
  level : -2 ^ 31 ≤ E.P.level ∧ E.P.level < 2 ^ 31
  init : E.P.init = decide (E.init ≠ 0)
  apart : ∀ s, (E.regions s).Pairwise Apart
  out : ∀ a, E.Fixed a → ∀ s, ∀ r ∈ E.regions s, ¬ Inside r.1 r.2.1 a
  p_lab : Mem.loadInt E.s0.dmem (E.A + 0) 8 = some (E.lab.toNat : Int)
  p_ptn : Mem.loadInt E.s0.dmem (E.A + 8) 8 = some (E.ptn.toNat : Int)
  p_active : Mem.loadInt E.s0.dmem (E.A + 16) 8 = some (E.active.toNat : Int)
  p_v : Mem.loadInt E.s0.dmem (E.A + 24) 8 = some (E.v.toNat : Int)
  p_d : Mem.loadInt E.s0.dmem (E.A + 32) 8 = some (E.d.toNat : Int)
  p_e : Mem.loadInt E.s0.dmem (E.A + 40) 8 = some (E.e.toNat : Int)
  p_cst : Mem.loadInt E.s0.dmem (E.A + 48) 8 = some (E.cst.toNat : Int)
  p_act : Mem.loadInt E.s0.dmem (E.A + 56) 8 = some (E.act.toNat : Int)
  p_hits : Mem.loadInt E.s0.dmem (E.A + 64) 8 = some (E.hits.toNat : Int)
  p_hcl : Mem.loadInt E.s0.dmem (E.A + 72) 8 = some (E.hcl.toNat : Int)
  p_vm1 : Mem.loadInt E.s0.dmem (E.A + 80) 8 = some (E.vm1.toNat : Int)
  p_vm2 : Mem.loadInt E.s0.dmem (E.A + 88) 8 = some (E.vm2.toNat : Int)
  f_vm1sz : Mem.loadInt E.s0.dmem (E.A + 96) 8 = some (E.P.vm1sz : Int)
  f_vm2sz : Mem.loadInt E.s0.dmem (E.A + 104) 8 = some (E.P.vm2sz : Int)
  f_level : Mem.loadInt E.s0.dmem (E.A + 128) 4 = some (E.P.level % 2 ^ 32)
  f_n : Mem.loadInt E.s0.dmem (E.A + 132) 4 = some (E.P.n : Int)
  f_init : Mem.loadInt E.s0.dmem (E.A + 144) 4 = some (E.init.toNat : Int)
  vw : ∀ x < E.P.n, Mem.loadInt E.s0.dmem (E.v + BitVec.ofNat 64 (8 * x)) 8 = some (E.P.v x : Int)
  dw : ∀ x < E.P.n, Mem.loadInt E.s0.dmem (E.d + BitVec.ofNat 64 (4 * x)) 4 = some (E.P.d x % 2 ^ 32)
  ew : ∀ p < E.P.elen, Mem.loadInt E.s0.dmem (E.e + BitVec.ofNat 64 (4 * p)) 4 = some (E.P.e p % 2 ^ 32)
  /-- The degrees are `int`s (`P.d` is decoded from bytes). -/
  dI : ∀ x, -2 ^ 31 ≤ E.P.d x ∧ E.P.d x < 2 ^ 31
  /-- The edges are `int`s and the row starts `size_t`s (decoded from bytes). -/
  eI : ∀ p, -2 ^ 31 ≤ E.P.e p ∧ E.P.e p < 2 ^ 31
  vI : ∀ x, E.P.v x < 2 ^ 64

theorem inside_add (b : BitVec 64) (L o j : Nat) (hj : o + j < L) (hL : L < 2 ^ 64) :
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

/-- Every written region is shorter than `2 ^ 64`. -/
theorem Ctx.Ok.len_lt (k : Nat) (hk : k < (E.regions s).length) : (E.regions s)[k].2.1 < 2 ^ 64 := by
  have := h.n_lt; have := h.m_lt'; have := h.vm1_lt; have := h.vm2_lt
  have hl : (E.regions s).length = 10 := rfl
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.regions] <;> omega

/-- A load among the fixed addresses reads the entry memory. -/
theorem Ctx.Ok.load_fixed (hm : E.Img s m) (a : BitVec 64) (w : Nat)
    (hf : ∀ j < w, E.Fixed (a + BitVec.ofNat 64 j)) :
    Mem.loadInt m a w = Mem.loadInt E.s0.dmem a w :=
  load_outside hm fun j hj => h.out _ (hf j hj) s

theorem Ctx.Ok.load_struct (hm : E.Img s m) (o w : Nat) (hw : o + w ≤ 148) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 o) w = Mem.loadInt E.s0.dmem (E.A + BitVec.ofNat 64 o) w :=
  h.load_fixed hm _ _ fun j hj => .inl (inside_add _ _ _ _ (by omega) (by decide))

theorem Ctx.Ok.load_v (hm : E.Img s m) (x : Nat) (hx : x < E.P.n) :
    Mem.loadInt m (E.v + BitVec.ofNat 64 (8 * x)) 8 = some (E.P.v x : Int) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inl (inside_add _ _ _ _ (by omega) (by have := h.n_lt; omega))),
    h.vw x hx]

theorem Ctx.Ok.load_d (hm : E.Img s m) (x : Nat) (hx : x < E.P.n) :
    Mem.loadInt m (E.d + BitVec.ofNat 64 (4 * x)) 4 = some (E.P.d x % 2 ^ 32) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inr (.inl (inside_add _ _ _ _ (by omega) (by have := h.n_lt; omega)))),
    h.dw x hx]

theorem Ctx.Ok.load_e (hm : E.Img s m) (p : Nat) (hp : p < E.P.elen) :
    Mem.loadInt m (E.e + BitVec.ofNat 64 (4 * p)) 4 = some (E.P.e p % 2 ^ 32) := by
  rw [h.load_fixed hm _ _ fun j hj => .inr (.inr (.inr (.inl (inside_add _ _ _ _ (by omega)
    (by have := h.elen_lt; omega))))), h.ew p hp]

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
  rw [load_region hm (h.apart s) hk hi (h.len_lt k hk), hf, ofBytes_ib]

theorem Ctx.Ok.load_half (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = hb f) (i : Nat) (hi : 2 * i + 2 ≤ (E.regions s)[k].2.1) :
    Mem.loadInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (2 * i)) 2 = some (f i % 2 ^ 16) := by
  rw [load_region hm (h.apart s) hk hi (h.len_lt k hk), hf, ofBytes_hb]

theorem Ctx.Ok.load_word (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) :
    Mem.loadInt m (E.active + BitVec.ofNat 64 (8 * i)) 8 = some ((s.active i).toNat : Int) := by
  have := load_region hm (h.apart s) (k := 2) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
    (by simp [Ctx.regions]; omega) (by simp [Ctx.regions]; have := h.m_lt'; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [this, ofBytes_wb]

theorem Ctx.Ok.store_int (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = ib f) (i : Nat) (hi : 4 * i + 4 ≤ (E.regions s)[k].2.1) (x : Int)
    (s' : St) (hs' : E.regions s' = (E.regions s).set k ((E.regions s)[k].1, (E.regions s)[k].2.1,
      ib (RefineCells.upd f i x))) :
    E.Img s' (Mem.storeInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := holds_store hm (h.apart s) hk hi (h.len_lt k hk) (BitVec.ofInt 32 x).toInt
  rw [hf, ib_store] at this
  unfold Ctx.Img
  rw [hs']
  exact this

theorem Ctx.Ok.store_half (hm : E.Img s m) (k : Nat) (hk : k < (E.regions s).length) (f : Nat → Int)
    (hf : (E.regions s)[k].2.2 = hb f) (i : Nat) (hi : 2 * i + 2 ≤ (E.regions s)[k].2.1) (x : Int)
    (s' : St) (hs' : E.regions s' = (E.regions s).set k ((E.regions s)[k].1, (E.regions s)[k].2.1,
      hb (RefineCells.upd f i x))) :
    E.Img s' (Mem.storeInt m ((E.regions s)[k].1 + BitVec.ofNat 64 (2 * i)) 2 (BitVec.ofInt 16 x).toInt) := by
  have := holds_store hm (h.apart s) hk hi (h.len_lt k hk) (BitVec.ofInt 16 x).toInt
  rw [hf, hb_store] at this
  unfold Ctx.Img
  rw [hs']
  exact this

theorem Ctx.Ok.store_word (hm : E.Img s m) (i : Nat) (hi : i < E.P.m) (x : BitVec 64) (s' : St)
    (hs' : E.regions s' = (E.regions s).set 2 (E.active, 8 * E.P.m, wb (RefineCells.upd s.active i x))) :
    E.Img s' (Mem.storeInt m (E.active + BitVec.ofNat 64 (8 * i)) 8 x.toInt) := by
  have := holds_store hm (h.apart s) (k := 2) (by simp [Ctx.regions]) (o := 8 * i) (n := 8)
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

end NautyVerified.Hybrid.SgAsm
