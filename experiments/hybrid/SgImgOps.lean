import SgState

/-!
# Loads and stores of the struct's written tail and of the marks

The struct's `numcells`, `mv1`, `mv2` and `stk` form the tenth written region (`tailf`);
these lemmas read and write them, and the halfword marks `vm1`, `vm2`, at their addresses.
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

theorem tailf_numcells (s : St) (x : Int) :
    tailf { s with numcells := x } = RefineCells.upd (tailf s) 0 x := by
  funext i; simp only [tailf, RefineCells.upd]; by_cases h : i = 0 <;> simp [h]

theorem tailf_mv1 (s : St) (x : Int) : tailf { s with mv1 := x } = RefineCells.upd (tailf s) 1 x := by
  funext i; simp only [tailf, RefineCells.upd]; by_cases h : i = 0 <;> by_cases h1 : i = 1 <;> simp [h, h1] <;> omega

theorem tailf_mv2 (s : St) (x : Int) : tailf { s with mv2 := x } = RefineCells.upd (tailf s) 2 x := by
  funext i; simp only [tailf, RefineCells.upd]
  by_cases h : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h, h1, h2] <;> omega

theorem tailf_stk (s : St) (j : Nat) (hj : j < 80) (x : Int) :
    tailf { s with stk := upd s.stk j x } = RefineCells.upd (tailf s) (j + 3) x := by
  funext i; simp only [tailf, RefineCells.upd, upd]
  by_cases h : i = 0 <;> by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> simp [h, h1, h2] <;>
    by_cases h3 : i = j + 3 <;> by_cases h4 : i < 83 <;> simp [h3, h4] <;> omega

theorem addr_tail (A : BitVec 64) (k : Nat) :
    A + 148 + BitVec.ofNat 64 (4 * k) = A + BitVec.ofNat 64 (148 + 4 * k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl

section
variable {E : Ctx} (h : E.Ok) {s : St} {m : DataMem}
include h

theorem Ctx.Ok.load_tail (hm : E.Img s m) (k : Nat) (hk : k < 83) :
    Mem.loadInt m (E.A + BitVec.ofNat 64 (148 + 4 * k)) 4 = some (tailf s k % 2 ^ 32) := by
  have := h.load_int hm 9 (by simp [Ctx.regions]) (tailf s) rfl k (by simp [Ctx.regions]; omega)
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rwa [addr_tail] at this

theorem Ctx.Ok.store_tail (hm : E.Img s m) (k : Nat) (hk : k < 83) (x : Int) (s' : St)
    (hs' : E.regions s' = (E.regions s).set 9 (E.A + 148, 12 + 4 * 80 + 8 * 64, ib (RefineCells.upd (tailf s) k x))) :
    E.Img s' (Mem.storeInt m (E.A + BitVec.ofNat 64 (148 + 4 * k)) 4 (BitVec.ofInt 32 x).toInt) := by
  have := h.store_int hm 9 (by simp [Ctx.regions]) (tailf s) rfl k (by simp [Ctx.regions]; omega) x s' hs'
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rwa [addr_tail] at this

theorem Ctx.Ok.store_mv1 (hm : E.Img s m) (x : Int) :
    E.Img { s with mv1 := x } (Mem.storeInt m (E.A + BitVec.ofNat 64 152) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_tail hm 1 (by decide) x _ (by simp only [Ctx.regions, List.set_cons_succ, List.set_cons_zero]; rw [tailf_mv1])

theorem Ctx.Ok.store_mv2 (hm : E.Img s m) (x : Int) :
    E.Img { s with mv2 := x } (Mem.storeInt m (E.A + BitVec.ofNat 64 156) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_tail hm 2 (by decide) x _ (by simp only [Ctx.regions, List.set_cons_succ, List.set_cons_zero]; rw [tailf_mv2])

theorem Ctx.Ok.store_numcells (hm : E.Img s m) (x : Int) :
    E.Img { s with numcells := x } (Mem.storeInt m (E.A + BitVec.ofNat 64 148) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_tail hm 0 (by decide) x _
    (by simp only [Ctx.regions, List.set_cons_succ, List.set_cons_zero]; rw [tailf_numcells])

theorem Ctx.Ok.store_stk (hm : E.Img s m) (j : Nat) (hj : j < 80) (x : Int) :
    E.Img { s with stk := upd s.stk j x }
      (Mem.storeInt m (E.A + BitVec.ofNat 64 (148 + 4 * (j + 3))) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_tail hm (j + 3) (by omega) x _
    (by simp only [Ctx.regions, List.set_cons_succ, List.set_cons_zero]; rw [tailf_stk _ _ hj])

theorem Ctx.Ok.load_vm1 (hm : E.Img s m) (i : Nat) (hi : i < E.P.vm1sz) :
    Mem.loadInt m (E.vm1 + BitVec.ofNat 64 (2 * i)) 2 = some (s.vm1 i % 2 ^ 16) :=
  h.load_half hm 7 (by simp [Ctx.regions]) s.vm1 rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.load_vm2 (hm : E.Img s m) (i : Nat) (hi : i < E.P.vm2sz) :
    Mem.loadInt m (E.vm2 + BitVec.ofNat 64 (2 * i)) 2 = some (s.vm2 i % 2 ^ 16) :=
  h.load_half hm 8 (by simp [Ctx.regions]) s.vm2 rfl i (by simp [Ctx.regions]; omega)

theorem Ctx.Ok.store_vm1 (hm : E.Img s m) (i : Nat) (hi : i < E.P.vm1sz) (x : Int) :
    E.Img { s with vm1 := upd s.vm1 i x }
      (Mem.storeInt m (E.vm1 + BitVec.ofNat 64 (2 * i)) 2 (BitVec.ofInt 16 x).toInt) :=
  h.store_half hm 7 (by simp [Ctx.regions]) s.vm1 rfl i (by simp [Ctx.regions]; omega) x _ rfl

theorem Ctx.Ok.store_vm2 (hm : E.Img s m) (i : Nat) (hi : i < E.P.vm2sz) (x : Int) :
    E.Img { s with vm2 := upd s.vm2 i x }
      (Mem.storeInt m (E.vm2 + BitVec.ofNat 64 (2 * i)) 2 (BitVec.ofInt 16 x).toInt) :=
  h.store_half hm 8 (by simp [Ctx.regions]) s.vm2 rfl i (by simp [Ctx.regions]; omega) x _ rfl

end

end NautyVerified.Hybrid.SgAsm
