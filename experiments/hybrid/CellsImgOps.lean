import CellsState

/-!
# More operations on `Ctx.Img`

Word stores into `active`, the scalar fields `*numcells`, `hint` and `maxpos`,
and changing the model state without changing its regions.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

theorem Ctx.img_congr {E : Ctx} {s s' : St} {m : DataMem} (h : E.regions s = E.regions s')
    (hm : E.Img s m) : E.Img s' m := by
  unfold Ctx.Img at *; rw [← h]; exact hm

theorem ncf_upd (s : St) (x : Int) : ncf { s with numcells := x } = upd (ncf s) 0 x := by
  funext i; simp only [ncf, upd]; split <;> rfl

theorem hmf_hint (s : St) (x : Int) : hmf { s with hint := x } = upd (hmf s) 0 x := by
  funext i; simp only [hmf, upd]; split <;> simp_all

theorem hmf_maxpos (s : St) (x : Int) : hmf { s with maxpos := x } = upd (hmf s) 1 x := by
  funext i; simp only [hmf, upd]; split <;> simp_all

section
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) {s : St} {m : DataMem}
include h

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

end NautyVerified.Hybrid.CellsAsm
