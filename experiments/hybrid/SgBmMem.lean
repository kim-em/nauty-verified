import SgState

/-!
# The image during `.Lbm`: the struct's `bm` as words

At the phase boundaries `Ctx.Img` holds the struct's tail (region 9) as `ib (tailf s)`,
whose `bm` part (tail bytes `332..843`, words at `E.A + 480 + 8 k`) is zero. While `.Lbm`
runs, the words hold the bitmap `bm`: `Ctx.ImgB E s bm` is `Img` with the tail's bytes from
`332` on read from `bm` (`tb`). At `bm = 0` it is `Img` (`Ctx.imgB_zero`).
-/

namespace NautyVerified.Hybrid.SgAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.Sparse NautyVerified.Sparse.RefineSg

set_option linter.deprecated false

/-- The tail's bytes with the words `bm` from byte `332` on. -/
def tb (s : St) (bm : Nat → BitVec 64) (j : Nat) : UInt8 := if j < 332 then ib (tailf s) j else wb bm (j - 332)

def Ctx.regionsB (E : Ctx) (s : St) (bm : Nat → BitVec 64) : List Region :=
  (E.regions s).set 9 (E.A + 148, 12 + 4 * 80 + 8 * 64, tb s bm)

def Ctx.ImgB (E : Ctx) (s : St) (bm : Nat → BitVec 64) (m : DataMem) : Prop :=
  Holds m (view (E.regionsB s bm) (E.s0.dmem[·]?))

theorem tb_zero (s : St) : tb s (fun _ => 0) = ib (tailf s) := by
  funext j
  unfold tb
  split
  · rfl
  · rename_i hj
    have : tailf s (j / 4) = 0 := by
      unfold tailf
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e1 : ∀ k, wordByte 0 k = 0 := fun k => by simp [wordByte]
    have e2 : ∀ k, intByte 0 k = 0 := fun k => by simp [intByte]
    simp only [wb, ib, this, e1, e2]

theorem Ctx.regionsB_zero (E : Ctx) (s : St) : E.regionsB s (fun _ => 0) = E.regions s := by
  unfold Ctx.regionsB; rw [tb_zero]; rfl

theorem Ctx.imgB_zero {E : Ctx} {s : St} {m : DataMem} : E.ImgB s (fun _ => 0) m ↔ E.Img s m := by
  unfold Ctx.ImgB Ctx.Img; rw [Ctx.regionsB_zero]

theorem Ctx.imgB_of_img {E : Ctx} {s : St} {m : DataMem} (h : E.Img s m) : E.ImgB s (fun _ => 0) m :=
  Ctx.imgB_zero.mpr h

/-- `Apart` reads only bases and lengths. -/
def key (r : Region) : BitVec 64 × Nat := (r.1, r.2.1)

def KApart (a b : BitVec 64 × Nat) : Prop := ∀ x, Inside a.1 a.2 x → ¬ Inside b.1 b.2 x

theorem pairwise_set_same (rs : List Region) (hp : rs.Pairwise Apart) (k : Nat) (hk : k < rs.length) (r : Region)
    (h1 : r.1 = rs[k].1) (h2 : r.2.1 = rs[k].2.1) : (rs.set k r).Pairwise Apart := by
  have e : (rs.set k r).map key = rs.map key := by
    rw [List.map_set]
    have : key r = key rs[k] := by simp only [key, h1, h2]
    rw [this]
    apply List.ext_getElem (by simp)
    intro i h1' h2'
    simp only [List.getElem_set, List.getElem_map]
    split
    · rename_i hi; subst hi; rfl
    · rfl
  have hk' : (rs.map key).Pairwise KApart := List.pairwise_map.mpr (hp.imp fun h => h)
  rw [← e] at hk'
  exact (List.pairwise_map.mp hk').imp fun h => h

theorem regionsB_9 {E : Ctx} {s : St} {bm : Nat → BitVec 64} : (E.regionsB s bm)[9]'(by simp [Ctx.regionsB, Ctx.regions]) =
    (E.A + 148, 12 + 4 * 80 + 8 * 64, tb s bm) := by
  simp [Ctx.regionsB, Ctx.regions]

theorem regionsB_6 {E : Ctx} {s : St} {bm : Nat → BitVec 64} : (E.regionsB s bm)[6]'(by simp [Ctx.regionsB, Ctx.regions]) = (E.hcl, 4 * E.P.n, ib s.hcl) := by
  simp [Ctx.regionsB, Ctx.regions]

section
variable {E : Ctx} (h : E.Ok) {s : St} {bm : Nat → BitVec 64} {m : DataMem}
include h

theorem Ctx.Ok.apartB : (E.regionsB s bm).Pairwise Apart :=
  pairwise_set_same _ (h.apart s) 9 (by simp [Ctx.regions]) _ rfl rfl

theorem Ctx.Ok.lenB_lt (k : Nat) (hk : k < (E.regionsB s bm).length) : (E.regionsB s bm)[k].2.1 < 2 ^ 64 := by
  have hl : (E.regionsB s bm).length = 10 := by simp [Ctx.regionsB, Ctx.regions]
  by_cases h9 : k = 9
  · subst h9; simp [Ctx.regionsB, Ctx.regions]
  · have := h.len_lt (s := s) k (by simp [Ctx.regions]; simp [hl] at hk; omega)
    simp only [Ctx.regionsB, List.getElem_set, Ne.symm h9, if_false]
    exact this

/-- Word `k` of `bm`. -/
theorem Ctx.Ok.load_bm (hm : E.ImgB s bm m) (k : Nat) (hk : k < 64) :
    Mem.loadInt m (E.A + 148 + BitVec.ofNat 64 (332 + 8 * k)) 8 = some ((bm k).toNat : Int) := by
  have hk9 : 9 < (E.regionsB s bm).length := by simp [Ctx.regionsB, Ctx.regions]
  have := load_region hm h.apartB hk9 (o := 332 + 8 * k) (n := 8) (by rw [regionsB_9]; dsimp only; omega)
    (h.lenB_lt 9 hk9)
  simp only [regionsB_9] at this
  rw [this]
  have e : (fun j => tb s bm (332 + 8 * k + j)) = fun j => if j < 8 then wb bm (8 * k + j) else tb s bm (332 + 8 * k + j) := by
    funext j; split
    · unfold tb; rw [if_neg (by omega), show 332 + 8 * k + j - 332 = 8 * k + j by omega]
    · rfl
  rw [e, ← ofBytes_wb bm k]
  congr 2

/-- A store of word `k` of `bm`. -/
theorem Ctx.Ok.store_bm (hm : E.ImgB s bm m) (k : Nat) (hk : k < 64) (x : BitVec 64) :
    E.ImgB s (upd bm k x) (Mem.storeInt m (E.A + 148 + BitVec.ofNat 64 (332 + 8 * k)) 8 x.toInt) := by
  have hk9 : 9 < (E.regionsB s bm).length := by simp [Ctx.regionsB, Ctx.regions]
  have := holds_store hm h.apartB hk9 (o := 332 + 8 * k) (n := 8) (by rw [regionsB_9]; dsimp only; omega)
    (h.lenB_lt 9 hk9) x.toInt
  simp only [regionsB_9] at this
  unfold Ctx.ImgB
  have e : (fun j => if 332 + 8 * k ≤ j ∧ j < 332 + 8 * k + 8 then (Int.toBytes 8 x.toInt)[j - (332 + 8 * k)]!
      else tb s bm j) = tb s (upd bm k x) := by
    funext j
    have hw := congrFun (wb_store bm k x) (j - 332)
    change _ = (if j < 332 then ib (tailf s) j else wb (RefineCells.upd bm k x) (j - 332))
    unfold tb
    by_cases hj : j < 332
    · rw [if_neg (by omega), if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, ← hw]
      by_cases hr : 332 + 8 * k ≤ j ∧ j < 332 + 8 * k + 8
      · rw [if_pos hr, if_pos (by omega), Nat.sub_sub]
      · rw [if_neg hr, if_neg (by omega)]
  rw [e] at this
  have e2 : (E.regionsB s bm).set 9 (E.A + 148, 12 + 4 * 80 + 8 * 64, tb s (upd bm k x)) = E.regionsB s (upd bm k x) := by
    simp only [Ctx.regionsB, List.set_set]
  rw [e2] at this
  exact this

theorem Ctx.Ok.load_hclB (hm : E.ImgB s bm m) (i : Nat) (hi : i < E.P.n) :
    Mem.loadInt m (E.hcl + BitVec.ofNat 64 (4 * i)) 4 = some (s.hcl i % 2 ^ 32) := by
  have hk6 : 6 < (E.regionsB s bm).length := by simp [Ctx.regionsB, Ctx.regions]
  have := load_region hm h.apartB hk6 (o := 4 * i) (n := 4) (by rw [regionsB_6]; dsimp only; omega)
    (h.lenB_lt 6 hk6)
  simp only [regionsB_6] at this
  rw [this, ofBytes_ib]

theorem Ctx.Ok.store_hclB (hm : E.ImgB s bm m) (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.ImgB { s with hcl := upd s.hcl i x } bm
      (Mem.storeInt m (E.hcl + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) := by
  have hk6 : 6 < (E.regionsB s bm).length := by simp [Ctx.regionsB, Ctx.regions]
  have := holds_store hm h.apartB hk6 (o := 4 * i) (n := 4) (by rw [regionsB_6]; dsimp only; omega)
    (h.lenB_lt 6 hk6) (BitVec.ofInt 32 x).toInt
  simp only [regionsB_6] at this
  rw [ib_store] at this
  exact this

end

end NautyVerified.Hybrid.SgAsm
