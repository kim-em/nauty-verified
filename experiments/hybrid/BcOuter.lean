import BcPair

/-!
# The `v2` loop of `bestcell_core`

From `.Lv2` (instruction 60) at round `v2`, following the model's `rows`: the loop test
(`blk_v2`), the path choice (`blk_round`), then the pair path (`pair_path`) or the window path
(the hypothesis `WinPath E`), back to the head; at `v2 = nnt`, on to `.Lbest` (225).
-/

namespace NautyVerified.Hybrid.BcAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.BestcellCore
open NautyVerified.RefineCells (upd bit)

set_option linter.deprecated false

/-- `Row` only depends on registers the path choice leaves alone. -/
theorem Row.upd3 {E : Ctx} {nnt v : Nat} {d d' : MachineData} (hR : Row E nnt v d) (x y c : UInt64)
    (hr : d'.regs = { d.regs with rax := x, rdx := y, rcx := c }) (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) :
    Row E nnt v d' := by
  cases hR; constructor <;> simp only [hr, hz, hdf] <;> assumption

theorem Row.same {E : Ctx} {nnt v : Nat} {d d' : MachineData} (hR : Row E nnt v d)
    (hr : d'.regs = d.regs) (hz : d'.zmms = d.zmms) (hdf : d'.df = d.df) : Row E nnt v d' := by
  cases hR; constructor <;> simp only [hr, hz, hdf] <;> assumption

variable [Kraken.WellFormedLayout bc]

/-- The `v2` loop (60) from round `v2` to `.Lbest` (225), following `rows`. -/
theorem loop_v2 {E : Ctx} (h : E.Ok) (hD : Dom E.P) (hW : WinPath E) (nnt : Nat) (hnnt : 2 * nnt ≤ E.P.n)
    (res : St) (Q : MachineState → Prop)
    (cont : ∀ d : MachineData, Row E nnt nnt d → E.Img res d.dmem → At 225 d Q) :
    ∀ k v2 (st : St) (d : MachineData), v2 + k = nnt → 1 ≤ v2 → Starts E.P nnt st.workperm →
      Cached E.P nnt st.workperm → Bnd nnt v2 st.bucket → rows E.P nnt k v2 st = some res →
      Row E nnt v2 d → E.Img st d.dmem → At 60 d Q := by
  have hn := h.n_lt
  intro k
  induction k with
  | zero =>
    intro v2 st d hk hv hs hc hb hr hR himg
    simp only [rows] at hr
    cases hr
    obtain rfl : v2 = nnt := by omega
    refine At.seq (blk_v2 d v2 v2 (by omega) (by omega) hR.r8 hR.r9) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (Nat.le_refl _)]
    exact cont d1 (hR.same hr1 hz1 hdf1) (by rw [hm1]; exact himg)
  | succ k ih =>
    intro v2 st d hk hv hs hc hb hr hR himg
    simp only [rows] at hr
    split at hr
    · rename_i s1 h1
      obtain ⟨hw1, T, hb1⟩ := round_spec _ _ _ _ _ h1
      obtain ⟨s0, s1', -⟩ := hs v2 (by omega)
      refine At.seq (blk_v2 d v2 nnt (by omega) (by omega) hR.r8 hR.r9) ?_
      intro d1 hr1 hz1 hm1 hdf1
      rw [if_neg (by omega)]
      have hR1 := hR.same hr1 hz1 hdf1
      rw [← hm1] at himg
      have h24 : Mem.loadInt d1.dmem (E.A + 24#64) 8 = some (E.wp.toNat : Int) := by
        rw [h.load_struct himg 24 8 (by omega)]; exact h.p_wp
      have h16 : Mem.loadInt d1.dmem (E.A + 16#64) 8 = some (E.ptn.toNat : Int) := by
        rw [h.load_struct himg 16 8 (by omega)]; exact h.p_ptn
      have h48 : Mem.loadInt d1.dmem (E.A + 48#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
        rw [h.load_struct himg 48 4 (by omega), toNat_ofInt32']; exact h.f_level
      have hw := h.load_wp himg v2 (by omega)
      rw [ofInt_eq_ofNat32 _ s0] at hw
      have hp := h.load_ptn himg ((st.workperm v2).toNat + 1) (by omega)
      refine At.seq (blk_round d1 E.A E.wp E.ptn _ _ v2 _ (by omega) hR1.rdi hR1.r8 h24 h16 h48 hw hp) ?_
      intro d2 hr2 hz2 hm2 hdf2
      have hR2 := hR1.upd3 _ _ _ hr2 hz2 hdf2
      have hl := h.level
      have hpr := h.ptn_rng ((st.workperm v2).toNat + 1) (by omega)
      rw [toInt_ofInt32' _ hl.1 hl.2, toInt_ofInt32' _ hpr.1 hpr.2]
      have hM : Model E nnt v2 st := ⟨hnnt, hv, by omega, hs, hc, hb⟩
      have cont' : ∀ d' : MachineData, Row E nnt (v2 + 1) d' → E.Img s1 d'.dmem → At 60 d' Q :=
        fun d' hR' himg' => ih (v2 + 1) s1 d' (by omega) (by omega) (by rw [hw1]; exact hs)
          (by rw [hw1]; exact hc) (by rw [hb1]; exact bnd_rowB hb (by omega) T) hr hR' himg'
      have hrax : d2.regs.rax.toBitVec = BitVec.ofNat 64 (st.workperm v2).toNat := by rw [hr2]
      have hrdx : d2.regs.rdx.toBitVec = E.ptn := by rw [hr2]
      have hrcx : d2.regs.rcx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64 := by rw [hr2]
      have himg2 : E.Img st d2.dmem := by rw [hm2]; exact himg
      by_cases hlt : E.P.level < E.P.ptn ((st.workperm v2).toNat + 1)
      · rw [if_pos hlt]
        exact hW nnt v2 st s1 d2 Q h hD hM h1 hlt hR2 hrax hrdx hrcx himg2 cont'
      · rw [if_neg hlt]
        exact pair_path nnt v2 st s1 d2 Q h hD hM h1 (by omega) hR2 hrax hrdx hrcx himg2 cont'
    · cases hr

end NautyVerified.Hybrid.BcAsm
