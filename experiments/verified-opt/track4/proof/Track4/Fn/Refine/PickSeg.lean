import Track4.Fn.Refine.PickCall

/-!
# `refine`'s loop guard in the dense program: `SegPick`

The blocks of `Pick.lean` and `PickCall.lean` with `nextelement`'s contract (`chunk027_spec`, in
the dense program) between them.
-/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (Region setF NaugraphF naugraphR ptr sepList)
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet RefineSt)

/-! ## The calls' targets -/

theorem pk_next_entry : (letI := chunk027_layout; chunk027.toExecutable.addrOf 0) = 0x4058f0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem pk_call631 : dA 632 + -11726 = Track4.Fn.denseNextelement := by
  rw [Track4.Fn.denseNextelement, ← chunk027_addrOf' 0 (by decide), pk_next_entry, dA,
    ← chunk048_addrOf' 632 (by decide)]
  decide +kernel

set_option maxHeartbeats 0 in
theorem pk_call650 : dA 651 + -11800 = Track4.Fn.denseNextelement := by
  rw [Track4.Fn.denseNextelement, ← chunk027_addrOf' 0 (by decide), pk_next_entry, dA,
    ← chunk048_addrOf' 651 (by decide)]
  decide +kernel

/-! ## `nextelement` in the dense program, at the `step1` level -/

theorem pk_next (ws : Nat → BitVec 64) (m : Nat) (pos : Int) (p : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (h1 : SysV.Call 0 (Fn.WordsAt p ws m ⋆ R) ra t) (h2 : t.regs.rdi.toBitVec = p)
    (h3 : t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 m)
    (h4 : t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos)
    (h5 : 1 ≤ m) (h6 : 64 * m < 2 ^ 31) (h7 : -1 ≤ pos) (h8 : pos < 64 * m) :
    Eventually (step1 denseProg.toExecutable)
      (fun st => (st.pc = ra ∧ SysV.Ret 0 (Fn.WordsAt p ws m ⋆ R) ra t st.data ∧
        NextSpec ws m pos (st.data.regs.rax.toBitVec.setWidth 32).toInt ∧
        st.data.dmem = t.dmem) ∧ st.data.rom = t.rom)
      ⟨t, Track4.Fn.denseNextelement⟩ := by
  rw [Track4.Fn.denseNextelement, ← show (letI := chunk027_WF;
    chunk027.toExecutable.addrOf 0) = denseProg.toExecutable.addrOf 4832 from chunk027_addrOf 0
    (by omega)]
  exact eventually_rom (chunk027_eventually
    (@chunk027_spec chunk027_WF ws m pos p R ra t h1 h2 h3 h4 h5 h6 h7 h8))

/-- A call of `nextelement(active, m, pos)` from the body, back at `ret`. -/
theorem pk_callret (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (V : BV)
    (ret : Int64) (pos : Int) (s : MachineData) (hF : Fixed t P ctx) (hK : PkK t P V ret s)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 pos) (hp1 : -1 ≤ pos)
    (hp2 : pos < 64 * P.M) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = ret ∧ ∃ r, NextSpec V.aw P.M pos r ∧
        (st'.data.regs.rax.toBitVec.setWidth 32).toInt = r ∧ At t P V st'.data ∧
        st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
      ⟨s, Track4.Fn.denseNextelement⟩ := by
  have hcall : SysV.Call 0 (Fn.WordsAt P.pact V.aw P.M ⋆ PkR P V) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      have hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hF.al
      rw [hK.rsp, BitVec.toNat_sub, hF.r]
      simp only [BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt
      omega
    · rw [hK.rsp, Reserve, Owned.zero, emp_sep, wordsAt_eq]; exact hK.mem
  refine eventually_weaken _ _ _ _ ?_ (pk_next V.aw P.M pos P.pact (PkR P V) ret s hcall hK.rdi
    hK.rsi hrdx hF.M0 (by have := hF.Mlt; omega) hp1 hp2)
  rintro st' ⟨⟨hpc, ⟨hrsp', hdf', hsv, hm'⟩, hns, hdm⟩, hrom⟩
  refine ⟨hpc, _, hns, rfl, ⟨⟨?_, hdf', by rw [hrom, hK.rom], by rw [hdm]; exact hK.absent⟩,
    hK.fr, pk_pop (by rw [hK.rsp] at hm'; exact hm')⟩, by rw [hsv.2.2.2.2.2]; exact hK.r15⟩
  rw [hrsp', hK.rsp]; bv_omega

/-! ## The guard -/

/-- `SegPick`'s result. -/
def PkPost (t : MachineData) (P : RP) (st : RefineSt P.n) (st' : MachineState) : Prop :=
  (st'.pc = dA 656 ∧ Hex.GraphIso.Nauty.pickSplit st.active st.hint = none ∧
    ∃ V, Fin t P st V st'.data) ∨
  (st'.pc = dA 76 ∧ ∃ s1, Hex.GraphIso.Nauty.pickSplit st.active st.hint = some s1 ∧
    ∃ V, At t P V st'.data ∧ Rep P V st ∧
    st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 s1 ∧
    st'.data.regs.rdx.toBitVec = cellAddr 8 P.pact (s1 / 64) ∧
    st'.data.regs.rcx.toBitVec = V.aw (s1 / 64) ∧
    st'.data.regs.rax.toBitVec = bitAt (s1 % 64) ∧
    st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))

/-- `L4086c5` to `L407e81` with the found element `v`. -/
theorem pk_tail (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (st : RefineSt P.n) (V : BV) (d : MachineData) (v : Nat) (hF : Fixed t P ctx)
    (hrep : Rep P V st) (hv : v < 64 * P.M)
    (hpick : Hex.GraphIso.Nauty.pickSplit st.active st.hint = some v) (hat : At t P V d)
    (h14 : d.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v)
    (h15 : d.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) :
    Eventually (step1 denseProg.toExecutable) (PkPost t P st) ⟨d, dA 635⟩ := by
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 644 ∧ At t P V st'.data ∧
      st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 v ∧
      st'.data.regs.rdx.toBitVec = cellAddr 8 P.pact (v / 64) ∧
      st'.data.regs.rcx.toBitVec = V.aw (v / 64) ∧
      st'.data.regs.rax.toBitVec = BitVec.ofNat 64 (v % 64) ∧
      st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) 635 (by omega) d
    fun {_} => pk_found t P ctx V d v hF hat hv h14 h15) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hat1, h141, hdx1, hcx1, hax1, h151⟩
  obtain rfl : pc1 = dA 644 := hpc1
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 76 ∧
      st'.data.regs.rax.toBitVec = bitAt (v % 64) ∧ At t P V st'.data ∧
      st'.data.regs.r14 = d1.regs.r14 ∧ st'.data.regs.rdx = d1.regs.rdx ∧
      st'.data.regs.rcx = d1.regs.rcx ∧ st'.data.regs.r15 = d1.regs.r15) 644 (by omega) d1
    fun {_} => pk_bit t P ctx V d1 v hF hat1 hax1) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hax2, hat2, e14, edx, ecx, e15⟩
  obtain rfl : pc2 = dA 76 := hpc2
  exact .done _ (Or.inr ⟨rfl, v, hpick, V, hat2, hrep, by rw [e14]; exact h141,
    by rw [edx]; exact hdx1, by rw [ecx]; exact hcx1, hax2, by rw [e15]; exact h151⟩)

/-- **`L407e5b`**: the loop guard, `SegPick`. -/
theorem segPick : SegPick := by
  intro t P ctx st V s hF hH
  have hrep := hH.rep.act
  have hh := hH.sti.hint
  have hnM := hF.nM
  show Eventually _ (PkPost t P st) _
  refine eventually_trans _ _ _ _ (xfer (PKH t P st V) 66 (by omega) s
    fun {_} => pk_head t P ctx st V s hF hH) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hmem, hat, h14, hdx, hcx, hax, h15⟩ | ⟨hpc, hmem, hat, h14, h15⟩)
  · obtain rfl : pc = dA 76 := hpc
    exact .done _ (Or.inr ⟨rfl, st.hint, pk_pick_mem hmem, V, hat, hH.rep, h14, hdx, hcx, hax, h15⟩)
  obtain rfl : pc = dA 627 := hpc
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 632 + -11726 ∧
      PkK t P V (A 632) st'.data ∧
      st'.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (st.hint : Int)) 627 (by omega) d
    fun {_} => pk_c1 t P ctx V d st.hint hF hat h14 h15) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, hK, hdx1⟩
  obtain rfl : pc1 = Track4.Fn.denseNextelement := hpc1.trans pk_call631
  refine eventually_trans _ _ _ _ (pk_callret t P ctx V (dA 632) st.hint d1 hF hK hdx1
    (by omega) (by omega)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, r, hns, hr, hat2, h152⟩
  obtain rfl : pc2 = dA 632 := hpc2
  have hrange := pk_next_range hns (by omega)
  refine eventually_trans _ _ _ _ (xfer (PKR t P V r 646) 632 (by omega) d2
    fun {_} => pk_ret t P V d2 r 646 hat2 h152 hr rfl) ?_
  rintro ⟨d3, pc3⟩ (⟨hpc3, hr0, hat3, h143, h153⟩ | ⟨hpc3, hneg, hat3, h153⟩)
  · obtain rfl : pc3 = dA 635 := hpc3
    have hpick := pk_pick_first hrep hmem hns (by omega)
    have hlt : r < 64 * P.M := by rcases hrange with h | h <;> omega
    exact pk_tail t P ctx st V d3 r.toNat hF hH.rep (by omega) hpick hat3 h143 h153
  obtain rfl : pc3 = dA 646 := hpc3
  obtain rfl : r = -1 := by rcases hrange with h | h <;> omega
  refine eventually_trans _ _ _ _ (xfer (fun A st' => st'.pc = A 651 + -11800 ∧
      PkK t P V (A 651) st'.data ∧
      st'.data.regs.rdx.toBitVec.setWidth 32 = BitVec.ofInt 32 (-1)) 646 (by omega) d3
    fun {_} => pk_c3 t P ctx V d3 hF hat3 h153) ?_
  rintro ⟨d4, pc4⟩ ⟨hpc4, hK4, hdx4⟩
  obtain rfl : pc4 = Track4.Fn.denseNextelement := hpc4.trans pk_call650
  refine eventually_trans _ _ _ _ (pk_callret t P ctx V (dA 651) (-1) d4 hF hK4 hdx4
    (by omega) (by have := hF.M0; omega)) ?_
  rintro ⟨d5, pc5⟩ ⟨hpc5, r2, hns2, hr2, hat5, h155⟩
  obtain rfl : pc5 = dA 651 := hpc5
  have hrange2 := pk_next_range hns2 (by omega)
  have hpick := pk_pick_second hrep hmem hns hns2
  have hnc' : st.numcells < 2147483648 := by have := hH.sti.nc; have := hF.nlt; omega
  refine eventually_trans _ _ _ _ (xfer (fun A st' => (st'.pc = A 635 ∧ 0 ≤ r2 ∧
        At t P V st'.data ∧
        st'.data.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 r2.toNat ∧
        st'.data.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)) ∨
      (st'.pc = A 656 ∧ r2 < 0 ∧ At t P V st'.data ∧
        st'.data.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells)) 651 (by omega) d5
    fun {_} => pk_ret2 t P V d5 r2 st.numcells hat5 hH.rep.nc hnc' h155 hr2) ?_
  rintro ⟨d6, pc6⟩ (⟨hpc6, hr0, hat6, h146, h156⟩ | ⟨hpc6, hneg, hat6, hax6⟩)
  · obtain rfl : pc6 = dA 635 := hpc6
    rw [if_neg (by omega)] at hpick
    have hlt : r2 < 64 * P.M := by rcases hrange2 with h | h <;> omega
    exact pk_tail t P ctx st V d6 r2.toNat hF hH.rep (by omega) hpick hat6 h146 h156
  · obtain rfl : pc6 = dA 656 := hpc6
    rw [if_pos (by rcases hrange2 with h | h <;> omega)] at hpick
    exact .done _ (Or.inl ⟨rfl, hpick, V, hat6, hH.rep, hH.sti, hax6⟩)

end Track4.Fn.RefineP
