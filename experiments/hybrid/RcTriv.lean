import RcFront

/-!
# A trivial splitting cell: 167 back to `.Lloop` with the model's `trivial`

`rc_triv`: from the invariant at 199 for `s` (the model's state after `DELELEMENT`, `split2`
and `MASH`) with `split1 = c`, when the model's `RefineCore.trivial P c s = some s'`, the
routine returns to `.Lloop` (162) with the invariant for `s'`. The callee runs on the cut
contents (`trivNorm` is the model's `cutI`/`cutW`/`wrap32`), and the new contents are stored
back cut (`ints_cutI`, `words_cutW`, `intBytes_wrap32`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words)
open NautyVerified.RefineCore (wrap32)
open NautyVerified.Word (InInt)
set_option linter.deprecated false

theorem wrap32_inInt (x : Int) : InInt (wrap32 x) := by
  unfold InInt wrap32
  dsimp only
  split <;> omega

theorem wrap32_bmod (x : Int) : wrap32 x = x.bmod (2 ^ 32) := by
  unfold wrap32
  simp only [Int.bmod]
  split <;> split <;> omega

theorem sext_wrap (x : Int) : (BitVec.ofInt 32 x).signExtend 64 = BitVec.ofInt 64 (wrap32 x) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt, ← wrap32_bmod]
  have := wrap32_inInt x
  unfold InInt at this
  simp only [Int.bmod]
  split <;> omega

theorem cutI_inInt (n : Nat) (f : Nat → Int) (i : Nat) : InInt (NautyVerified.RefineCore.cutI n f i) := by
  unfold NautyVerified.RefineCore.cutI
  split
  · exact wrap32_inInt _
  · unfold InInt; omega

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- A trivial cell `split1 = split2 = c` (223) back to `.Lloop` with the invariant for the
    model's `trivial P c s`. -/
theorem rc_triv {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (c : Nat) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 c) (hc : c < P.n)
    (h0 : 0 ≤ s.hint) (hh : s.hint < P.n) (hL : s.longcode < 2 ^ 63)
    (s' : NautyVerified.RefineCore.St) (ht : NautyVerified.RefineCore.trivial P c s = some s')
    (hK : ∀ d', Inv L m1 lv mm DF P s' d' → At 162 d' Q) : At 223 d Q := by
  have ok := hI.ok
  have hn := ok.n_lt
  unfold NautyVerified.RefineCore.trivial at ht
  split at ht
  · cases ht
  rename_i t hrt
  simp only [Option.some.injEq] at ht
  subst ht
  have hr12 : d.regs.r12.toBitVec = BitVec.ofNat 64 s.hint.toNat := by
    rw [hI.r12, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  refine triv_tail' L ok d Q m1 lv mm hI.hmm hI.mapd hI.frame c s.hint.toNat s.longcode
    (by rw [hI.pn] at hc; omega) (by rw [hI.pn] at hh; omega) hL hI.rbx hrcx hr12 hI.rbp hI.rsp
    ⟨P.n, P.m, P.level, c, P.g⟩
    ⟨s.lab, s.ptn, s.count, s.active, s.numcells, s.hint, s.longcode, s.posp⟩ t hI.pm hI.pn hI.plv rfl rfl
    (by show s.hint = _; omega) ?_ hrt ?_
  · intro k h1 h2 hk6
    have hk8 : k < 8 := by simpa [Lay.trivSh, trivIdx] using h1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Img d.dmem (L.area 2) (words P.g (P.m * P.n)); rw [hI.pm, hI.pn]; exact hI.g
    · show Img d.dmem (L.area 3) (ints s.lab P.n); rw [hI.pn]; exact hI.lab
    · show Img d.dmem (L.area 4) (ints s.ptn P.n); rw [hI.pn]; exact hI.ptn
    · exact hI.nc
    · show Img d.dmem (L.area 6) (ints s.count P.n); rw [hI.pn]; exact hI.count
    · show Img d.dmem (L.area 7) (words s.active P.m); rw [hI.pm]; exact hI.active
    · show Img d.dmem (L.area 11) (ints s.posp P.n); rw [hI.pn]; exact hI.posp
  · intro d' hrbx' hrbp' hr12' hr13' hr14' hr15' hrsp' hdf' himg' hkeep hF
    have im : ∀ k (h1 : k < L.trivSh.length) (h2 : k < 8), Img d'.dmem L.trivSh[k]
        (NautyVerified.Hybrid.RcAsm.trivIns ⟨P.n, P.m, P.level, c, P.g⟩ t)[k] :=
      fun k h1 h2 => himg' k h1 (by simpa [trivIns] using h2)
    have g := im 0 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have lab := im 1 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have ptn := im 2 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have nc := im 3 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have cnt := im 4 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have act := im 5 (by simp [Lay.trivSh, trivIdx]) (by decide)
    have pp := im 7 (by simp [Lay.trivSh, trivIdx]) (by decide)
    change Img d'.dmem (L.area 2) (words P.g (P.m * P.n)) at g
    change Img d'.dmem (L.area 3) (ints t.lab P.n) at lab
    change Img d'.dmem (L.area 4) (ints t.ptn P.n) at ptn
    change Img d'.dmem (L.area 5) (intBytes t.numcells) at nc
    change Img d'.dmem (L.area 6) (ints t.count P.n) at cnt
    change Img d'.dmem (L.area 7) (words t.active P.m) at act
    change Img d'.dmem (L.area 11) (ints t.posp P.n) at pp
    refine hK d' ⟨ok, hI.hmm, hI.pn, hI.pm, hI.plv, hI.mapd, hI.fields, hF,
      by rw [hrbx']; exact hI.rbx, hrbp', by rw [hr12', sext_wrap], by rw [hr13']; exact hI.r13,
      by rw [hr14']; exact hI.r14, by rw [hr15']; exact hI.r15, by rw [hrsp']; exact hI.rsp,
      by rw [← hI.pm, ← hI.pn]; exact g, ?_, ?_, ?_, ?_, ?_,
      hkeep 8 (by decide) _ hI.ws, hkeep 9 (by decide) _ hI.bucket, hkeep 10 (by decide) _ hI.wp, ?_,
      fun i _ => cutI_inInt _ _ i, wrap32_inInt _, wrap32_inInt _, hI.maxI, by rw [hdf']; exact hI.dfe⟩
    · show Img d'.dmem (L.area 3) (ints (NautyVerified.RefineCore.cutI P.n t.lab) L.n)
      rw [← hI.pn, ints_cutI]; exact lab
    · show Img d'.dmem (L.area 4) (ints (NautyVerified.RefineCore.cutI P.n t.ptn) L.n)
      rw [← hI.pn, ints_cutI]; exact ptn
    · show Img d'.dmem (L.area 5) (intBytes (wrap32 t.numcells))
      rw [intBytes_wrap32]; exact nc
    · show Img d'.dmem (L.area 6) (ints (NautyVerified.RefineCore.cutI P.n t.count) L.n)
      rw [← hI.pn, ints_cutI]; exact cnt
    · show Img d'.dmem (L.area 7) (words (NautyVerified.RefineCore.cutW P.m t.active) L.m)
      rw [← hI.pm, words_cutW]; exact act
    · show Img d'.dmem (L.area 11) (ints (NautyVerified.RefineCore.cutI P.n t.posp) L.n)
      rw [← hI.pn, ints_cutI]; exact pp

end NautyVerified.Hybrid.RcAsm
