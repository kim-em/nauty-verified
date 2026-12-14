import RcTriv

/-!
# A nontrivial splitting cell: 217 back to `.Lloop` through `refine_cells`

`rc_cells`: from the invariant at 217 for `s` (the model's state with the splitter's `workset`)
with `wlo = a`, `wn = K - a`, `split1 = c`, `split2 = e` in registers, when `refine_cells`'s model
returns `cc` on the cut contents (as `RefineCore.nontrivial` calls it), the routine returns to
`.Lloop` (106) with the invariant for `cellsNext P s cc` (the results stored back cut).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words mash)
open NautyVerified.RefineCore (wrap32)
open NautyVerified.Word (InInt)
set_option linter.deprecated false

/-- The model's state after `refine_cells` returns `cc`. -/
def cellsNext (P : NautyVerified.RefineCore.Par) (s : NautyVerified.RefineCore.St) (cc : RefineCells.St) :
    NautyVerified.RefineCore.St :=
  { s with lab := NautyVerified.RefineCore.cutI P.n cc.lab, ptn := NautyVerified.RefineCore.cutI P.n cc.ptn, count := NautyVerified.RefineCore.cutI P.n cc.count,
           bucket := NautyVerified.RefineCore.cutI (P.n + 2) cc.bucket, workperm := NautyVerified.RefineCore.cutI P.n cc.workperm, active := NautyVerified.RefineCore.cutW P.m cc.active,
           numcells := wrap32 cc.numcells, hint := wrap32 cc.hint, maxpos := wrap32 cc.maxpos,
           longcode := cc.longcode, posp := NautyVerified.RefineCore.cutI P.n cc.posp }

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- The cells call (217) back to `.Lloop` with the invariant for `cellsNext P s cc`. -/
theorem rc_cells {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (a K c e : Nat) (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 a) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 K)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 c) (hr11 : d.regs.r11.toBitVec = BitVec.ofNat 64 e)
    (hak : a ≤ K) (hK : K < 2 ^ 31) (hce : c ≤ e) (he : e < 2 ^ 31) (hL : s.longcode < 2 ^ 63)
    (cc : RefineCells.St)
    (hrun : RefineCells.run ⟨P.n, P.m, a, K - a, P.level, NautyVerified.RefineCore.cutW (P.m * P.n) P.g, NautyVerified.RefineCore.cutW P.m s.workset⟩
      ⟨NautyVerified.RefineCore.cutI P.n s.lab, NautyVerified.RefineCore.cutI P.n s.ptn, NautyVerified.RefineCore.cutI P.n s.count, NautyVerified.RefineCore.cutI (P.n + 2) s.bucket, NautyVerified.RefineCore.cutI P.n s.workperm,
       NautyVerified.RefineCore.cutW P.m s.active, wrap32 s.numcells, wrap32 s.hint, wrap32 s.maxpos, mash s.longcode (e + 1 - c),
       NautyVerified.RefineCore.cutI P.n s.posp⟩ = some cc)
    (hk : ∀ d', Inv L m1 lv mm DF P (cellsNext P s cc) d' → At 106 d' Q) : At 217 d Q := by
  have ok := hI.ok
  refine cells_tail' L ok d Q m1 lv mm hI.hmm hI.mapd hI.frame a K c e s.longcode s.hint s.maxpos hak hK hce he hL
    hI.rbx hrax hrdx hr10 hr11 hI.r12 hI.r13 hI.rbp hI.rsp
    ⟨P.n, P.m, a, K - a, P.level, P.g, s.workset⟩
    ⟨s.lab, s.ptn, s.count, s.bucket, s.workperm, s.active, s.numcells, s.hint, s.maxpos,
      mash s.longcode (e + 1 - c), s.posp⟩ cc hI.pm hI.pn hI.plv rfl rfl
    (by show mash s.longcode (e + 1 - c) = _; rw [show e + 1 - c = e - c + 1 by omega]) rfl rfl ?_ hrun ?_
  · intro k h1 h2 hk9
    have hk11 : k < 11 := by simpa [Lay.cellsSh, cellsIdx] using h1
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 10) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Img d.dmem (L.area 2) (words P.g (P.m * P.n)); rw [hI.pm, hI.pn]; exact hI.g
    · show Img d.dmem (L.area 3) (ints s.lab P.n); rw [hI.pn]; exact hI.lab
    · show Img d.dmem (L.area 4) (ints s.ptn P.n); rw [hI.pn]; exact hI.ptn
    · exact hI.nc
    · show Img d.dmem (L.area 6) (ints s.count P.n); rw [hI.pn]; exact hI.count
    · show Img d.dmem (L.area 7) (words s.active P.m); rw [hI.pm]; exact hI.active
    · show Img d.dmem (L.area 8) (words s.workset P.m); rw [hI.pm]; exact hI.ws
    · show Img d.dmem (L.area 9) (ints s.bucket (P.n + 2)); rw [hI.pn]; exact hI.bucket
    · show Img d.dmem (L.area 10) (ints s.workperm P.n); rw [hI.pn]; exact hI.wp
    · show Img d.dmem (L.area 11) (ints s.posp P.n); rw [hI.pn]; exact hI.posp
  · intro d' hrbx' hrbp' hr12' hr13' hr14' hr15' hrsp' hdf' himg' hF
    have im : ∀ k (h1 : k < L.cellsSh.length) (h2 : k < 11), Img d'.dmem L.cellsSh[k]
        (NautyVerified.Hybrid.RcAsm.cellsIns ⟨P.n, P.m, a, K - a, P.level, P.g, s.workset⟩ cc)[k] :=
      fun k h1 h2 => himg' k h1 (by simpa [cellsIns] using h2)
    have g := im 0 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have lab := im 1 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have ptn := im 2 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have nc := im 3 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have cnt := im 4 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have act := im 5 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have ws := im 6 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have bk := im 7 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have wp := im 8 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    have pp := im 10 (by simp [Lay.cellsSh, cellsIdx]) (by decide)
    change Img d'.dmem (L.area 2) (words P.g (P.m * P.n)) at g
    change Img d'.dmem (L.area 3) (ints cc.lab P.n) at lab
    change Img d'.dmem (L.area 4) (ints cc.ptn P.n) at ptn
    change Img d'.dmem (L.area 5) (intBytes cc.numcells) at nc
    change Img d'.dmem (L.area 6) (ints cc.count P.n) at cnt
    change Img d'.dmem (L.area 7) (words cc.active P.m) at act
    change Img d'.dmem (L.area 8) (words s.workset P.m) at ws
    change Img d'.dmem (L.area 9) (ints cc.bucket (P.n + 2)) at bk
    change Img d'.dmem (L.area 10) (ints cc.workperm P.n) at wp
    change Img d'.dmem (L.area 11) (ints cc.posp P.n) at pp
    refine hk d' ⟨ok, hI.hmm, hI.pn, hI.pm, hI.plv, hI.mapd, hI.fields, hF,
      by rw [hrbx']; exact hI.rbx, hrbp', by rw [hr12', sext_wrap]; rfl, by rw [hr13', sext_wrap]; rfl,
      by rw [hr14']; exact hI.r14, by rw [hr15']; exact hI.r15, by rw [hrsp']; exact hI.rsp,
      by rw [← hI.pm, ← hI.pn]; exact g, ?_, ?_, ?_, ?_, ?_, by rw [← hI.pm]; exact ws, ?_, ?_, ?_,
      fun i _ => cutI_inInt _ _ i, wrap32_inInt _, wrap32_inInt _, wrap32_inInt _, by rw [hdf']; exact hI.dfe⟩
    · show Img d'.dmem (L.area 3) (ints (NautyVerified.RefineCore.cutI P.n cc.lab) L.n)
      rw [← hI.pn, ints_cutI]; exact lab
    · show Img d'.dmem (L.area 4) (ints (NautyVerified.RefineCore.cutI P.n cc.ptn) L.n)
      rw [← hI.pn, ints_cutI]; exact ptn
    · show Img d'.dmem (L.area 5) (intBytes (wrap32 cc.numcells))
      rw [intBytes_wrap32]; exact nc
    · show Img d'.dmem (L.area 6) (ints (NautyVerified.RefineCore.cutI P.n cc.count) L.n)
      rw [← hI.pn, ints_cutI]; exact cnt
    · show Img d'.dmem (L.area 7) (words (NautyVerified.RefineCore.cutW P.m cc.active) L.m)
      rw [← hI.pm, words_cutW]; exact act
    · show Img d'.dmem (L.area 9) (ints (NautyVerified.RefineCore.cutI (P.n + 2) cc.bucket) (L.n + 2))
      rw [← hI.pn, ints_cutI]; exact bk
    · show Img d'.dmem (L.area 10) (ints (NautyVerified.RefineCore.cutI P.n cc.workperm) L.n)
      rw [← hI.pn, ints_cutI]; exact wp
    · show Img d'.dmem (L.area 11) (ints (NautyVerified.RefineCore.cutI P.n cc.posp) L.n)
      rw [← hI.pn, ints_cutI]; exact pp

end NautyVerified.Hybrid.RcAsm

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.RefineCells (cellEnd mash)
open NautyVerified.RefineCore (LabOk step trivial nontrivial)

/-- The model's step for `split1 = c`, unfolded: `c` and `split2` are below `n`, the labels are
    vertices, and the pass on `front2 P c s` gives the next state. -/
theorem step_some (P : NautyVerified.RefineCore.Par) (c : Nat) (s s' : NautyVerified.RefineCore.St)
    (h : step P c s = some s') :
    c < P.n ∧ LabOk P.n s.lab ∧ cellEnd s.ptn P.level (P.n - c) c < P.n ∧
      (if c = cellEnd s.ptn P.level (P.n - c) c then trivial P c (front2 P c s)
       else nontrivial P c (cellEnd s.ptn P.level (P.n - c) c) (front2 P c s)) = some s' := by
  unfold step at h
  by_cases h1 : c < P.n
  · rw [if_neg (by simpa using h1)] at h
    by_cases h2 : LabOk P.n s.lab
    · rw [if_neg (by simpa using h2)] at h
      by_cases h3 : cellEnd s.ptn P.level (P.n - c) c < P.n
      · rw [if_neg (by simpa using h3)] at h
        dsimp only at h
        exact ⟨h1, h2, h3, h⟩
      · rw [if_pos (by simpa using h3)] at h; cases h
    · rw [if_pos (by simpa using h2)] at h; cases h
  · rw [if_pos (by simpa using h1)] at h; cases h

end NautyVerified.Hybrid.RcAsm
