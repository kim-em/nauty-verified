import RcTailsI
import RcSteps

/-!
# The main loop's invariant

`Inv L m1 lv mm DF P s d`: the machine data `d` inside the main loop holds the core model state
`s` (`RefineCore.St`) for the parameters `P`. Its memory is a fine loop frame of the memory at
the first `.Lloop` (`proMem m1 L lv mm`), whose struct fields are the pointers and `level`, `m`
(`Fields`); the areas hold the images of the graph and of `s`'s arrays and `*numcells`; the
registers hold `A` (`rbx`), `longcode` (`rbp`), `hint` (`r12`), `maxpos` (`r13`), `active`
(`r14`), `n` (`r15`) and the stack (`rsp`). `ptn`, `*numcells`, `hint` and `maxpos` are
`int`s (the model's states are cut: `wrap32`).

`rc_head`: from `.Lloop` (130) to `.Lend` (262) if `*numcells ≥ n`, else to 110.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words)
open NautyVerified.Word (InInt)
set_option linter.deprecated false

/-- The struct fields the main loop loads. -/
structure Fields (L : Lay) (lv mm : BitVec 32) (pm : DataMem) : Prop where
  lab : Mem.loadInt pm (L.A + 8#64) 8 = some (L.LAB.toNat : Int)
  ptn : Mem.loadInt pm (L.A + 16#64) 8 = some (L.PT.toNat : Int)
  nc : Mem.loadInt pm (L.A + 24#64) 8 = some (L.NC.toNat : Int)
  ws : Mem.loadInt pm (L.A + 48#64) 8 = some (L.WS.toNat : Int)
  lv : Mem.loadInt pm (L.A + 72#64) 4 = some (lv.toNat : Int)
  m : Mem.loadInt pm (L.A + 76#64) 4 = some (mm.toNat : Int)

/-- The main loop's invariant for the core state `s`. -/
structure Inv (L : Lay) (m1 : DataMem) (lv mm : BitVec 32) (DF : Bool) (P : NautyVerified.RefineCore.Par)
    (s : NautyVerified.RefineCore.St) (d : MachineData) : Prop where
  ok : L.Ok
  hmm : mm = BitVec.ofNat 32 L.m
  pn : P.n = L.n
  pm : P.m = L.m
  plv : lv.toInt = P.level
  mapd : L.Mapd (proMem m1 L lv mm)
  fields : Fields L lv mm (proMem m1 L lv mm)
  frame : Frame L.LoopV (proMem m1 L lv mm) d.dmem
  rbx : d.regs.rbx.toBitVec = L.A
  rbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 s.longcode
  r12 : d.regs.r12.toBitVec = BitVec.ofInt 64 s.hint
  r13 : d.regs.r13.toBitVec = BitVec.ofInt 64 s.maxpos
  r14 : d.regs.r14.toBitVec = L.ACT
  r15 : d.regs.r15.toBitVec = BitVec.ofNat 64 L.n
  rsp : d.regs.rsp.toBitVec = L.RSP
  g : Img d.dmem (L.area 2) (words P.g (L.m * L.n))
  lab : Img d.dmem (L.area 3) (ints s.lab L.n)
  ptn : Img d.dmem (L.area 4) (ints s.ptn L.n)
  nc : Img d.dmem (L.area 5) (intBytes s.numcells)
  count : Img d.dmem (L.area 6) (ints s.count L.n)
  active : Img d.dmem (L.area 7) (words s.active L.m)
  ws : Img d.dmem (L.area 8) (words s.workset L.m)
  bucket : Img d.dmem (L.area 9) (ints s.bucket (L.n + 2))
  wp : Img d.dmem (L.area 10) (ints s.workperm L.n)
  posp : Img d.dmem (L.area 11) (ints s.posp L.n)
  ptnI : ∀ i < L.n, InInt (s.ptn i)
  ncI : InInt s.numcells
  hintI : InInt s.hint
  maxI : InInt s.maxpos
  dfe : d.df = DF

section
variable {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
  {s : NautyVerified.RefineCore.St} {d : MachineData}

/-- The invariant depends on the memory and seven registers only. -/
theorem Inv.congr (h : Inv L m1 lv mm DF P s d) {d' : MachineData} (hm : d'.dmem = d.dmem)
    (hrbx : d'.regs.rbx = d.regs.rbx) (hrbp : d'.regs.rbp = d.regs.rbp) (hr12 : d'.regs.r12 = d.regs.r12)
    (hr13 : d'.regs.r13 = d.regs.r13) (hr14 : d'.regs.r14 = d.regs.r14) (hr15 : d'.regs.r15 = d.regs.r15)
    (hrsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df) : Inv L m1 lv mm DF P s d' := by
  obtain ⟨ok, hmm, pn, pm, plv, mapd, fields, frame, rbx, rbp, r12, r13, r14, r15, rsp, g, lab, ptn, nc, count,
    active, ws, bucket, wp, posp, ptnI, ncI, hintI, maxI, dfe⟩ := h
  rw [← hm] at frame g lab ptn nc count active ws bucket wp posp
  rw [← hrbx] at rbx; rw [← hrbp] at rbp; rw [← hr12] at r12; rw [← hr13] at r13; rw [← hr14] at r14
  rw [← hr15] at r15; rw [← hrsp] at rsp; rw [← hdf] at dfe
  exact ⟨ok, hmm, pn, pm, plv, mapd, fields, frame, rbx, rbp, r12, r13, r14, r15, rsp, g, lab, ptn, nc, count,
    active, ws, bucket, wp, posp, ptnI, ncI, hintI, maxI, dfe⟩

/-- A struct load inside the loop reads the loop's first memory. -/
theorem Inv.ld (h : Inv L m1 lv mm DF P s d) (o w : Nat) (hw : o + w ≤ 84) :
    Mem.loadInt d.dmem (L.A + BitVec.ofNat 64 o) w = Mem.loadInt (proMem m1 L lv mm) (L.A + BitVec.ofNat 64 o) w :=
  h.ok.loop_struct h.frame.loopV o w hw

end

theorem toInt_ofInt32 {x : Int} (h : InInt x) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold InInt at h
  simp only [Int.bmod]
  split <;> omega

variable [Kraken.WellFormedLayout rc]

/-- `.Lloop`: to `.Lend` (262) if `*numcells ≥ n`, else to 110, the invariant kept. -/
theorem rc_head {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {DF : Bool} {P : NautyVerified.RefineCore.Par}
    {s : NautyVerified.RefineCore.St} {d : MachineData} (hI : Inv L m1 lv mm DF P s d) (Q : MachineState → Prop)
    (h238 : (P.n : Int) ≤ s.numcells → ∀ d', Inv L m1 lv mm DF P s d' → At 262 d' Q)
    (h110 : s.numcells < P.n → ∀ d', Inv L m1 lv mm DF P s d' → At 134 d' Q) : At 130 d Q := by
  have hn := hI.ok.n_lt
  refine At.seq (blk_head' d L.A L.NC (BitVec.ofInt 32 s.numcells) L.n (by omega) hI.rbx hI.r15
    (by rw [hI.ld 24 8 (by decide)]; exact hI.fields.nc) (load_img_int hI.nc)) ?_
  intro d1 hr hz hm hdf
  have hI1 : Inv L m1 lv mm DF P s d1 :=
    hI.congr hm (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) hdf
  rw [toInt_ofInt32 hI.ncI, ← hI.pn] at *
  by_cases hc : (P.n : Int) ≤ s.numcells
  · rw [if_pos hc]; exact h238 hc d1 hI1
  · rw [if_neg hc]; exact h110 (by omega) d1 hI1

end NautyVerified.Hybrid.RcAsm
