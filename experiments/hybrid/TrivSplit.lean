import TrivLoops

/-!
# The cell loop state and the path of a cell that splits

`Outer E v0 st c pv d` is the native state at the head of the cell loop (`.Louter`,
instruction 24): the loop registers, the parked callee-saved registers, `longcode` in
`xmm12`, `cell1 = c` in `r8`, `prev = pv` in `rsi`, and memory holding the model state
`st`. `v0 = lab[split1]` at entry fixes the splitter row in `r12`.

`split_path` runs instructions 66-115 for a cell `[cell1, cell2]` whose partition ended
at `c1 = c2 + 1` inside the cell, and ends at the loop head in the model's state after
`RefineTrivial.split` and the relink.
-/

namespace NautyVerified.Hybrid.TrivAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.RefineTrivial
open NautyVerified.RefineCells (upd bit isElt addElt mash)

set_option linter.deprecated false

/-- The registers that stay fixed between cells. -/
def fixRegs (r : Reg64s) := (r.rdi, r.r10, r.r11, r.rbx, r.rdx, r.r12, r.r13, r.rsp)

/-- The parked callee-saved registers. -/
def fixZ (z : RegZmms) := (z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5)

structure Outer (E : Ctx) (v0 : Nat) (st : St) (c pv : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  r10 : d.regs.r10.toBitVec = E.lab
  r11 : d.regs.r11.toBitVec = E.posp
  rbx : d.regs.rbx.toBitVec = E.count
  rdx : d.regs.rdx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64
  r12 : d.regs.r12.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * v0))
  r13 : d.regs.r13.toBitVec = top
  rsp : d.regs.rsp = E.s0.regs.rsp
  z : fixZ d.zmms = (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
    vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec)
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c
  rsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 pv
  z12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode)
  df : d.df = E.s0.df
  img : E.Img st d.dmem

theorem Outer.next {E : Ctx} {v0 : Nat} {st : St} {c pv : Nat} {d : MachineData}
    (O : Outer E v0 st c pv d) (st2 : St) (c2 pv2 : Nat) (d2 : MachineData)
    (hr : fixRegs d2.regs = fixRegs d.regs) (hz : fixZ d2.zmms = fixZ d.zmms)
    (h8 : d2.regs.r8.toBitVec = BitVec.ofNat 64 c2) (hsi : d2.regs.rsi.toBitVec = BitVec.ofNat 64 pv2)
    (h12 : d2.zmms.zmm12 = vx (BitVec.ofNat 64 st2.longcode)) (hdf : d2.df = d.df)
    (himg : E.Img st2 d2.dmem) : Outer E v0 st2 c2 pv2 d2 := by
  simp only [fixRegs, Prod.mk.injEq] at hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hr
  exact ⟨by rw [e1]; exact O.rdi, by rw [e2]; exact O.r10, by rw [e3]; exact O.r11, by rw [e4]; exact O.rbx,
    by rw [e5]; exact O.rdx, by rw [e6]; exact O.r12, by rw [e7]; exact O.r13, by rw [e8]; exact O.rsp,
    by rw [hz]; exact O.z, h8, hsi, h12, by rw [hdf]; exact O.df, himg⟩

/-- The model invariants the routine needs. (A cell end `posp[cell1]` is in range by the
    model's guard; `ptn` is only written.) -/
structure Wf (P : Par) (s : St) : Prop where
  lab : ∀ i < P.n, 0 ≤ s.lab i ∧ s.lab i < P.n
  count : ∀ j < P.n, -2 ^ 31 ≤ s.count j ∧ s.count j < 2 ^ 31
  code : s.longcode < 32768

/-! ## Stores into the regions -/

section
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) {s : St} {m : DataMem} (hm : E.Img s m)
include h hm

theorem img_ptn (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with ptn := upd s.ptn i x }
      (Mem.storeInt m (E.ptn + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 1 (by simp [Ctx.regions]) s.ptn rfl i (by show 4 * i + 4 ≤ 4 * E.P.n; omega) x _ rfl

theorem img_posp (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with posp := upd s.posp i x }
      (Mem.storeInt m (E.posp + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 6 (by simp [Ctx.regions]) s.posp rfl i (by show 4 * i + 4 ≤ 4 * E.P.n; omega) x _ rfl

theorem img_count (i : Nat) (hi : i < E.P.n) (x : Int) :
    E.Img { s with count := upd s.count i x }
      (Mem.storeInt m (E.count + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) :=
  h.store_int hm 3 (by simp [Ctx.regions]) s.count rfl i (by show 4 * i + 4 ≤ 4 * E.P.n; omega) x _ rfl

theorem img_nc (x : Int) :
    E.Img { s with numcells := x } (Mem.storeInt m E.nc 4 (BitVec.ofInt 32 x).toInt) := by
  have := h.store_int hm 2 (by simp [Ctx.regions]) (ncf s) rfl 0 (by simp [Ctx.regions]) x
    { s with numcells := x } (by simp only [Ctx.regions, ncf_upd]; rfl)
  simpa [Ctx.regions] using this

theorem img_hint (x : Int) :
    E.Img { s with hint := x } (Mem.storeInt m (E.A + 72#64) 4 (BitVec.ofInt 32 x).toInt) := by
  have := h.store_int hm 5 (by simp [Ctx.regions]) (hf s) rfl 0 (by simp [Ctx.regions]) x
    { s with hint := x } (by simp only [Ctx.regions, hf_upd]; rfl)
  simpa [Ctx.regions] using this

theorem img_active (c : Nat) (hc : c < E.P.n) :
    E.Img { s with active := addElt s.active c }
      (Mem.storeInt m (E.active + BitVec.ofNat 64 (8 * (c / 64))) 8 (s.active (c / 64) ||| bit c).toInt) := by
  have := h.n_le
  exact h.store_word hm (c / 64) (by omega) _ _ rfl

theorem load_nc : Mem.loadInt m E.nc 4 = some ((BitVec.ofInt 32 s.numcells).toNat : Int) := by
  rw [toNat_ofInt32']
  have := h.load_int hm 2 (by simp [Ctx.regions]) (ncf s) rfl 0 (by simp [Ctx.regions])
  simpa [Ctx.regions, ncf] using this

theorem load_active (c : Nat) (hc : c < E.P.n) :
    Mem.loadInt m (E.active + BitVec.ofNat 64 (8 * (c / 64))) 8 = some ((s.active (c / 64)).toNat : Int) := by
  have := h.n_le
  exact h.load_word hm (c / 64) (by omega)

theorem mapped_hint : (Mem.loadInt m (E.A + 72#64) 4).isSome := by
  have := h.load_int hm 5 (by simp [Ctx.regions]) (hf s) rfl 0 (by simp [Ctx.regions])
  simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this
  rw [show E.A + 72#64 = E.A + 72 + BitVec.ofNat 64 (4 * 0) by simp, this]; rfl

end

theorem ofInt32_succ (x : Int) : BitVec.ofInt 32 x + 1 = BitVec.ofInt 32 (x + 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [show (1 : BitVec 32).toInt = 1 by decide]
  rw [Int.bmod_add_bmod]

theorem ofNat32_ofInt (c : Nat) : BitVec.ofNat 32 c = BitVec.ofInt 32 (c : Int) := (BitVec.ofInt_natCast ..).symm

/-! ## The fixed registers within a cell -/

/-- What stays fixed within a cell: the loop registers, the parked registers and DF. -/
structure Fix (E : Ctx) (v0 : Nat) (d : MachineData) : Prop where
  rdi : d.regs.rdi.toBitVec = E.A
  r10 : d.regs.r10.toBitVec = E.lab
  r11 : d.regs.r11.toBitVec = E.posp
  rbx : d.regs.rbx.toBitVec = E.count
  rdx : d.regs.rdx.toBitVec = (BitVec.ofInt 32 E.P.level).setWidth 64
  r12 : d.regs.r12.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * v0))
  r13 : d.regs.r13.toBitVec = top
  rsp : d.regs.rsp = E.s0.regs.rsp
  z : fixZ d.zmms = (vx E.s0.regs.rbx.toBitVec, vx E.s0.regs.rbp.toBitVec, vx E.s0.regs.r12.toBitVec,
    vx E.s0.regs.r13.toBitVec, vx E.s0.regs.r14.toBitVec, vx E.s0.regs.r15.toBitVec)
  df : d.df = E.s0.df

theorem Outer.fix {E : Ctx} {v0 : Nat} {st : St} {c pv : Nat} {d : MachineData} (O : Outer E v0 st c pv d) :
    Fix E v0 d := ⟨O.rdi, O.r10, O.r11, O.rbx, O.rdx, O.r12, O.r13, O.rsp, O.z, O.df⟩

theorem Fix.of_eq {E : Ctx} {v0 : Nat} {d d' : MachineData} (F : Fix E v0 d)
    (hr : fixRegs d'.regs = fixRegs d.regs) (hz : fixZ d'.zmms = fixZ d.zmms) (hdf : d'.df = d.df) :
    Fix E v0 d' := by
  simp only [fixRegs, Prod.mk.injEq] at hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hr
  exact ⟨by rw [e1]; exact F.rdi, by rw [e2]; exact F.r10, by rw [e3]; exact F.r11, by rw [e4]; exact F.rbx,
    by rw [e5]; exact F.rdx, by rw [e6]; exact F.r12, by rw [e7]; exact F.r13, by rw [e8]; exact F.rsp,
    by rw [hz]; exact F.z, by rw [hdf]; exact F.df⟩

theorem Fix.outer {E : Ctx} {v0 : Nat} {d : MachineData} (F : Fix E v0 d) (st : St) (c pv : Nat)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c) (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 pv)
    (h12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 st.longcode)) (himg : E.Img st d.dmem) :
    Outer E v0 st c pv d :=
  ⟨F.rdi, F.r10, F.r11, F.rbx, F.rdx, F.r12, F.r13, F.rsp, F.z, h8, hsi, h12, F.df, himg⟩

theorem sext_ofInt32 (x : Int) (h1 : 0 ≤ x) (h2 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).signExtend 64 = BitVec.ofNat 64 x.toNat := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, x = k := ⟨x.toNat, by omega⟩
  rw [BitVec.ofInt_natCast, signExtend_ofNat k (by omega), Int.toNat_natCast]

variable [Kraken.WellFormedLayout triv]

/-! ## The relink (instructions 110-115) -/

/-- The cell `[cell1, ·]` split at `c1`: `count[c1] = next`, `count[cell1] = c1`, `prev = c1`,
    `cell1 = next`, back to the loop head. -/
theorem link_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (S : St) (cell1 c1 : Nat) (d : MachineData)
    (F : Fix E v0 d) (hcell1 : cell1 < E.P.n) (hc1 : c1 < E.P.n)
    (hnext : (cell1 : Int) < S.count cell1) (hnext' : S.count cell1 < 2 ^ 31)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (h12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 S.longcode)) (himg : E.Img S d.dmem) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E v0 { S with count := upd (upd S.count c1 (S.count cell1)) cell1 c1 }
      (S.count cell1).toNat c1 d' → At 24 d' Q) : At 109 d Q := by
  have hn := h.n_lt
  have hx := load_count h himg cell1 hcell1
  have hm1 : (Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * c1)) 4).isSome := by
    rw [load_count h himg c1 hc1]; rfl
  refine At.seq (blk_link1 d E.count c1 cell1 (BitVec.ofInt 32 (S.count cell1)) F.rbx h8 hbp hx hm1) ?_
  intro d1 hr1 hz1 hm1' hdf1
  have himg1 := img_count h himg c1 hc1 (S.count cell1)
  rw [← hm1'] at himg1
  have hm2 : (Mem.loadInt d1.dmem (E.count + BitVec.ofNat 64 (4 * cell1)) 4).isSome := by
    rw [load_count h himg1 cell1 hcell1]; rfl
  refine At.seq (blk_link2 d1 E.count c1 cell1 (by omega) (by rw [hr1]; exact F.rbx) (by rw [hr1]; exact h8)
    (by rw [hr1]; exact hbp) hm2) ?_
  intro d2 hr2 hz2 hm2' hdf2
  have himg2 := img_count h himg1 cell1 hcell1 (c1 : Int)
  rw [← ofNat32_ofInt, ← hm2'] at himg2
  refine cont d2 (((F.of_eq (d' := d1) (by rw [hr1]; rfl) (by rw [hz1]) (by rw [hdf1])).of_eq
    (by rw [hr2]; rfl) (by rw [hz2]) (by rw [hdf2])).outer _ _ _ ?_ ?_ ?_ himg2)
  · rw [hr2, hr1]; simp only [UInt64.toBitVec_ofBitVec]; exact sext_ofInt32 _ (by omega) hnext'
  · rw [hr2]
  · rw [hz2, hz1]; exact h12

/-- The relinked state after the cell `[cell1, ·]` split at `c1`. -/
def linked (S : St) (cell1 c1 : Nat) : St :=
  { S with count := upd (upd S.count c1 (S.count cell1)) cell1 c1 }

/-! ## Adding a fragment to `active` (instructions 81-108) -/

/-- `ADDELEMENT(active, c)` and the new `hint`. -/
def act (S : St) (c : Nat) (hint : Int) : St := { S with active := addElt S.active c, hint := hint }

/-- From `.Laddc1` (instruction 96): `ADDELEMENT(active, c1)`, `hint = c1` if `c1 = cell2`, relink. -/
theorem act2_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (S : St) (cell1 cell2 c1 : Nat)
    (d : MachineData) (F : Fix E v0 d) (hcell1 : cell1 < E.P.n) (hc1 : c1 < E.P.n) (hcell2 : cell2 < E.P.n)
    (hnext : (cell1 : Int) < S.count cell1) (hnext' : S.count cell1 < 2 ^ 31)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (h14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell2)
    (h12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 S.longcode)) (himg : E.Img S d.dmem) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E v0 (linked (act S c1 (if (c1 : Int) = cell2 then c1 else S.hint)) cell1 c1)
      (S.count cell1).toNat c1 d' → At 24 d' Q) : At 96 d Q := by
  have hn := h.n_lt
  refine At.seq (blk_act2 d E.A E.active (S.active (c1 / 64)) c1 cell2 (by omega) (by omega) F.rdi hbp h14
    ((h.load_struct himg 40 8 (by omega)).trans h.p_active) (load_active h himg c1 hc1)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 := img_active h himg c1 hc1
  rw [← hm1] at himg1
  have F1 : Fix E v0 d1 := F.of_eq (by rw [hr1]; rfl) (by rw [hz1]) (by rw [hdf1])
  have h8' : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := by rw [hr1]; exact h8
  have hbp' : d1.regs.rbp.toBitVec = BitVec.ofNat 64 c1 := by rw [hr1]; exact hbp
  have h12' : d1.zmms.zmm12 = vx (BitVec.ofNat 64 S.longcode) := by rw [hz1]; exact h12
  by_cases he : c1 = cell2
  · rw [if_pos he]
    refine At.seq (blk_hint2 d1 E.A c1 (by omega) F1.rdi hbp' (mapped_hint h himg1)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 := img_hint h himg1 (c1 : Int)
    rw [← ofNat32_ofInt, ← hm2] at himg2
    have e : (if (c1 : Int) = cell2 then (c1 : Int) else S.hint) = c1 := by rw [if_pos (by omega)]
    rw [e] at cont
    exact link_path h (act S c1 c1) cell1 c1 d2 (F1.of_eq (by rw [hr2]) (by rw [hz2]) (by rw [hdf2])) hcell1 hc1 hnext hnext'
      (by rw [hr2]; exact h8') (by rw [hr2]; exact hbp') (by rw [hz2]; exact h12') himg2 Q cont
  · rw [if_neg he]
    have e : (if (c1 : Int) = cell2 then (c1 : Int) else S.hint) = S.hint := by rw [if_neg (by omega)]
    rw [e] at cont
    exact link_path h (act S c1 S.hint) cell1 c1 d1 F1 hcell1 hc1 hnext hnext' h8' hbp' h12' himg1 Q cont

/-- From instruction 91: `ADDELEMENT(active, cell1)`, `hint = cell1` if `c2 = cell1`, relink. -/
theorem act1_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (S : St) (cell1 c1 c2 : Nat)
    (d : MachineData) (F : Fix E v0 d) (hcell1 : cell1 < E.P.n) (hc1 : c1 < E.P.n) (hc2 : c2 < E.P.n)
    (hnext : (cell1 : Int) < S.count cell1) (hnext' : S.count cell1 < 2 ^ 31)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 c2)
    (hrax : d.regs.rax.toBitVec = bit cell1)
    (hr15 : d.regs.r15.toBitVec = E.active + BitVec.ofNat 64 (8 * (cell1 / 64)))
    (h12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 S.longcode)) (himg : E.Img S d.dmem) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E v0 (linked (act S cell1 (if (c2 : Int) = cell1 then cell1 else S.hint)) cell1 c1)
      (S.count cell1).toNat c1 d' → At 24 d' Q) : At 91 d Q := by
  have hn := h.n_lt
  refine At.seq (blk_act1add d _ (S.active (cell1 / 64)) cell1 c2 (by omega) (by omega) hr15 hrax h8 h9
    (load_active h himg cell1 hcell1)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 := img_active h himg cell1 hcell1
  rw [← hm1] at himg1
  have F1 : Fix E v0 d1 := F.of_eq (by rw [hr1]) (by rw [hz1]) (by rw [hdf1])
  have h8' : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := by rw [hr1]; exact h8
  have hbp' : d1.regs.rbp.toBitVec = BitVec.ofNat 64 c1 := by rw [hr1]; exact hbp
  have h12' : d1.zmms.zmm12 = vx (BitVec.ofNat 64 S.longcode) := by rw [hz1]; exact h12
  by_cases he : c2 = cell1
  · rw [if_pos he]
    refine At.seq (blk_hint1 d1 E.A cell1 (by omega) F1.rdi h8' (mapped_hint h himg1)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 := img_hint h himg1 (cell1 : Int)
    rw [← ofNat32_ofInt, ← hm2] at himg2
    have e : (if (c2 : Int) = cell1 then (cell1 : Int) else S.hint) = cell1 := by rw [if_pos (by omega)]
    rw [e] at cont
    exact link_path h (act S cell1 cell1) cell1 c1 d2 (F1.of_eq (by rw [hr2]) (by rw [hz2]) (by rw [hdf2])) hcell1 hc1 hnext hnext'
      (by rw [hr2]; exact h8') (by rw [hr2]; exact hbp') (by rw [hz2]; exact h12') himg2 Q cont
  · rw [if_neg he]
    have e : (if (c2 : Int) = cell1 then (cell1 : Int) else S.hint) = S.hint := by rw [if_neg (by omega)]
    rw [e] at cont
    exact link_path h (act S cell1 S.hint) cell1 c1 d1 F1 hcell1 hc1 hnext hnext' h8' hbp' h12' himg1 Q cont

/-! ## A cell that splits (instructions 66-115) -/

/-- `ptn[c2] = level`, `posp[cell1] = c2; posp[c1] = cell2`, the code and the count, as in
    `split`. -/
def marked (level : Int) (cell1 cell2 c1 c2 : Nat) (s : St) : St :=
  { s with ptn := upd s.ptn c2 level, posp := upd (upd s.posp cell1 c2) c1 cell2,
           longcode := mash s.longcode c2, numcells := s.numcells + 1 }

set_option maxRecDepth 20000 in
theorem split_path {E : Ctx} {lc : Nat} (h : E.Ok lc) {v0 : Nat} (s0 : St) (cell1 cell2 c1 c2 : Nat)
    (d : MachineData) (F : Fix E v0 d) (hcc2 : cell1 ≤ c2) (hc1 : c1 = c2 + 1) (hc1' : c1 ≤ cell2)
    (hcell2 : cell2 < E.P.n) (hnext : (cell1 : Int) < s0.count cell1) (hnext' : s0.count cell1 < 2 ^ 31)
    (hcode : s0.longcode < 32768)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 c1)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 c2) (h14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell2)
    (h12 : d.zmms.zmm12 = vx (BitVec.ofNat 64 s0.longcode)) (himg : E.Img s0 d.dmem) (Q : MachineState → Prop)
    (cont : ∀ d', Outer E v0 (linked (split E.P.level cell1 cell2 c1 c2 s0) cell1 c1)
      (s0.count cell1).toNat c1 d' → At 24 d' Q) : At 66 d Q := by
  have hn := h.n_lt
  have hsp : Splits cell1 cell2 (c1 : Int) (c2 : Int) := ⟨by omega, by omega⟩
  simp only [split, if_pos hsp, Int.toNat_natCast] at cont
  have himgp := img_ptn h himg c2 (by omega) E.P.level
  have himgq := img_posp h himgp cell1 (by omega) (c2 : Int)
  have himgr := img_posp h himgq c1 (by omega) (cell2 : Int)
  rw [← ofNat32_ofInt] at himgq
  rw [← ofNat32_ofInt, ← ofNat32_ofInt] at himgr
  have himg3 : E.Img { s0 with ptn := upd s0.ptn c2 E.P.level, posp := upd (upd s0.posp cell1 c2) c1 cell2 }
      (splitMem d.dmem E.ptn E.posp (BitVec.ofInt 32 E.P.level) c1 c2 cell1 cell2) := himgr
  have h16 := (h.load_struct himg 16 8 (by omega)).trans h.p_ptn
  have h24 := (h.load_struct himg3 24 8 (by omega)).trans h.p_nc
  have hy := load_nc h himg3
  have hmp : (Mem.loadInt d.dmem (E.ptn + BitVec.ofNat 64 (4 * c2)) 4).isSome := by
    rw [load_ptn h himg c2 (by omega)]; rfl
  have hmq := load_posp h himgp cell1 (by omega)
  have hmr := load_posp h himgq c1 (by omega)
  refine At.seq (blk_split d E.A E.ptn E.posp E.nc (BitVec.ofInt 32 E.P.level) (BitVec.ofInt 32 s0.numcells)
    c1 c2 cell1 cell2 s0.longcode (by omega) (by omega) (by omega) (by omega) (by omega) F.rdi F.r11 h9 hbp h8
    h14 F.rdx h12 h16 hmp (by rw [hmq]; rfl) (by rw [hmr]; rfl) h24 hy) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 := img_nc h himg3 (s0.numcells + 1)
  rw [← ofInt32_succ, ← hm1] at himg1
  -- the state after `ptn[c2] = level`, the `posp` stores, the code and the count
  let S1 : St := marked E.P.level cell1 cell2 c1 c2 s0
  have himgS : E.Img S1 d1.dmem := himg1
  have F1 : Fix E v0 d1 := F.of_eq (by rw [hr1]; rfl) (by rw [hz1]; rfl) (by rw [hdf1])
  have h8' : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := by rw [hr1]; exact h8
  have hbp' : d1.regs.rbp.toBitVec = BitVec.ofNat 64 c1 := by rw [hr1]; exact hbp
  have h9' : d1.regs.r9.toBitVec = BitVec.ofNat 64 c2 := by rw [hr1]; exact h9
  have h14' : d1.regs.r14.toBitVec = BitVec.ofNat 64 cell2 := by rw [hr1]; exact h14
  have h12' : d1.zmms.zmm12 = vx (BitVec.ofNat 64 S1.longcode) := by rw [hz1]; rfl
  by_cases hge : cell1 + cell2 ≤ c2 + c1
  · rw [if_pos hge]
    have hd : decide ((c2 : Int) - cell1 ≥ cell2 - c1) = true := decide_eq_true (by omega)
    simp only [hd, Bool.or_true, ↓reduceIte] at cont
    exact act2_path h S1 cell1 cell2 c1 d1 F1 (by omega) (by omega) hcell2 hnext hnext' h8' hbp' h14' h12' himgS
      Q cont
  · rw [if_neg hge]
    have hd : decide ((c2 : Int) - cell1 ≥ cell2 - c1) = false := decide_eq_false (by omega)
    simp only [hd, Bool.or_false] at cont
    refine At.seq (blk_act1 d1 E.A E.active (s0.active (cell1 / 64)) cell1 (by omega) F1.rdi h8'
      ((h.load_struct himgS 40 8 (by omega)).trans h.p_active) (load_active h himgS cell1 (by omega))) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have F2 : Fix E v0 d2 := F1.of_eq (by rw [hr2]; rfl) (by rw [hz2]) (by rw [hdf2])
    have himg2 : E.Img S1 d2.dmem := by rw [hm2]; exact himgS
    by_cases hb : s0.active (cell1 / 64) &&& bit cell1 = 0#64
    · rw [if_pos hb]
      have hi : isElt s0.active cell1 = false := by simp [isElt, hb]
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at cont
      exact act1_path h S1 cell1 c1 c2 d2 F2 (by omega) (by omega) (by omega) hnext hnext'
        (by rw [hr2]; exact h8') (by rw [hr2]; exact hbp') (by rw [hr2]; exact h9') (by rw [hr2])
        (by rw [hr2]) (by rw [hz2]; exact h12') himg2 Q cont
    · rw [if_neg hb]
      have hi : isElt s0.active cell1 = true := by simp only [isElt, bne_iff_ne, ne_eq]; exact hb
      simp only [hi, Bool.true_or, ↓reduceIte] at cont
      exact act2_path h S1 cell1 cell2 c1 d2 F2 (by omega) (by omega) hcell2 hnext hnext'
        (by rw [hr2]; exact h8') (by rw [hr2]; exact hbp') (by rw [hr2]; exact h14') (by rw [hz2]; exact h12')
        himg2 Q cont

end NautyVerified.Hybrid.TrivAsm
