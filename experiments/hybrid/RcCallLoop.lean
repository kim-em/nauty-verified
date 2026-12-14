import RcEntry

/-!
# The inner calls inside the main loop

`call_cells_loop` (instruction 232) and `call_triv_loop` (172) are `call_cells` and `call_triv`
with every hypothesis of the callee contract discharged inside the main loop: the memory at the
call is the set-up's stores (`cellsSet`, `trivSet`, from `blk_cells`, `blk_triv`) on a memory `m`
that is a fine loop frame of the memory at the first `.Lloop` (`proMem`, the prologue's
`innerMem`). The callee's regions are the areas themselves with the bytes of the pushed memory
(`selfR pm L.cellsSh`, `selfR pm L.trivSh`); the callee's `hint` (and `maxpos`) region is a
field of the inner struct (`Lay.areaW`, area 1 replaced by the field).

The continuation gets the callee's conclusion and, since the callee's encoding gives the
graph's bytes back unchanged (`cells_out0`, `triv_out0`), the frame `Frame L.LoopV proMem d`:
the graph (area 2) is not written (`frame_keep0`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-! ## Sub-areas -/

/-- `x`'s bytes are among `y`'s. -/
def Within (x y : BitVec 64 × Nat) : Prop := ∀ a, Inside x.1 x.2 a → Inside y.1 y.2 a

theorem Sep.within {x y x' y' : BitVec 64 × Nat} (h : Sep x y) (hx : Within x' x) (hy : Within y' y) :
    Sep x' y' := fun a h1 h2 => h a (hx a h1) (hy a h2)

theorem within_refl (x : BitVec 64 × Nat) : Within x x := fun _ h => h

/-- A field range of a struct within a larger one. -/
theorem within_off (A : BitVec 64) (o w p v : Nat) (h1 : p ≤ o) (h2 : o + w ≤ p + v) (h4 : p + v < 2 ^ 63) :
    Within (A + BitVec.ofNat 64 o, w) (A + BitVec.ofNat 64 p, v) := by
  intro a ha
  simp only [Inside] at ha ⊢
  have e : a - (A + BitVec.ofNat 64 p) = (a - (A + BitVec.ofNat 64 o)) + BitVec.ofNat 64 (o - p) := by
    rw [show BitVec.ofNat 64 o = BitVec.ofNat 64 (o - p) + BitVec.ofNat 64 p by
      rw [← BitVec.ofNat_add]; congr 1; omega]
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Disjoint field ranges of a struct. -/
theorem sep_off (A : BitVec 64) (o1 w1 o2 w2 : Nat) (h : o1 + w1 ≤ o2 ∨ o2 + w2 ≤ o1)
    (h1 : o1 + w1 < 2 ^ 63) (h2 : o2 + w2 < 2 ^ 63) :
    Sep (A + BitVec.ofNat 64 o1, w1) (A + BitVec.ofNat 64 o2, w2) := by
  intro a ha hb
  simp only [Inside] at ha hb
  have e : a - (A + BitVec.ofNat 64 o2) = (a - (A + BitVec.ofNat 64 o1)) +
      (BitVec.ofNat 64 o1 - BitVec.ofNat 64 o2) := by bv_omega
  rw [e] at hb
  generalize a - (A + BitVec.ofNat 64 o1) = t at ha hb
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hb
  omega

/-- The areas with area 1 replaced by `x`. -/
def Lay.areaW (L : Lay) (x : BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat := if i = 1 then x else L.area i

theorem Lay.Ok.sepW {L : Lay} (h : L.Ok) {x : BitVec 64 × Nat} (hx : Within x (L.area 1)) {i j : Nat}
    (hij : i ≠ j) : Sep (L.areaW x i) (L.areaW x j) := by
  unfold Lay.areaW
  split <;> split
  · omega
  · rename_i hi _; subst hi; exact (h.sep' hij).within hx (within_refl _)
  · rename_i hj; subst hj; exact (h.sep' hij).within (within_refl _) hx
  · exact h.sep' hij

theorem Lay.Ok.pairwiseW {L : Lay} (h : L.Ok) {x : BitVec 64 × Nat} (hx : Within x (L.area 1))
    {idx : List Nat} (hnd : idx.Nodup) : (idx.map (L.areaW x)).Pairwise Sep :=
  List.pairwise_map.mpr (hnd.imp fun hij => h.sepW hx hij)

theorem selfR_apart (m : DataMem) {shapes : List (BitVec 64 × Nat)} (h : shapes.Pairwise Sep) :
    (selfR m shapes).Pairwise Apart := by
  unfold selfR
  exact List.pairwise_map.mpr (h.imp fun h' => h')

theorem mem_selfR {m : DataMem} {shapes : List (BitVec 64 × Nat)} {r : Region} (hr : r ∈ selfR m shapes) :
    ∃ x ∈ shapes, r.1 = x.1 ∧ r.2.1 = x.2 := by
  unfold selfR at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact ⟨x, hx, rfl, rfl⟩

theorem Mapped.sub {m : DataMem} {b : BitVec 64} {len : Nat} (h : Mapped m b len) (o w : Nat)
    (hw : o + w ≤ len) : Mapped m (b + BitVec.ofNat 64 o) w := by
  intro t ht
  have := h (o + t) (by omega)
  rwa [← add_ofNat_ofNat] at this

theorem Lay.Mapd.areaW {L : Lay} {m : DataMem} (hm : L.Mapd m) (o w : Nat) (h1 : 88 ≤ o) (h2 : o + w ≤ 416)
    {i : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ 12) :
    Mapped m (L.areaW (L.A + BitVec.ofNat 64 o, w) i).1 (L.areaW (L.A + BitVec.ofNat 64 o, w) i).2 := by
  unfold Lay.areaW
  split
  · rename_i e; subst e
    have := (hm 1 (by decide) (by decide)).sub (o - 88) w (by simp; omega)
    simp only [Lay.area1] at this
    rwa [show L.A + 88#64 + BitVec.ofNat 64 (o - 88) = L.A + BitVec.ofNat 64 o by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
  · exact hm i hi1 hi2

/-! ## The callee's conclusion as a frame -/

theorem mem_written {R : List Region} {outs : List (List Nat)} {r : Region} (hr : r ∈ written R outs) :
    ∃ r' ∈ R, r.1 = r'.1 ∧ r.2.1 = r'.2.1 := by
  simp only [written, List.mem_map] at hr
  obtain ⟨⟨r', o⟩, hz, rfl⟩ := hr
  exact ⟨r', List.of_mem_zip hz |>.1, rfl, rfl⟩

/-- A callee that gives its first region's bytes back writes only the other regions. -/
theorem frame_keep0 {pm d : DataMem} {x0 : BitVec 64 × Nat} {xs : List (BitVec 64 × Nat)}
    {os : List (List Nat)}
    (hd : Holds d (view (written (selfR pm (x0 :: xs))
      (regionBytes (x0.1, x0.2, fun j => (pm[x0.1 + BitVec.ofNat 64 j]?).getD 0) :: os)) (pm[·]?)))
    (hm0 : Mapped pm x0.1 x0.2) :
    Frame (fun a => ∃ x ∈ xs, Inside x.1 x.2 a) pm d := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [hd a]
    simp only [selfR, List.map_cons, written, List.zip_cons_cons, view]
    split
    · rename_i hin
      rw [regionBytes_getD' _ hin, UInt8.ofNat_toNat]
      have hmem := hm0 _ hin
      dsimp only
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, show x0.1 + (a - x0.1) = a by bv_omega] at hmem ⊢
      rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at hmem
      cases e : pm[a]? with
      | none => rw [e] at hmem; cases hmem
      | some v => rfl
    · rw [view_outside]
      intro r hr hin
      obtain ⟨r', hr', e1, e2⟩ := mem_written hr
      obtain ⟨x, hx, e3, e4⟩ := mem_selfR hr'
      exact ha ⟨x, hx, by rw [← e3, ← e4, ← e1, ← e2]; exact hin⟩
  · rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hd a]
    exact view_isSome _ ((Std.ExtHashMap.mem_iff_isSome_getElem? ..).mp ha)

/-- `refine_cells` gives the graph's bytes back. -/
theorem cells_out0 {lv m n wlo wn lc : Int} {ins : List (List Nat)} {lc' : Nat} {outs : List (List Nat)}
    (h : RefineCells.onBytes lv m n wlo wn lc ins = some (lc', outs)) : ∃ os, outs = ins.getD 0 [] :: os := by
  unfold RefineCells.onBytes at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨s', -, -, rfl⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-- `refine_trivial` gives the graph's bytes back. -/
theorem triv_out0 {lv m n sp lc : Int} {ins : List (List Nat)} {lc' : Nat} {outs : List (List Nat)}
    (h : RefineTrivial.onBytes lv m n sp lc ins = some (lc', outs)) : ∃ os, outs = ins.getD 0 [] :: os := by
  unfold RefineTrivial.onBytes at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨s', -, -, rfl⟩ := h
    exact ⟨_, rfl⟩
  · cases h

/-! ## The loop's memories -/

/-- The memory at the first `.Lloop`: the prologue's `innerMem` on `m1`. -/
def proMem (m1 : DataMem) (L : Lay) (lv mm : BitVec 32) : DataMem :=
  innerMem m1 L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP lv mm L.n

/-- The cells call's set-up stores (instructions 217-231). -/
def cellsSet (m : DataMem) (A : BitVec 64) (wlo wn hh mp : BitVec 32) (lc : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m
    (A + 300#64) 4 wlo.toInt) (A + 304#64) 4 wn.toInt) (A + 308#64) 4 hh.toInt) (A + 312#64) 4 mp.toInt)
    (A + 320#64) 8 lc.toInt

/-- The trivial call's set-up stores (instructions 167-171). -/
def trivSet (m : DataMem) (A : BitVec 64) (sp hh : BitVec 32) (lc : BitVec 64) : DataMem :=
  Mem.storeInt (Mem.storeInt (Mem.storeInt m (A + 396#64) 4 sp.toInt) (A + 400#64) 4 hh.toInt) (A + 408#64) 8 lc.toInt

/-- `refine_cells`'s regions: the graph, `lab`, `ptn`, `*numcells`, `count`, `active`, `workset`,
    `bucket`, `workperm`, the cells struct's `hint`/`maxpos` and `posp`. -/
def cellsIdx : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 11]
def Lay.cellsSh (L : Lay) : List (BitVec 64 × Nat) := cellsIdx.map (L.areaW (L.A + 308#64, 8))

/-- `refine_trivial`'s regions: the graph, `lab`, `ptn`, `*numcells`, `count`, `active`, the triv
    struct's `hint` and `posp`. -/
def trivIdx : List Nat := [2, 3, 4, 5, 6, 7, 1, 11]
def Lay.trivSh (L : Lay) : List (BitVec 64 × Nat) := trivIdx.map (L.areaW (L.A + 400#64, 4))

theorem toInt_ofNat32 (x : Nat) (h : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- A load in the scratch misses a store into the return slot. -/
theorem Lay.Ok.slot_load {L : Lay} (h : L.Ok) (m : DataMem) (v : Int) (o w : Nat) (h1 : 88 ≤ o) (h2 : o + w ≤ 416) :
    Mem.loadInt (Mem.storeInt m L.RSP 8 v) (L.A + BitVec.ofNat 64 o) w = Mem.loadInt m (L.A + BitVec.ofNat 64 o) w :=
  (h.frame_slot (S := [12]) (by decide) m v).load fun j hj => h.notIn (j := 1) (by decide) (by
    have := h.inScr (S := [1]) (by decide) o j h1 (by omega)
    obtain ⟨i, hi, hin⟩ := this
    simp only [List.mem_singleton] at hi; subst hi; exact hin)

theorem within_scr (L : Lay) (o w : Nat) (h1 : 88 ≤ o) (h2 : o + w ≤ 416) :
    Within (L.A + BitVec.ofNat 64 o, w) (L.area 1) := by
  rw [Lay.area1]; exact within_off L.A o w 88 328 h1 (by omega) (by omega)

theorem areaW_ne (L : Lay) (x : BitVec 64 × Nat) {i : Nat} (h : i ≠ 1) : L.areaW x i = L.area i := by
  unfold Lay.areaW; rw [if_neg h]

theorem areaW_one (L : Lay) (x : BitVec 64 × Nat) : L.areaW x 1 = x := by
  unfold Lay.areaW; rw [if_pos rfl]

theorem Lay.Ok.lenW {L : Lay} (h : L.Ok) {x : BitVec 64 × Nat} (hx : x.2 < 2 ^ 63) (i : Nat) :
    (L.areaW x i).2 < 2 ^ 63 := by
  unfold Lay.areaW; split
  · exact hx
  · exact h.len_lt i

theorem Lay.Ok.slotW {L : Lay} (h : L.Ok) {x : BitVec 64 × Nat} (hx : Within x (L.area 1)) {i : Nat}
    (hi : i ≠ 12) (a : BitVec 64) (ha : Inside (L.areaW x i).1 (L.areaW x i).2 a) : 8 ≤ (a - L.RSP).toNat := by
  have := h.sepW hx hi a ha
  rw [areaW_ne L x (by decide)] at this
  simp only [Lay.area12, Inside] at this
  omega

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- `call refine_cells` (232) inside the main loop: the contract's hypotheses from the loop frame.
    The continuation also gets the fine loop frame of the returned memory. -/
theorem call_cells_loop (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 m : DataMem) (lv mm wlo wn hh mp : BitVec 32) (lc : BitVec 64) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) m)
    (hdm : s.dmem = cellsSet m L.A wlo wn hh mp lc)
    (hrsp : s.regs.rsp.toBitVec = L.RSP + 8#64) (hrdi : s.regs.rdi.toBitVec = L.A + 216#64)
    (lc' : Nat) (outs : List (List Nat))
    (hon : RefineCells.onBytes lv.toInt mm.toInt (BitVec.ofNat 32 L.n).toInt wlo.toInt wn.toInt lc.toInt
      ((selfR (pushed s 232).dmem L.cellsSh).map regionBytes) = some (lc', outs))
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 lc' → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      Holds d.dmem (view (written (selfR (pushed s 232).dmem L.cellsSh) outs) ((pushed s 232).dmem[·]?)) →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 233 d P) :
    At 232 s P := by
  have hn := h.n_lt; have hm' := h.m_lt'
  have ers : s.regs.rsp.toBitVec - 8 = L.RSP := by rw [hrsp]; bv_omega
  obtain ⟨v, epm⟩ : ∃ v, (pushed s 232).dmem = Mem.storeInt s.dmem L.RSP 8 v :=
    ⟨_, by simp only [pushed]; rw [ers]⟩
  have fS : Frame L.LoopV (proMem m1 L lv mm) s.dmem := by
    rw [hdm]; exact hf.trans (frame_cells_vary L m _ _ _ _ _)
  have fP : Frame L.LoopV (proMem m1 L lv mm) (pushed s 232).dmem := by
    rw [epm]
    exact fS.trans ((h.frame_slot (S := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by decide) _ v).mono fun a ha => .inl ha)
  have mP := hmap.frame fP
  have cst : ∀ o w, (216 ≤ o ∧ o + w ≤ 300) → Mem.loadInt (pushed s 232).dmem (L.A + BitVec.ofNat 64 o) w =
      Mem.loadInt (proMem m1 L lv mm) (L.A + BitVec.ofNat 64 o) w := fun o w hw => h.loopV_const fP o w (.inl hw)
  obtain ⟨⟨c216, c224, c232, c240, c248, c256, c264, c272, c280, c288, c292, c296⟩, -⟩ :=
    inner_loads m1 L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP lv mm L.n
  have vld : ∀ o w, 88 ≤ o → o + w ≤ 416 → Mem.loadInt (pushed s 232).dmem (L.A + BitVec.ofNat 64 o) w =
      Mem.loadInt (cellsSet m L.A wlo wn hh mp lc) (L.A + BitVec.ofNat 64 o) w := by
    intro o w h1 h2; rw [epm, h.slot_load _ _ o w h1 h2, hdm]
  have v300 : Mem.loadInt (cellsSet m L.A wlo wn hh mp lc) (L.A + 300#64) 4 = some (wlo.toNat : Int) := by
    unfold cellsSet; simp (disch := decide) only [load_store_off, load_store_self32]
  have v304 : Mem.loadInt (cellsSet m L.A wlo wn hh mp lc) (L.A + 304#64) 4 = some (wn.toNat : Int) := by
    unfold cellsSet; simp (disch := decide) only [load_store_off, load_store_self32]
  have v320 : Mem.loadInt (cellsSet m L.A wlo wn hh mp lc) (L.A + 320#64) 8 = some (lc.toNat : Int) := by
    unfold cellsSet; simp (disch := decide) only [load_store_self]
  have hxw : Within (L.A + 308#64, 8) (L.area 1) := within_scr L 308 8 (by decide) (by decide)
  have memI : ∀ r ∈ selfR (pushed s 232).dmem L.cellsSh, ∃ i ∈ cellsIdx,
      r.1 = (L.areaW (L.A + 308#64, 8) i).1 ∧ r.2.1 = (L.areaW (L.A + 308#64, 8) i).2 := by
    intro r hr
    obtain ⟨x, hx, e1, e2⟩ := mem_selfR hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, hi, e1, e2⟩
  refine call_cells s P (L.A + 216#64) (selfR (pushed s 232).dmem L.cellsSh) lv mm (BitVec.ofNat 32 L.n)
    wlo wn lc lc' outs ?_ hrdi rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hon ?_
  · -- the slot
    rw [ers]
    have := ((hmap.frame fS) 12 (by decide) (by decide)).load 0 8 (by simp)
    simpa using this
  · -- the pointers
    intro k hk
    rw [add_ofNat_ofNat, cst _ _ (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c216
    · exact c224
    · exact c232
    · exact c240
    · exact c248
    · exact c256
    · exact c264
    · exact c272
    · exact c280
  · show L.A + 308#64 = L.A + 216#64 + 92
    rw [BitVec.add_assoc]; rfl
  · show L.PP = L.BK + _
    rw [toInt_ofNat32 _ (by omega), Int.toNat_natCast]; rfl
  · rw [show L.A + 216#64 + 72 = L.A + BitVec.ofNat 64 288 by bv_omega, cst _ _ (by omega)]; exact c288
  · rw [show L.A + 216#64 + 76 = L.A + BitVec.ofNat 64 292 by bv_omega, cst _ _ (by omega)]; exact c292
  · rw [show L.A + 216#64 + 80 = L.A + BitVec.ofNat 64 296 by bv_omega, cst _ _ (by omega)]; exact c296
  · rw [show L.A + 216#64 + 84 = L.A + BitVec.ofNat 64 300 by bv_omega, vld _ _ (by omega) (by omega)]; exact v300
  · rw [show L.A + 216#64 + 88 = L.A + BitVec.ofNat 64 304 by bv_omega, vld _ _ (by omega) (by omega)]; exact v304
  · rw [show L.A + 216#64 + 104 = L.A + BitVec.ofNat 64 320 by bv_omega, vld _ _ (by omega) (by omega)]; exact v320
  · rw [hmm, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), Int.toNat_natCast, Int.toNat_natCast]; rfl
  · apply holds_self
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp only [cellsIdx, List.mem_cons, List.not_mem_nil, or_false] at hi
    exact mP.areaW 308 8 (by decide) (by decide) (by omega) (by omega)
  · exact selfR_apart _ (h.pairwiseW hxw (by decide))
  · intro r hr a ha
    obtain ⟨i, hi, e1, e2⟩ := memI r hr
    rw [e1, e2] at ha
    rw [show L.A + 216#64 + 104 = L.A + BitVec.ofNat 64 320 by bv_omega]
    by_cases hi1 : i = 1
    · subst hi1
      rw [areaW_one] at ha
      exact ⟨sep_off L.A 308 8 216 92 (by omega) (by omega) (by omega) a ha,
        sep_off L.A 308 8 320 8 (by omega) (by omega) (by omega) a ha⟩
    · rw [areaW_ne L _ hi1] at ha
      exact ⟨fun hin => h.sep' hi1 a ha (within_scr L 216 92 (by omega) (by omega) a hin),
        fun hin => h.sep' hi1 a ha (within_scr L 320 8 (by omega) (by omega) a hin)⟩
  · intro r hr a ha
    obtain ⟨i, hi, e1, e2⟩ := memI r hr
    rw [e1, e2] at ha
    rw [ers]
    exact h.slotW hxw (by simp only [cellsIdx, List.mem_cons, List.not_mem_nil, or_false] at hi; omega) a ha
  · intro r hr
    obtain ⟨i, hi, -, e2⟩ := memI r hr
    rw [e2]; exact h.lenW (show (8 : Nat) < 2 ^ 63 by decide) i
  · intro d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd
    refine hk d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd ?_
    obtain ⟨os, rfl⟩ := cells_out0 hon
    have f0 := frame_keep0 (pm := (pushed s 232).dmem) (x0 := L.areaW (L.A + 308#64, 8) 2)
      (xs := [3, 4, 5, 6, 7, 8, 9, 10, 1, 11].map (L.areaW (L.A + 308#64, 8))) (os := os) hd
      (mP.areaW 308 8 (by decide) (by decide) (by decide) (by decide))
    refine fP.trans (f0.mono fun a ⟨x, hx, hin⟩ => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases hi1 : i = 1
    · subst hi1
      rw [areaW_one] at hin
      exact .inr (.inl (within_off L.A 308 8 300 28 (by omega) (by omega) (by omega) a hin))
    · rw [areaW_ne L _ hi1] at hin
      exact .inl ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hin⟩

set_option maxHeartbeats 1000000 in
/-- `call refine_trivial` (172) inside the main loop: the contract's hypotheses from the loop frame.
    The continuation also gets the fine loop frame of the returned memory. -/
theorem call_triv_loop (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 m : DataMem) (lv mm sp hh : BitVec 32) (lc : BitVec 64) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) m)
    (hdm : s.dmem = trivSet m L.A sp hh lc)
    (hrsp : s.regs.rsp.toBitVec = L.RSP + 8#64) (hrdi : s.regs.rdi.toBitVec = L.A + 328#64)
    (lc' : Nat) (outs : List (List Nat))
    (hon : RefineTrivial.onBytes lv.toInt mm.toInt (BitVec.ofNat 32 L.n).toInt sp.toInt lc.toInt
      ((selfR (pushed s 172).dmem L.trivSh).map regionBytes) = some (lc', outs))
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 lc' → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      Holds d.dmem (view (written (selfR (pushed s 172).dmem L.trivSh) outs) ((pushed s 172).dmem[·]?)) →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 173 d P) :
    At 172 s P := by
  have hn := h.n_lt; have hm' := h.m_lt'
  have ers : s.regs.rsp.toBitVec - 8 = L.RSP := by rw [hrsp]; bv_omega
  obtain ⟨v, epm⟩ : ∃ v, (pushed s 172).dmem = Mem.storeInt s.dmem L.RSP 8 v :=
    ⟨_, by simp only [pushed]; rw [ers]⟩
  have fS : Frame L.LoopV (proMem m1 L lv mm) s.dmem := by
    rw [hdm]; exact hf.trans (frame_triv_vary L m _ _ _)
  have fP : Frame L.LoopV (proMem m1 L lv mm) (pushed s 172).dmem := by
    rw [epm]
    exact fS.trans ((h.frame_slot (S := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by decide) _ v).mono fun a ha => .inl ha)
  have mP := hmap.frame fP
  have cst : ∀ o w, (328 ≤ o ∧ o + w ≤ 396) → Mem.loadInt (pushed s 172).dmem (L.A + BitVec.ofNat 64 o) w =
      Mem.loadInt (proMem m1 L lv mm) (L.A + BitVec.ofNat 64 o) w := fun o w hw => h.loopV_const fP o w (.inr hw)
  obtain ⟨-, ⟨c328, c336, c344, c352, c360, c368, c376, c384, c388, c392⟩⟩ :=
    inner_loads m1 L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP lv mm L.n
  have vld : ∀ o w, 88 ≤ o → o + w ≤ 416 → Mem.loadInt (pushed s 172).dmem (L.A + BitVec.ofNat 64 o) w =
      Mem.loadInt (trivSet m L.A sp hh lc) (L.A + BitVec.ofNat 64 o) w := by
    intro o w h1 h2; rw [epm, h.slot_load _ _ o w h1 h2, hdm]
  have v396 : Mem.loadInt (trivSet m L.A sp hh lc) (L.A + 396#64) 4 = some (sp.toNat : Int) := by
    unfold trivSet; simp (disch := decide) only [load_store_off, load_store_self32]
  have v408 : Mem.loadInt (trivSet m L.A sp hh lc) (L.A + 408#64) 8 = some (lc.toNat : Int) := by
    unfold trivSet; simp (disch := decide) only [load_store_self]
  have hxw : Within (L.A + 400#64, 4) (L.area 1) := within_scr L 400 4 (by decide) (by decide)
  have memI : ∀ r ∈ selfR (pushed s 172).dmem L.trivSh, ∃ i ∈ trivIdx,
      r.1 = (L.areaW (L.A + 400#64, 4) i).1 ∧ r.2.1 = (L.areaW (L.A + 400#64, 4) i).2 := by
    intro r hr
    obtain ⟨x, hx, e1, e2⟩ := mem_selfR hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, hi, e1, e2⟩
  refine call_triv s P (L.A + 328#64) (selfR (pushed s 172).dmem L.trivSh) lv mm (BitVec.ofNat 32 L.n)
    sp lc L.BK lc' outs ?_ hrdi rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hon ?_
  · -- the slot
    rw [ers]
    have := ((hmap.frame fS) 12 (by decide) (by decide)).load 0 8 (by simp)
    simpa using this
  · -- the pointers
    intro k hk
    rw [add_ofNat_ofNat, cst _ _ (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c328
    · exact c336
    · exact c344
    · exact c352
    · exact c360
    · exact c368
  · show L.A + 400#64 = L.A + 328#64 + 72
    rw [BitVec.add_assoc]; rfl
  · rw [show L.A + 328#64 + 48 = L.A + BitVec.ofNat 64 376 by bv_omega, cst _ _ (by omega)]; exact c376
  · show L.PP = L.BK + _
    rw [toInt_ofNat32 _ (by omega), Int.toNat_natCast]; rfl
  · rw [show L.A + 328#64 + 56 = L.A + BitVec.ofNat 64 384 by bv_omega, cst _ _ (by omega)]; exact c384
  · rw [show L.A + 328#64 + 60 = L.A + BitVec.ofNat 64 388 by bv_omega, cst _ _ (by omega)]; exact c388
  · rw [show L.A + 328#64 + 64 = L.A + BitVec.ofNat 64 392 by bv_omega, cst _ _ (by omega)]; exact c392
  · rw [show L.A + 328#64 + 68 = L.A + BitVec.ofNat 64 396 by bv_omega, vld _ _ (by omega) (by omega)]; exact v396
  · rw [show L.A + 328#64 + 80 = L.A + BitVec.ofNat 64 408 by bv_omega, vld _ _ (by omega) (by omega)]; exact v408
  · rw [hmm, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), Int.toNat_natCast, Int.toNat_natCast]; rfl
  · apply holds_self
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp only [trivIdx, List.mem_cons, List.not_mem_nil, or_false] at hi
    exact mP.areaW 400 4 (by decide) (by decide) (by omega) (by omega)
  · exact selfR_apart _ (h.pairwiseW hxw (by decide))
  · intro r hr a ha
    obtain ⟨i, hi, e1, e2⟩ := memI r hr
    rw [e1, e2] at ha
    rw [show L.A + 328#64 + 80 = L.A + BitVec.ofNat 64 408 by bv_omega]
    by_cases hi1 : i = 1
    · subst hi1
      rw [areaW_one] at ha
      exact ⟨sep_off L.A 400 4 328 72 (by omega) (by omega) (by omega) a ha,
        sep_off L.A 400 4 408 8 (by omega) (by omega) (by omega) a ha⟩
    · rw [areaW_ne L _ hi1] at ha
      exact ⟨fun hin => h.sep' hi1 a ha (within_scr L 328 72 (by omega) (by omega) a hin),
        fun hin => h.sep' hi1 a ha (within_scr L 408 8 (by omega) (by omega) a hin)⟩
  · intro r hr a ha
    obtain ⟨i, hi, e1, e2⟩ := memI r hr
    rw [e1, e2] at ha
    rw [ers]
    exact h.slotW hxw (by simp only [trivIdx, List.mem_cons, List.not_mem_nil, or_false] at hi; omega) a ha
  · intro r hr
    obtain ⟨i, hi, -, e2⟩ := memI r hr
    rw [e2]; exact h.lenW (show (4 : Nat) < 2 ^ 63 by decide) i
  · intro d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd
    refine hk d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd ?_
    obtain ⟨os, rfl⟩ := triv_out0 hon
    have f0 := frame_keep0 (pm := (pushed s 172).dmem) (x0 := L.areaW (L.A + 400#64, 4) 2)
      (xs := [3, 4, 5, 6, 7, 1, 11].map (L.areaW (L.A + 400#64, 4))) (os := os) hd
      (mP.areaW 400 4 (by decide) (by decide) (by decide) (by decide))
    refine fP.trans (f0.mono fun a ⟨x, hx, hin⟩ => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    by_cases hi1 : i = 1
    · subst hi1
      rw [areaW_one] at hin
      exact .inr (.inr (within_off L.A 400 4 396 20 (by omega) (by omega) (by omega) a hin))
    · rw [areaW_ne L _ hi1] at hin
      exact .inl ⟨i, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hin⟩

end NautyVerified.Hybrid.RcAsm
