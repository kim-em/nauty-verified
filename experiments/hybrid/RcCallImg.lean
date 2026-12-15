import RcCallLoop

/-!
# The inner calls on region images

`Img m x bs`: the bytes of memory `m` at shape `x` are `bs`. When the memory at a call holds
the images of the callee's encoding of a state (`cellsIns P st`, `trivIns P st`), the callee's
regions read as that encoding (`selfR_bytes`), so its `onBytes` is the model's `run` on the
normalized state (`RcNorm`). `call_cells_img` / `call_triv_img`: from the call (264 / 172) to the
continuation (265 / 173), which gets the images of the new state's encoding (`img_written`),
the callee's frame (only its regions change) and the fine loop frame.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.Proofs.RefineCells (ints_lt words_lt intBytes_lt)
set_option linter.deprecated false

/-- The bytes of `m` at shape `x` are `bs`. -/
def Img (m : DataMem) (x : BitVec 64 × Nat) (bs : List Nat) : Prop :=
  ∀ j < x.2, m[x.1 + BitVec.ofNat 64 j]? = some (UInt8.ofNat (bs.getD j 0))

/-- An image survives a frame that misses it. -/
theorem Img.frame {X : BitVec 64 → Prop} {m m' : DataMem} {x : BitVec 64 × Nat} {bs : List Nat}
    (h : Img m x bs) (hf : Frame X m m') (hx : ∀ a, Inside x.1 x.2 a → ¬ X a) (hl : x.2 ≤ 2 ^ 64) :
    Img m' x bs := fun j hj => by
  rw [hf.out _ (hx _ (inside_ofNat _ _ _ hj hl))]; exact h j hj

theorem selfR_length (m : DataMem) (sh : List (BitVec 64 × Nat)) : (selfR m sh).length = sh.length := by
  simp [selfR]

/-- The regions of `m`'s own bytes read as the images `bss`. -/
theorem selfR_bytes (m : DataMem) (sh : List (BitVec 64 × Nat)) (bss : List (List Nat))
    (hlen : bss.map List.length = sh.map Prod.snd) (hb : ∀ bs ∈ bss, ∀ b ∈ bs, b < 256)
    (h : ∀ k (h1 : k < sh.length) (h2 : k < bss.length), Img m sh[k] bss[k]) :
    (selfR m sh).map regionBytes = bss := by
  have hl : bss.length = sh.length := by simpa using congrArg List.length hlen
  apply List.ext_getElem (by simp [selfR, hl])
  intro k h1 h2
  have hk : k < sh.length := by simpa [selfR] using h1
  have lk : bss[k].length = sh[k].2 := by
    have := congrArg (fun l => l[k]?) hlen
    simpa [List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hk] using this
  simp only [List.getElem_map, selfR]
  apply List.ext_getElem (by simp [regionBytes, lk])
  intro j j1 j2
  have hj : j < sh[k].2 := by simpa [regionBytes] using j1
  simp only [regionBytes, List.getElem_map, List.getElem_range]
  rw [h k hk h2 j hj, Option.getD_some]
  have := hb _ (List.getElem_mem h2) _ (List.getElem_mem j2)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j2, Option.getD_some]
  first
    | exact UInt8.toNat_ofNat_of_lt (by omega)
    | (simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt this])
    | simp [Nat.mod_eq_of_lt this]

theorem written_apart : ∀ (R : List Region) (outs : List (List Nat)), R.Pairwise Apart →
    (written R outs).Pairwise Apart
  | [], _, _ => by simp [written]
  | _ :: _, [], _ => by simp [written]
  | r :: R, o :: os, h => by
    rw [List.pairwise_cons] at h
    rw [written, List.zip_cons_cons, List.map_cons, List.pairwise_cons]
    refine ⟨fun r' hr' => ?_, written_apart R os h.2⟩
    obtain ⟨r'', hr'', e1, e2⟩ := mem_written (R := R) (outs := os) hr'
    intro a h1 h2
    exact h.1 r'' hr'' a h1 (by rw [← e1, ← e2]; exact h2)

/-- After a callee, the images of its new contents. -/
theorem img_written {pm d : DataMem} {sh : List (BitVec 64 × Nat)} {outs : List (List Nat)}
    (hd : Holds d (view (written (selfR pm sh) outs) (pm[·]?))) (hp : sh.Pairwise Sep)
    (hsz : ∀ x ∈ sh, x.2 ≤ 2 ^ 64) (k : Nat) (hk : k < sh.length) (hko : k < outs.length) :
    Img d sh[k] outs[k] := by
  have hkW : k < (written (selfR pm sh) outs).length := by simp [written, selfR]; omega
  have e : (written (selfR pm sh) outs)[k] = (sh[k].1, sh[k].2, fun j => UInt8.ofNat (outs[k].getD j 0)) := by
    simp [written, selfR]
  intro j hj
  have hin : Inside (written (selfR pm sh) outs)[k].1 (written (selfR pm sh) outs)[k].2.1 (sh[k].1 + BitVec.ofNat 64 j) := by
    rw [e]; exact inside_ofNat _ _ _ hj (hsz _ (List.getElem_mem hk))
  rw [hd, view_inside (written_apart _ _ (selfR_apart pm hp)) hkW hin, e]
  rw [show sh[k].1 + BitVec.ofNat 64 j - sh[k].1 = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := hsz _ (List.getElem_mem hk); omega)]

theorem cellsIns_lt (P : RefineCells.Par) (s : RefineCells.St) : ∀ bs ∈ cellsIns P s, ∀ b ∈ bs, b < 256 := by
  intro bs hbs b hb
  simp only [cellsIns, List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ints_lt _ _ _ hb
    | exact words_lt _ _ _ hb
    | exact intBytes_lt _ _ hb
    | (rcases List.mem_append.mp hb with hb | hb <;> exact intBytes_lt _ _ hb)

theorem trivIns_lt (P : RefineTrivial.Par) (s : RefineTrivial.St) : ∀ bs ∈ trivIns P s, ∀ b ∈ bs, b < 256 := by
  intro bs hbs b hb
  simp only [trivIns, List.mem_cons, List.not_mem_nil, or_false] at hbs
  rcases hbs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ints_lt _ _ _ hb
    | exact words_lt _ _ _ hb
    | exact intBytes_lt _ _ hb

section
variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 1000000 in
/-- `call refine_cells` (264) inside the main loop on region images: the memory at the call holds
    the encoding of `(Pc, st)`; the continuation holds that of `st'`, the model's run on the
    normalized state. -/
theorem call_cells_img (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 m : DataMem) (lv mm wlo wn hh mp : BitVec 32) (lc : BitVec 64) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) m)
    (hdm : s.dmem = cellsSet m L.A wlo wn hh mp lc)
    (hrsp : s.regs.rsp.toBitVec = L.RSP + 8#64) (hrdi : s.regs.rdi.toBitVec = L.A + 216#64)
    (Pc : RefineCells.Par) (st st' : RefineCells.St) (hPm : Pc.m = L.m) (hPn : Pc.n = L.n)
    (hlv : lv.toInt = Pc.level) (hwlo : wlo.toInt = Pc.wlo) (hwn : wn.toInt = Pc.wn)
    (hlc : lc.toInt = st.longcode)
    (himg : ∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st).length),
      Img s.dmem L.cellsSh[k] (cellsIns Pc st)[k])
    (hrun : RefineCells.run (cellsCutP Pc) (cellsNorm Pc st) = some st')
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      (∀ k (h1 : k < L.cellsSh.length) (h2 : k < (cellsIns Pc st').length),
        Img d.dmem L.cellsSh[k] (cellsIns Pc st')[k]) →
      Frame (fun a => ∃ x ∈ L.cellsSh, Inside x.1 x.2 a) (pushed s 288).dmem d.dmem →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 289 d P) :
    At 288 s P := by
  have hn := h.n_lt; have hm' := h.m_lt'
  have ers : s.regs.rsp.toBitVec - 8 = L.RSP := by rw [hrsp]; bv_omega
  obtain ⟨v, epm⟩ : ∃ v, (pushed s 288).dmem = Mem.storeInt s.dmem L.RSP 8 v :=
    ⟨_, by simp only [pushed]; rw [ers]⟩
  have hxw : Within (L.A + 308#64, 8) (L.area 1) := within_scr L 308 8 (by decide) (by decide)
  have memI : ∀ x ∈ L.cellsSh, ∃ i ∈ cellsIdx, x = L.areaW (L.A + 308#64, 8) i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, hi, rfl⟩
  have hsz : ∀ x ∈ L.cellsSh, x.2 ≤ 2 ^ 64 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := memI x hx
    have := h.lenW (show (8 : Nat) < 2 ^ 63 by decide) (x := (L.A + 308#64, 8)) i
    omega
  have hp : L.cellsSh.Pairwise Sep := h.pairwiseW hxw (by decide)
  have hb : (selfR (pushed s 288).dmem L.cellsSh).map regionBytes = cellsIns Pc st := by
    apply selfR_bytes _ _ _ (by rw [cellsIns_lengths, hPm, hPn]; rfl) (cellsIns_lt _ _)
    intro k h1 h2
    rw [epm]
    refine (himg k h1 h2).frame (h.frame_slot (S := [12]) (by decide) _ v) ?_ (hsz _ (List.getElem_mem h1))
    have miss : ∀ x ∈ L.cellsSh, ∀ a, Inside x.1 x.2 a → ¬ L.In [12] a := by
      intro x hx a ha hin
      obtain ⟨i, hi, rfl⟩ := memI x hx
      obtain ⟨j, hj, hin⟩ := hin
      simp only [List.mem_singleton] at hj; subst hj
      have hi12 : i ≠ 12 := by simp only [cellsIdx, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
      exact h.sepW hxw hi12 a ha (by rw [areaW_ne L _ (by decide)]; exact hin)
    exact miss _ (List.getElem_mem h1)
  refine call_cells_loop L h s P m1 m lv mm wlo wn hh mp lc hmm hmap hf hdm hrsp hrdi st'.longcode
    (cellsIns Pc st') ?_ ?_
  · rw [hb, hmm, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), hlv, hwlo, hwn, hlc, ← hPm, ← hPn,
      cells_onBytes_norm, hrun]
    rfl
  · intro d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd hF
    refine hk d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf
      (fun k h1 h2 => img_written hd hp hsz k h1 h2) ?_ hF
    refine (Lay.Ok.frame_written hd).mono fun a ⟨r, hr, hin⟩ => ?_
    obtain ⟨x, hx, e1, e2⟩ := mem_selfR hr
    exact ⟨x, hx, by rw [← e1, ← e2]; exact hin⟩


set_option maxHeartbeats 1000000 in
/-- `call refine_trivial` (204) inside the main loop on region images: the memory at the call holds
    the encoding of `(Pc, st)`; the continuation holds that of `st'`, the model's run on the
    normalized state. -/
theorem call_triv_img (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (m1 m : DataMem) (lv mm sp hh : BitVec 32) (lc : BitVec 64) (hmm : mm = BitVec.ofNat 32 L.m)
    (hmap : L.Mapd (proMem m1 L lv mm)) (hf : Frame L.LoopV (proMem m1 L lv mm) m)
    (hdm : s.dmem = trivSet m L.A sp hh lc)
    (hrsp : s.regs.rsp.toBitVec = L.RSP + 8#64) (hrdi : s.regs.rdi.toBitVec = L.A + 328#64)
    (Pc : RefineTrivial.Par) (st st' : RefineTrivial.St) (hPm : Pc.m = L.m) (hPn : Pc.n = L.n)
    (hlv : lv.toInt = Pc.level) (hsp : sp.toInt = Pc.split1)
    (hlc : lc.toInt = st.longcode)
    (himg : ∀ k (h1 : k < L.trivSh.length) (h2 : k < (trivIns Pc st).length),
      Img s.dmem L.trivSh[k] (trivIns Pc st)[k])
    (hrun : RefineTrivial.run (trivCutP Pc) (trivNorm Pc st) = some st')
    (hk : ∀ d : MachineData, d.regs.rax.toBitVec = BitVec.ofNat 64 st'.longcode → d.regs.rsp = s.regs.rsp →
      d.regs.rbx = s.regs.rbx → d.regs.rbp = s.regs.rbp → d.regs.r12 = s.regs.r12 →
      d.regs.r13 = s.regs.r13 → d.regs.r14 = s.regs.r14 → d.regs.r15 = s.regs.r15 → d.df = s.df →
      (∀ k (h1 : k < L.trivSh.length) (h2 : k < (trivIns Pc st').length),
        Img d.dmem L.trivSh[k] (trivIns Pc st')[k]) →
      Frame (fun a => ∃ x ∈ L.trivSh, Inside x.1 x.2 a) (pushed s 228).dmem d.dmem →
      Frame L.LoopV (proMem m1 L lv mm) d.dmem → At 229 d P) :
    At 228 s P := by
  have hn := h.n_lt; have hm' := h.m_lt'
  have ers : s.regs.rsp.toBitVec - 8 = L.RSP := by rw [hrsp]; bv_omega
  obtain ⟨v, epm⟩ : ∃ v, (pushed s 228).dmem = Mem.storeInt s.dmem L.RSP 8 v :=
    ⟨_, by simp only [pushed]; rw [ers]⟩
  have hxw : Within (L.A + 400#64, 4) (L.area 1) := within_scr L 400 4 (by decide) (by decide)
  have memI : ∀ x ∈ L.trivSh, ∃ i ∈ trivIdx, x = L.areaW (L.A + 400#64, 4) i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, hi, rfl⟩
  have hsz : ∀ x ∈ L.trivSh, x.2 ≤ 2 ^ 64 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := memI x hx
    have := h.lenW (show (4 : Nat) < 2 ^ 63 by decide) (x := (L.A + 400#64, 4)) i
    omega
  have hp : L.trivSh.Pairwise Sep := h.pairwiseW hxw (by decide)
  have hb : (selfR (pushed s 228).dmem L.trivSh).map regionBytes = trivIns Pc st := by
    apply selfR_bytes _ _ _ (by rw [trivIns_lengths, hPm, hPn]; rfl) (trivIns_lt _ _)
    intro k h1 h2
    rw [epm]
    refine (himg k h1 h2).frame (h.frame_slot (S := [12]) (by decide) _ v) ?_ (hsz _ (List.getElem_mem h1))
    have miss : ∀ x ∈ L.trivSh, ∀ a, Inside x.1 x.2 a → ¬ L.In [12] a := by
      intro x hx a ha hin
      obtain ⟨i, hi, rfl⟩ := memI x hx
      obtain ⟨j, hj, hin⟩ := hin
      simp only [List.mem_singleton] at hj; subst hj
      have hi12 : i ≠ 12 := by simp only [trivIdx, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
      exact h.sepW hxw hi12 a ha (by rw [areaW_ne L _ (by decide)]; exact hin)
    exact miss _ (List.getElem_mem h1)
  refine call_triv_loop L h s P m1 m lv mm sp hh lc hmm hmap hf hdm hrsp hrdi st'.longcode
    (trivIns Pc st') ?_ ?_
  · rw [hb, hmm, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega), hlv, hsp, hlc, ← hPm, ← hPn,
      triv_onBytes_norm, hrun]
    rfl
  · intro d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf hd hF
    refine hk d hrax hrsp' hrbx hrbp hr12 hr13 hr14 hr15 hdf
      (fun k h1 h2 => img_written hd hp hsz k h1 h2) ?_ hF
    refine (Lay.Ok.frame_written hd).mono fun a ⟨r, hr, hin⟩ => ?_
    obtain ⟨x, hx, e1, e2⟩ := mem_selfR hr
    exact ⟨x, hx, by rw [← e1, ← e2]; exact hin⟩

end

end NautyVerified.Hybrid.RcAsm
