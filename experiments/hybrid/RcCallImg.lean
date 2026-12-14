import RcCallLoop

/-!
# The inner calls on region images

`Img m x bs`: the bytes of memory `m` at shape `x` are `bs`. When the memory at a call holds
the images of the callee's encoding of a state (`cellsIns P st`, `trivIns P st`), the callee's
regions read as that encoding (`selfR_bytes`), so its `onBytes` is the model's `run` on the
normalized state (`RcNorm`). `call_cells_img` / `call_triv_img`: from the call (232 / 172) to the
continuation (233 / 173), which gets the images of the new state's encoding (`img_written`),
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

end NautyVerified.Hybrid.RcAsm
