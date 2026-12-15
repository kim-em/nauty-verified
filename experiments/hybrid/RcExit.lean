import RcLoop

/-!
# The exit: `.Lend` (294) to `ret` with the model's final contents

`rc_final`: from the main loop's invariant for the model's final loop state `sf` (with
`0 ≤ *numcells`), the routine returns with `CLEANUP(MASH(longcode, *numcells))` and a memory
that holds the written regions of `RefineCore.encode` (`holds_written`: the images of the new
contents, and the entry bytes everywhere else). The scratch reads zero (`scratch_zero_byte`),
the return slot its entry bytes (`slot_restore`), the graph its entry bytes (never written).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words mash)
set_option linter.deprecated false

/-! ## Images and views -/

/-- An image, read at an address inside its shape. -/
theorem img_at {m : DataMem} {x : BitVec 64 × Nat} {bs : List Nat} (h : Img m x bs) {a : BitVec 64}
    (ha : Inside x.1 x.2 a) : m[a]? = some (UInt8.ofNat (bs.getD (a - x.1).toNat 0)) := by
  have := h _ ha
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show x.1 + (a - x.1) = a by bv_omega] at this

/-- A memory holds the written regions when it holds the images of the new contents and
    reads `orig` outside every region. -/
theorem holds_written {u : DataMem} {R : List Region} {outs : List (List Nat)} {orig : BitVec 64 → Option UInt8}
    (hp : R.Pairwise Apart) (hl : outs.length = R.length)
    (himg : ∀ k (hk : k < R.length) (ho : k < outs.length), Img u (R[k].1, R[k].2.1) outs[k])
    (hout : ∀ a, (∀ r ∈ R, ¬ Inside r.1 r.2.1 a) → u[a]? = orig a) :
    Holds u (view (written R outs) orig) := by
  intro a
  by_cases h : ∃ k, ∃ hk : k < R.length, Inside R[k].1 R[k].2.1 a
  · obtain ⟨k, hk, hin⟩ := h
    have hkW : k < (written R outs).length := by simp [written]; omega
    have e : (written R outs)[k] = (R[k].1, R[k].2.1, fun j => UInt8.ofNat (outs[k].getD j 0)) := by
      simp [written]
    rw [view_inside (written_apart _ _ hp) hkW (by rw [e]; exact hin), e]
    exact img_at (himg k hk (by omega)) hin
  · rw [view_outside]
    · refine hout a fun r hr hin => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      exact h ⟨k, hk, hin⟩
    · intro r hr hin
      obtain ⟨r', hr', e1, e2⟩ := mem_written hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
      exact h ⟨k, hk, by rw [← e1, ← e2]; exact hin⟩

/-- The entry bytes of a region the memory holds, as an image of `regionBytes`. -/
theorem img_region {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) (hL : R[k].2.1 ≤ 2 ^ 64) : Img m (R[k].1, R[k].2.1) (regionBytes R[k]) := by
  intro j hj
  rw [hm, view_inside hp hk (inside_ofNat _ _ _ hj hL), regionBytes_getD' _ hj]
  rw [show R[k].1 + BitVec.ofNat 64 j - R[k].1 = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp

/-! ## The zeroed scratch -/

/-- `n` word stores of zero from `A + 88`. -/
def zf (m : DataMem) (A : BitVec 64) : Nat → DataMem
  | 0 => m
  | k + 1 => Mem.storeInt (zf m A k) (A + BitVec.ofNat 64 (88 + 8 * k)) 8 0

theorem scratchZero_zf (m : DataMem) (A : BitVec 64) : scratchZero m A = zf m A 41 := by
  unfold scratchZero zCMem zBMem zAMem
  rfl

theorem toBytes8_zero (i : Nat) (hi : i < 8) : (Int.toBytes 8 0)[i]! = 0 := by
  rw [toBytes8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem zf_byte (m : DataMem) (A : BitVec 64) :
    ∀ k t, t < 8 * k → k ≤ 41 → (zf m A k)[A + BitVec.ofNat 64 (88 + t)]? = some 0 := by
  intro k
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht hk
    rw [zf, getElem?_storeInt _ _ _ _ _ (by decide)]
    have e : (A + BitVec.ofNat 64 (88 + t) - (A + BitVec.ofNat 64 (88 + 8 * k))).toNat =
        (88 + t + (2 ^ 64 - (88 + 8 * k))) % 2 ^ 64 := by
      rw [show A + BitVec.ofNat 64 (88 + t) - (A + BitVec.ofNat 64 (88 + 8 * k)) =
        BitVec.ofNat 64 (88 + t) - BitVec.ofNat 64 (88 + 8 * k) by bv_omega, BitVec.toNat_sub,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 88 + t < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 88 + 8 * k < 2 ^ 64 by omega)]
      omega
    rw [e]
    by_cases h : 8 * k ≤ t
    · rw [if_pos (by omega), toBytes8_zero _ (by omega)]
    · rw [if_neg (by omega)]; exact ih t (by omega) (by omega)

/-- The scratch reads zero after `scratchZero`. -/
theorem scratch_zero_byte (m : DataMem) (A : BitVec 64) (j : Nat) (hj : j < 328) :
    (scratchZero m A)[A + 88#64 + BitVec.ofNat 64 j]? = some 0 := by
  rw [add_ofNat_ofNat, scratchZero_zf]
  exact zf_byte m A 41 j (by omega) (by omega)

/-! ## The return slot -/

theorem ofBytes_nonneg : ∀ bs : List UInt8, 0 ≤ Int.ofBytes bs
  | [] => by simp [Int.ofBytes]
  | b :: bs => by
    have := ofBytes_nonneg bs
    simp only [Int.ofBytes, List.foldr_cons] at this ⊢
    omega

theorem ofBytes_byte : ∀ (bs : List UInt8) (k : Nat), k < bs.length →
    Int.ofBytes bs / 256 ^ k % 256 = ((bs[k]!).toNat : Int)
  | [], k, h => by simp at h
  | b :: bs, 0, _ => by
    have := b.toNat_lt
    simp only [Int.ofBytes, List.foldr_cons, Int.pow_zero, Int.ediv_one, List.getElem!_cons_zero]
    omega
  | b :: bs, k + 1, h => by
    have ih := ofBytes_byte bs k (by simpa using h)
    have hb := b.toNat_lt
    have h0 := ofBytes_nonneg bs
    simp only [Int.ofBytes, List.foldr_cons, List.getElem!_cons_succ] at ih h0 ⊢
    rw [show (256 : Int) ^ (k + 1) = 256 * 256 ^ k by rw [Int.pow_succ, Int.mul_comm]]
    rw [show ∀ x : Int, x / (256 * 256 ^ k) = x / 256 / 256 ^ k from fun x => by rw [Int.ediv_ediv]; simp]
    rw [show (List.foldr (fun b acc => acc * 256 + (b.toNat : Int)) 0 bs * 256 + (b.toNat : Int)) / 256 =
      List.foldr (fun b acc => acc * 256 + (b.toNat : Int)) 0 bs by omega]
    exact ih

/-- A store of the word a load just read puts the same bytes back. -/
theorem slot_restore {m m' : DataMem} {a : BitVec 64} {x : BitVec 64}
    (h : Mem.loadInt m a 8 = some (x.toNat : Int)) (j : Nat) (hj : j < 8) :
    (Mem.storeInt m' a 8 x.toInt)[a + BitVec.ofNat 64 j]? = m[a + BitVec.ofNat 64 j]? := by
  have hmap := (mapped_iff m a 8).mp (by rw [h]; rfl)
  have hf : ∀ i < 8, m[a + BitVec.ofNat 64 i]? = some ((m[a + BitVec.ofNat 64 i]?).getD 0) := by
    intro i hi
    have := hmap i hi
    rw [Std.ExtHashMap.mem_iff_isSome_getElem?] at this
    cases e : m[a + BitVec.ofNat 64 i]? with
    | none => rw [e] at this; cases this
    | some v => rfl
  have hl := loadInt_of_bytes m a 8 _ hf
  rw [h] at hl
  simp only [Option.some.injEq] at hl
  rw [getElem?_storeInt _ _ _ _ _ (by decide),
    show a + BitVec.ofNat 64 j - a = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), if_pos hj, store8_byte _ _ hj, hf j hj]
  congr 1
  have hb := ofBytes_byte ((List.range 8).map fun i => (m[a + BitVec.ofNat 64 i]?).getD 0) j (by simp; omega)
  rw [← hl] at hb
  have e : ((List.range 8).map fun i => (m[a + BitVec.ofNat 64 i]?).getD 0)[j]! = (m[a + BitVec.ofNat 64 j]?).getD 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
  rw [e] at hb
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', wordByte]
  have : ((x.toNat / 256 ^ j % 256 : Nat) : Int) = ((m[a + BitVec.ofNat 64 j]?.getD 0).toNat : Int) := by
    rw [← hb, Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl
  have hlt := (m[a + BitVec.ofNat 64 j]?.getD 0).toNat_lt
  omega

/-! ## The exit -/

theorem Lay.vary_in1 (L : Lay) {a : BitVec 64} (h : L.Vary a) : L.In [1] a := by
  refine ⟨1, by simp, ?_⟩
  rw [Lay.area1]
  rcases h with h | h
  · unfold Inside at h ⊢
    have e : a - (L.A + 88#64) = (a - (L.A + 300#64)) + 212#64 := by bv_omega
    rw [e]; bv_omega
  · unfold Inside at h ⊢
    have e : a - (L.A + 88#64) = (a - (L.A + 396#64)) + 308#64 := by bv_omega
    rw [e]; bv_omega

theorem Lay.in_mono (L : Lay) {S T : List Nat} (hST : ∀ i ∈ S, i ∈ T) {a : BitVec 64} :
    L.In S a → L.In T a := fun ⟨i, hi, h⟩ => ⟨i, hST i hi, h⟩

variable [Kraken.WellFormedLayout rc]

set_option maxHeartbeats 4000000 in
/-- `.Lend` (294) to the return, from the invariant for the model's final loop state `sf`
    with `0 ≤ *numcells`: the code `CLEANUP(MASH(longcode, *numcells))`, the entry's stack and
    callee-saved registers and flag, and the memory holding the regions written with the
    model's encoding of the final state. -/
theorem rc_final {L : Lay} {m1 : DataMem} {lv mm : BitVec 32} {P : NautyVerified.RefineCore.Par}
    {sf : NautyVerified.RefineCore.St} {d : MachineData} (s0 : MachineData) (ra : _root_.Int64)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region)
    (hsh : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map sh =
      [L.area 2, L.area 3, L.area 4, L.area 5, L.area 6, L.area 7, L.area 8, L.area 9, L.area 10, L.area 11,
        L.area 1])
    (hm : Holds s0.dmem (view [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] (s0.dmem[·]?)))
    (hp : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].Pairwise Apart)
    (hra : Mem.loadInt s0.dmem L.RSP 8 = some (ra.toBitVec.toNat : Int))
    (hrsp0 : s0.regs.rsp.toBitVec = L.RSP)
    (msc : Mapped s0.dmem (L.A + 88#64) 328)
    (h24 : Mem.loadInt s0.dmem (L.A + 24#64) 8 = some (L.NC.toNat : Int))
    (hpro : Frame (L.In [1, 6, 9, 10, 11]) s0.dmem (proMem m1 L lv mm))
    (hsave : Frame L.Loop (saveMem s0.dmem L.A ra.toBitVec s0.regs) (proMem m1 L lv mm))
    (hI : Inv L m1 lv mm s0.df P sf d) (hnc : 0 ≤ sf.numcells) :
    At 294 d (fun u => u.pc = ra ∧
      u.data.regs.rax.toBitVec =
        BitVec.ofInt 64 ((mash sf.longcode sf.numcells.toNat % 32767 : Nat) : Int) ∧
      u.data.regs.rsp = s0.regs.rsp + 8 ∧
      (u.data.regs.rbx = s0.regs.rbx ∧ u.data.regs.rbp = s0.regs.rbp ∧
        u.data.regs.r12 = s0.regs.r12 ∧ u.data.regs.r13 = s0.regs.r13 ∧
        u.data.regs.r14 = s0.regs.r14 ∧ u.data.regs.r15 = s0.regs.r15) ∧
      u.data.df = s0.df ∧
      Holds u.data.dmem (view (written [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
        (NautyVerified.RefineCore.encode P { sf with longcode := mash sf.longcode sf.numcells.toNat }
          ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map regionBytes))) (s0.dmem[·]?))) := by
  have ok := hI.ok
  have hn := ok.n_lt
  simp only [List.map_cons, List.map_nil, sh, List.cons.injEq] at hsh
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hsh
  obtain ⟨c, hc⟩ : ∃ c : Nat, (c : Int) = sf.numcells := ⟨sf.numcells.toNat, Int.toNat_of_nonneg hnc⟩
  have hc31 : c < 2 ^ 31 := by have := hI.ncI; unfold NautyVerified.Word.InInt at this; omega
  have hcn : sf.numcells.toNat = c := by rw [← hc]; rfl
  have hncl : Mem.loadInt d.dmem L.NC 4 = some ((BitVec.ofNat 32 c).toNat : Int) := by
    have := load_img_int (show Img d.dmem (L.NC, 4) (intBytes sf.numcells) from hI.nc)
    rw [← hc, BitVec.ofInt_natCast] at this; exact this
  have hf : Frame L.Loop (saveMem s0.dmem L.A ra.toBitVec s0.regs) d.dmem := hsave.trans hI.frame.loopV
  have mslot : (Mem.loadInt s0.dmem L.RSP 8).isSome := by rw [hra]; rfl
  have ersp : d.regs.rsp = s0.regs.rsp := UInt64.toBitVec_inj.mp (by rw [hI.rsp, hrsp0])
  refine eventually_weaken _ _ _ _ ?_ (rc_exit' L ok d s0.dmem ra s0.regs sf.longcode c hc31 msc mslot hf hI.rsp
    hI.rbx hI.rbp h24 hncl)
  rintro u ⟨hpc, hr, hmu, hdf⟩
  refine ⟨hpc, by rw [hr, hcn, BitVec.ofInt_natCast], by rw [hr, ersp], ⟨by rw [hr], by rw [hr], by rw [hr],
    by rw [hr], by rw [hr], by rw [hr]⟩, by rw [hdf]; exact hI.dfe, ?_⟩
  -- the memory
  rw [hmu, hI.rsp]
  generalize hU : scratchZero (Mem.storeInt d.dmem L.RSP 8 ra.toBitVec.toInt) L.A = U
  have len : ∀ j, (L.area j).2 ≤ 2 ^ 64 := fun j => by have := ok.len_lt j; omega
  have FX : Frame (L.In [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) s0.dmem U := by
    rw [← hU]
    refine (((hpro.mono fun a => L.in_mono (by decide)).trans (hI.frame.mono fun a ha => ?_)).trans
      (ok.frame_slot (by decide) _ _)).trans (ok.frame_zero (by decide) _)
    rcases ha with ha | ha
    · exact L.in_mono (by decide) ha
    · exact L.in_mono (by decide) (L.vary_in1 ha)
  have F1 : Frame (L.In [1, 12]) d.dmem U := by
    rw [← hU]; exact (ok.frame_slot (by decide) _ _).trans (ok.frame_zero (by decide) _)
  have keep : ∀ j, j ≠ 1 → j ≠ 12 → ∀ bs, Img d.dmem (L.area j) bs → Img U (L.area j) bs :=
    fun j h1 h12 bs h => h.frame F1 (fun a ha => ok.notIn (S := [1, 12]) (by simp; omega) ha) (len j)
  refine holds_written hp rfl ?_ ?_
  · intro k hk _
    rcases (by simpa using hk : k < 11) with hk'
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Img U (r0.1, r0.2.1) (regionBytes r0)
      have := img_region hm hp (k := 0) (by simp) (by
        show r0.2.1 ≤ 2 ^ 64; have := congrArg Prod.snd e0; simp only at this; rw [this]; exact len 2)
      change Img s0.dmem (r0.1, r0.2.1) (regionBytes r0) at this
      rw [e0] at this ⊢
      exact this.frame FX (fun a ha => ok.notIn (S := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by decide) ha) (len 2)
    · show Img U (r1.1, r1.2.1) (ints sf.lab P.n)
      rw [e1, hI.pn]; exact keep 3 (by decide) (by decide) _ hI.lab
    · show Img U (r2.1, r2.2.1) (ints sf.ptn P.n)
      rw [e2, hI.pn]; exact keep 4 (by decide) (by decide) _ hI.ptn
    · show Img U (r3.1, r3.2.1) (intBytes sf.numcells)
      rw [e3]; exact keep 5 (by decide) (by decide) _ hI.nc
    · show Img U (r4.1, r4.2.1) (ints sf.count P.n)
      rw [e4, hI.pn]; exact keep 6 (by decide) (by decide) _ hI.count
    · show Img U (r5.1, r5.2.1) (words sf.active P.m)
      rw [e5, hI.pm]; exact keep 7 (by decide) (by decide) _ hI.active
    · show Img U (r6.1, r6.2.1) (words sf.workset P.m)
      rw [e6, hI.pm]; exact keep 8 (by decide) (by decide) _ hI.ws
    · show Img U (r7.1, r7.2.1) (ints sf.bucket (P.n + 2))
      rw [e7, hI.pn]; exact keep 9 (by decide) (by decide) _ hI.bucket
    · show Img U (r8.1, r8.2.1) (ints sf.workperm P.n)
      rw [e8, hI.pn]; exact keep 10 (by decide) (by decide) _ hI.wp
    · show Img U (r9.1, r9.2.1) (ints sf.posp P.n)
      rw [e9, hI.pn]; exact keep 11 (by decide) (by decide) _ hI.posp
    · show Img U (r10.1, r10.2.1) (List.replicate NautyVerified.RefineCore.scratchLen 0)
      rw [e10]
      intro j hj
      rw [← hU]
      simp only [Lay.area1] at hj ⊢
      rw [scratch_zero_byte _ _ j hj]
      have e : (List.replicate NautyVerified.RefineCore.scratchLen (0 : Nat)).getD j 0 = 0 := by
        rw [List.getD_eq_getElem?_getD]
        first
          | (rw [List.getElem?_replicate]; split <;> rfl)
          | simp only [List.getElem?_replicate, Option.getD]; split <;> rfl
      rw [e]; rfl
  · intro a ha
    have hnot : ∀ k, k ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1] → ¬ Inside (L.area k).1 (L.area k).2 a := by
      intro k hk hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← e0] at hin; exact ha r0 (by simp) hin
      · rw [← e1] at hin; exact ha r1 (by simp) hin
      · rw [← e2] at hin; exact ha r2 (by simp) hin
      · rw [← e3] at hin; exact ha r3 (by simp) hin
      · rw [← e4] at hin; exact ha r4 (by simp) hin
      · rw [← e5] at hin; exact ha r5 (by simp) hin
      · rw [← e6] at hin; exact ha r6 (by simp) hin
      · rw [← e7] at hin; exact ha r7 (by simp) hin
      · rw [← e8] at hin; exact ha r8 (by simp) hin
      · rw [← e9] at hin; exact ha r9 (by simp) hin
      · rw [← e10] at hin; exact ha r10 (by simp) hin
    by_cases hs : Inside L.RSP 8 a
    · rw [← hU]
      have h1 : ¬ L.In [1] a := ok.notIn (j := 12) (by decide) (by simpa using hs)
      rw [(ok.frame_zero (S := [1]) (by decide) _).out a h1]
      have e : a = L.RSP + BitVec.ofNat 64 (a - L.RSP).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      rw [e]
      exact slot_restore hra _ hs
    · refine FX.out a ?_
      rintro ⟨i, hi, hin⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact hs (by simpa using hin)
        | exact hnot _ (by decide) hin

end NautyVerified.Hybrid.RcAsm
