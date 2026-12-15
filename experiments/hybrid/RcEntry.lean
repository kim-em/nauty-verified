import RcInnerMem

/-!
# `refine_core`'s entry facts from its native hypotheses

From the hypotheses of `RcNativeOf` (regions `r0 .. r10` held by the entry memory, pairwise
apart, the struct's loads): every area but the struct's fields is mapped (`Lay.Mapd`, via
`mapped_of_holds`), and `ptn`'s entries and `*numcells` load as the model's decoded `int`s
(`intAt` of the region bytes, `load_intAt`). `rc_entry_native` is `rc_entry` (instructions
0-105) with all its hypotheses on the entry memory discharged from those of `RcNativeOf` and
the domain facts `0 < n < 2^30`, `n ≤ 64 m < 2^31`, `ptn[n-1] ≤ level`.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intAt le)
set_option linter.deprecated false

/-! ## Region bytes (as in `CellsSpecProof`, private there) -/

theorem regionBytes_length' (r : Region) : (regionBytes r).length = r.2.1 := by
  simp [regionBytes]

theorem regionBytes_getD' (r : Region) {j : Nat} (hj : j < r.2.1) :
    (regionBytes r).getD j 0 = (r.2.2 j).toNat := by
  simp [regionBytes, List.getD_eq_getElem?_getD, hj]

theorem regionBytes_lt' (r : Region) : ∀ b ∈ regionBytes r, b < 256 := by
  intro b hb
  simp only [regionBytes, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb
  exact (r.2.2 j).toNat_lt

theorem le_ofBytes' : ∀ l : List UInt8, ((le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l
  | [] => rfl
  | b :: l => by
    show ((b.toNat + 256 * le (l.map UInt8.toNat) : Nat) : Int) = Int.ofBytes l * 256 + (b.toNat : Int)
    rw [← le_ofBytes' l]; omega

theorem le_bound' : ∀ l : List Nat, (∀ b ∈ l, b < 256) → le l < 256 ^ l.length
  | [] => fun _ => by simp [le]
  | b :: l => fun h => by
    have := le_bound' l (fun x hx => h x (by simp [hx]))
    have := h b (by simp)
    simp only [le, List.length_cons, Nat.pow_succ]
    have : 256 * le l + 256 ≤ 256 * 256 ^ l.length := by omega
    rw [Nat.mul_comm (256 ^ l.length)]; omega

theorem intAt_range' (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) (i : Nat) :
    -2 ^ 31 ≤ intAt bs i ∧ intAt bs i < 2 ^ 31 := by
  have h := le_bound' ((bs.drop (4 * i)).take 4)
    (fun b hb' => hb b (List.mem_of_mem_drop (List.mem_of_mem_take hb')))
  have hl : ((bs.drop (4 * i)).take 4).length ≤ 4 := by simp; omega
  have : 256 ^ ((bs.drop (4 * i)).take 4).length ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.pow_le_pow_right (n := 256) (by decide) hl) (by decide)
  unfold intAt
  dsimp only
  split <;> omega

theorem intAt_inInt (r : Region) (i : Nat) : NautyVerified.Word.InInt (intAt (regionBytes r) i) := by
  have := intAt_range' _ (regionBytes_lt' r) i
  unfold NautyVerified.Word.InInt; omega

/-- The `int` at element `i` of a region, as the 32-bit pattern it is stored as. -/
theorem ofInt_intAt (bs : List Nat) (i : Nat) (hb : ∀ b ∈ bs, b < 256) :
    ((BitVec.ofInt 32 (intAt bs i)).toNat : Int) = (le ((bs.drop (4 * i)).take 4) : Int) := by
  have h := le_bound' ((bs.drop (4 * i)).take 4)
    (fun b hb' => hb b (List.mem_of_mem_drop (List.mem_of_mem_take hb')))
  have hl : ((bs.drop (4 * i)).take 4).length ≤ 4 := by simp; omega
  have : 256 ^ ((bs.drop (4 * i)).take 4).length ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.pow_le_pow_right (n := 256) (by decide) hl) (by decide)
  rw [BitVec.toNat_ofInt]
  unfold intAt
  dsimp only
  split <;> omega

/-- A load of the `int` at element `i` of a region the memory holds reads `intAt` of its bytes. -/
theorem load_intAt {m : DataMem} {rs : List Region} {d} (hm : Holds m (view rs d))
    (hp : rs.Pairwise Apart) {k : Nat} (hk : k < rs.length) (i : Nat)
    (hi : 4 * i + 4 ≤ rs[k].2.1) (hL : rs[k].2.1 < 2 ^ 64) :
    Mem.loadInt m (rs[k].1 + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofInt 32 (intAt (regionBytes rs[k]) i)).toNat : Int) := by
  rw [load_region hm hp hk hi hL, ofInt_intAt _ _ (regionBytes_lt' _)]
  have e : ((regionBytes rs[k]).drop (4 * i)).take 4 =
      ((List.range 4).map fun j => rs[k].2.2 (4 * i + j)).map UInt8.toNat := by
    apply List.ext_getElem (by simp [regionBytes]; omega)
    intro t h1 h2
    simp [regionBytes]
  rw [e, le_ofBytes']

/-! ## Mapped areas -/

/-- Every area but the struct's fields is mapped. -/
def Lay.Mapd (L : Lay) (m : DataMem) : Prop := ∀ i, 1 ≤ i → i ≤ 12 → Mapped m (L.area i).1 (L.area i).2

theorem Lay.Mapd.frame {L : Lay} {X : BitVec 64 → Prop} {m m' : DataMem} (h : L.Mapd m) (hf : Frame X m m') :
    L.Mapd m' := fun i h1 h2 => (h i h1 h2).frame hf

theorem mapped_of_load {m : DataMem} {a : BitVec 64} {w : Nat} {v : Int} (h : Mem.loadInt m a w = some v) :
    Mapped m a w := by
  have := (mapped_iff m a w).mp (by rw [h]; rfl)
  intro t ht
  exact this t ht

/-! ## The native entry -/

section
variable (A RSP : BitVec 64) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region) (level m n : BitVec 32)
  (dm : DataMem)

/-- The areas of a native entry are mapped. -/
theorem entry_mapd
    (hlen : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map (·.2.1) = rcLengths m.toInt.toNat n.toInt.toNat)
    (h9 : r9.1 = r7.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2))) (h10 : r10.1 = A + 88#64)
    (hm : Holds dm (view [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] (dm[·]?)))
    (hp : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].Pairwise Apart)
    (hsz : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], r.2.1 < 2 ^ 63)
    (ra : Int) (hra : Mem.loadInt dm RSP 8 = some ra) :
    (layOf A RSP r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).Mapd dm := by
  simp only [rcLengths, List.map_cons, List.map_nil, List.cons.injEq] at hlen
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hlen
  have mk := fun k hk hL => mapped_of_holds (R := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]) hm hp (k := k) hk hL
  have sz := fun r hr => Nat.le_of_lt (Nat.lt_trans (hsz r hr) (by decide : (2 : Nat) ^ 63 < 2 ^ 64))
  intro i h1 h2
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
    i = 11 ∨ i = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := mk 10 (by simp) (sz r10 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← h10, ← e10] using this
  · have := mk 0 (by simp) (sz r0 (by simp)); simp only [List.getElem_cons_zero] at this
    simpa [layOf, ← e0] using this
  · have := mk 1 (by simp) (sz r1 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e1] using this
  · have := mk 2 (by simp) (sz r2 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e2] using this
  · have := mk 3 (by simp) (sz r3 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e3] using this
  · have := mk 4 (by simp) (sz r4 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e4] using this
  · have := mk 5 (by simp) (sz r5 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e5] using this
  · have := mk 6 (by simp) (sz r6 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e6] using this
  · have := mk 7 (by simp) (sz r7 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e7] using this
  · have := mk 8 (by simp) (sz r8 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, ← e8] using this
  · have := mk 9 (by simp) (sz r9 (by simp)); simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    simpa [layOf, Lay.PP, ← h9, ← e9] using this
  · simpa [layOf] using mapped_of_load hra

theorem ofNat_toInt_toNat (x : BitVec 32) (h : 0 < x.toInt.toNat) : BitVec.ofNat 32 x.toInt.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem inInt_toInt (x : BitVec 32) : NautyVerified.Word.InInt x.toInt := by
  unfold NautyVerified.Word.InInt
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

variable [Kraken.WellFormedLayout rc] in
/-- `rc_entry` (instructions 0-161) under the hypotheses of `RcNativeOf` and the domain facts
    `0 < n < 2^30`, `n ≤ 64 m < 2^31`, `ptn[n-1] ≤ level`: `ptn` is the decoded `ptn` region and
    `*numcells` the decoded `numcells`. -/
theorem rc_entry_native (s : MachineData) (P : MachineState → Prop) (ra : _root_.Int64) (A : BitVec 64)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region) (level m n : BitVec 32)
    (hA : s.regs.rdi.toBitVec = A)
    (hra : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (hptr : ∀ k < 9, Mem.loadInt s.dmem (A + BitVec.ofNat 64 (8 * k)) 8 =
      some ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10][k]!.1.toNat : Int))
    (h9 : r9.1 = r7.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2))) (h10 : r10.1 = A + 88#64)
    (h72 : Mem.loadInt s.dmem (A + 72#64) 4 = some (level.toNat : Int))
    (h76 : Mem.loadInt s.dmem (A + 76#64) 4 = some (m.toNat : Int))
    (h80 : Mem.loadInt s.dmem (A + 80#64) 4 = some (n.toNat : Int))
    (hlen : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map (·.2.1) = rcLengths m.toInt.toNat n.toInt.toNat)
    (hm : Holds s.dmem (view [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] (s.dmem[·]?)))
    (hp : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].Pairwise Apart)
    (hs : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a → ¬ Inside A 84 a)
    (hst : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a →
      8 ≤ (a - s.regs.rsp.toBitVec).toNat)
    (hAs : ∀ a, Inside A 88 a → 8 ≤ (a - s.regs.rsp.toBitVec).toNat)
    (hsz : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], r.2.1 < 2 ^ 63)
    (n_pos : 0 < n.toInt.toNat) (n_lt : n.toInt.toNat < 2 ^ 30) (n_le : n.toInt.toNat ≤ 64 * m.toInt.toNat)
    (m_lt : 64 * m.toInt.toNat < 2 ^ 31)
    (hlast : intAt (regionBytes r2) (n.toInt.toNat - 1) ≤ level.toInt)
    (hK : let L := layOf A s.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat
      ∀ d : MachineData, (∃ c p : UInt64, d.regs = { s.regs with
        rbx := .ofBitVec L.A, rdx := .ofBitVec L.BK, rdi := .ofBitVec L.CNT, r15 := .ofBitVec (BitVec.ofNat 64 L.n),
        rsi := .ofBitVec L.PP, r8 := .ofBitVec L.PT,
        r9 := .ofBitVec ((BitVec.ofInt 32 level.toInt).setWidth 64), rcx := c, r10 := p,
        r11 := .ofBitVec (BitVec.ofInt 64 ((L.n : Int) - 3)),
        rax := .ofBitVec L.NC,
        rbp := .ofBitVec ((BitVec.ofInt 32 (intAt (regionBytes r3) 0)).signExtend 64), r12 := .ofBitVec 0,
        r13 := .ofBitVec 0, r14 := .ofBitVec L.ACT }) →
      d.zmms = { s.zmms with zmm0 := 0#512 } →
      d.dmem = innerMem (pMem3 (pMem2 (saveMem s.dmem L.A ra.toBitVec s.regs) L.CNT L.WP L.BK L.n) L.CNT L.BK
        (intAt (regionBytes r2)) level.toInt L.n)
        L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP (BitVec.ofInt 32 level.toInt) m L.n →
      d.df = s.df → At 162 d P) :
    At 0 s P := by
  have ok := lay_ok A s.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m.toInt.toNat n.toInt.toNat hlen h9 h10
    hp hs hst hAs n_pos n_lt n_le m_lt
  have mp := entry_mapd A s.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m n s.dmem hlen h9 h10 hm hp
    hsz _ hra
  have hlen' := hlen
  simp only [rcLengths, List.map_cons, List.map_nil, List.cons.injEq] at hlen'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hlen'
  have ld := fun k (hk : k < 9) => hptr k hk
  have p0 := ld 0 (by decide); have p1 := ld 1 (by decide); have p2 := ld 2 (by decide)
  have p3 := ld 3 (by decide); have p4 := ld 4 (by decide); have p5 := ld 5 (by decide)
  have p6 := ld 6 (by decide); have p7 := ld 7 (by decide); have p8 := ld 8 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at p0 p1 p2 p3 p4 p5 p6 p7 p8
  refine rc_entry (layOf A s.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat) ok s P
    ra.toBitVec m (BitVec.ofInt 32 (intAt (regionBytes r3) 0)) (intAt (regionBytes r2)) level.toInt
    (inInt_toInt level) (fun i => intAt_inInt r2 i) hlast hA hra
    (mp 1 (by decide) (by decide)) (mp 6 (by decide) (by decide))
    (mp 9 (by decide) (by decide)) (mp 10 (by decide) (by decide))
    (mp 11 (by decide) (by decide))
    p0 p1 p2 p3 p4 p5 p6 p7 p8 (by rw [BitVec.ofInt_toInt]; exact h72) h76
    (by
      show Mem.loadInt s.dmem (A + 80#64) 4 = some ((BitVec.ofNat 32 n.toInt.toNat).toNat : Int)
      rw [ofNat_toInt_toNat n n_pos]; exact h80) ?_ ?_ hK
  · intro i hi
    have := load_intAt hm hp (k := 2) (by simp) i (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; simp [layOf] at hi; omega)
      (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; have := hsz r2 (by simp); omega)
    simpa [layOf] using this
  · have := load_intAt hm hp (k := 3) (by simp) 0 (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega)
      (by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega)
    simpa [layOf] using this

end

end NautyVerified.Hybrid.RcAsm
