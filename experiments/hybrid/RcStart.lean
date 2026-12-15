import RcInit
import RcEntry

/-!
# The main loop's invariant at its first `.Lloop`

`inv_entry`: after `rc_entry_native` (instructions 0-161), the machine data holds the model's
loop start state `{init P s with count, posp, longcode := numcells, hint := 0, maxpos := 0}`
(`RefineCore.run`) for the decoded inputs `P`, `s` and the cell scan's `count`, `posp`
(`Inv` at 162). `pro_frames`: the prologue's memory is a frame of the entry memory
(`rc_final`'s `hpro` and `hsave`).

`rc_native`: the native contract `RcNativeOf RefineCore.onBytes rc.toExecutable`, by
`rc_entry_native`, `inv_entry`, `rc_loop` and `rc_final` (whose `0 ≤ *numcells` is `run`'s
guard).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words intAt wordAt upd)
set_option linter.deprecated false

theorem rbp_entry {x : Int} (hx : NautyVerified.Word.InInt x) (h0 : 0 ≤ x) :
    (BitVec.ofInt 32 x).signExtend 64 = BitVec.ofNat 64 x.toNat := by
  rw [sext_wrap, ← wrapI_eq_wrap32, wrapI_of_inInt hx]
  conv => lhs; rw [← Int.toNat_of_nonneg h0]
  exact BitVec.ofInt_natCast _ _

theorem inInt_zero : NautyVerified.Word.InInt 0 := by unfold NautyVerified.Word.InInt; omega

section
variable (A RSP : BitVec 64) (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region) (level m n : BitVec 32)

/-- The prologue writes only the scratch and `count`, `bucket`, `workperm`, `posp`; outside
    the scratch, only areas inside the main loop's frame. -/
theorem pro_frames (L : Lay) (ok : L.Ok) (m0 : DataMem) (ra : BitVec 64) (r : Reg64s) (ptn : Nat → Int)
    (lv : Int) (lv' mm : BitVec 32) :
    Frame (L.In [1, 6, 9, 10, 11]) m0 (proMem (pMem3 (pMem2 (saveMem m0 L.A ra r) L.CNT L.WP L.BK L.n)
      L.CNT L.BK ptn lv L.n) L lv' mm) ∧
    Frame L.Loop (saveMem m0 L.A ra r) (proMem (pMem3 (pMem2 (saveMem m0 L.A ra r) L.CNT L.WP L.BK L.n)
      L.CNT L.BK ptn lv L.n) L lv' mm) := by
  refine ⟨ok.frame_prologue m0 ra r ptn lv _ _ _ _ _ _ _ _ _ lv' mm, ?_⟩
  have f2 := ok.frame_pMem2 (S := [6, 9, 10, 11]) (by decide) (by decide) (by decide) (by decide)
    (saveMem m0 L.A ra r)
  have f3 := ok.frame_pMem3 (S := [6, 9, 10, 11]) (by decide) (by decide)
    (pMem2 (saveMem m0 L.A ra r) L.CNT L.WP L.BK L.n) ptn lv
  exact ((f2.trans f3).loopIn (by decide)).trans (frame_inner_inner L _ _ _ _ _ _ _ _ _ _ _ _ _).inner

/-- The main loop's invariant at the first `.Lloop`, for the model's loop start state. -/
theorem inv_entry (s0 : MachineData) (ra : _root_.Int64) (A : BitVec 64)
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Region) (level m n : BitVec 32) (L : Lay)
    (hL : L = layOf A s0.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat)
    (hra : Mem.loadInt s0.dmem s0.regs.rsp.toBitVec 8 = some (ra.toBitVec.toNat : Int))
    (hptr : ∀ k < 9, Mem.loadInt s0.dmem (A + BitVec.ofNat 64 (8 * k)) 8 =
      some ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10][k]!.1.toNat : Int))
    (h9 : r9.1 = r7.1 + BitVec.ofNat 64 (4 * (n.toInt.toNat + 2))) (h10 : r10.1 = A + 88#64)
    (h72 : Mem.loadInt s0.dmem (A + 72#64) 4 = some (level.toNat : Int))
    (h76 : Mem.loadInt s0.dmem (A + 76#64) 4 = some (m.toNat : Int))
    (hlen : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map (·.2.1) = rcLengths m.toInt.toNat n.toInt.toNat)
    (hm : Holds s0.dmem (view [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] (s0.dmem[·]?)))
    (hp : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].Pairwise Apart)
    (hs : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a → ¬ Inside A 84 a)
    (hst : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], ∀ a, Inside r.1 r.2.1 a →
      8 ≤ (a - s0.regs.rsp.toBitVec).toNat)
    (hAs : ∀ a, Inside A 88 a → 8 ≤ (a - s0.regs.rsp.toBitVec).toNat)
    (hsz : ∀ r ∈ [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], r.2.1 < 2 ^ 63)
    {P : NautyVerified.RefineCore.Par} {st : NautyVerified.RefineCore.St}
    (hdec : NautyVerified.RefineCore.decode level.toInt m.toInt n.toInt
      ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map regionBytes) = some (P, st))
    (hD : NautyVerified.RefineCore.Dom P st) {count posp : Nat → Int}
    (hscan : NautyVerified.RefineCore.scan P (NautyVerified.RefineCore.init P st).ptn P.n 0 0
      (NautyVerified.RefineCore.init P st).count (NautyVerified.RefineCore.init P st).posp = some (count, posp))
    (d : MachineData)
    (hregs : ∃ c p : UInt64, d.regs = { s0.regs with
        rbx := .ofBitVec L.A, rdx := .ofBitVec L.BK, rdi := .ofBitVec L.CNT, r15 := .ofBitVec (BitVec.ofNat 64 L.n),
        rsi := .ofBitVec L.PP, r8 := .ofBitVec L.PT,
        r9 := .ofBitVec ((BitVec.ofInt 32 level.toInt).setWidth 64), rcx := c, r10 := p,
        r11 := .ofBitVec (BitVec.ofInt 64 ((L.n : Int) - 3)),
        rax := .ofBitVec L.NC,
        rbp := .ofBitVec ((BitVec.ofInt 32 (intAt (regionBytes r3) 0)).signExtend 64), r12 := .ofBitVec 0,
        r13 := .ofBitVec 0, r14 := .ofBitVec L.ACT })
    (hdm : d.dmem = innerMem (pMem3 (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) L.CNT L.BK
        (intAt (regionBytes r2)) level.toInt L.n)
        L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP (BitVec.ofInt 32 level.toInt) m L.n)
    (hdf : d.df = s0.df) :
    Inv L (pMem3 (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) L.CNT L.BK
        (intAt (regionBytes r2)) level.toInt L.n) (BitVec.ofInt 32 level.toInt) m s0.df P
      { NautyVerified.RefineCore.init P st with
        count := count, posp := posp, longcode := (NautyVerified.RefineCore.init P st).numcells.toNat,
        hint := 0, maxpos := 0 } d := by
  subst hL
  simp only [List.map_cons, List.map_nil, NautyVerified.RefineCore.decode] at hdec
  split at hdec
  rotate_left
  · cases hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  obtain ⟨hP, hS⟩ := hdec
  have hPn : P.n = n.toInt.toNat := by rw [← hP]
  have hPm : P.m = m.toInt.toNat := by rw [← hP]
  have hPlv : P.level = level.toInt := by rw [← hP]
  have hPg : P.g = wordAt (regionBytes r0) := by rw [← hP]
  have hSlab : st.lab = intAt (regionBytes r1) := by rw [← hS]
  have hSptn : st.ptn = intAt (regionBytes r2) := by rw [← hS]
  have hSnc : st.numcells = intAt (regionBytes r3) 0 := by rw [← hS]
  have hScount : st.count = intAt (regionBytes r4) := by rw [← hS]
  have hSact : st.active = wordAt (regionBytes r5) := by rw [← hS]
  have hSws : st.workset = wordAt (regionBytes r6) := by rw [← hS]
  have hSbk : st.bucket = intAt (regionBytes r7) := by rw [← hS]
  have hSwp : st.workperm = intAt (regionBytes r8) := by rw [← hS]
  have hSpp : st.posp = intAt (regionBytes r9) := by rw [← hS]
  have Dn0 : 0 < n.toInt.toNat := hPn ▸ hD.n_pos
  have Dnlt : n.toInt.toNat < 2 ^ 30 := hPn ▸ hD.n_lt
  have Dnle : n.toInt.toNat ≤ 64 * m.toInt.toNat := hPn ▸ hPm ▸ hD.n_le
  have Dmlt : 64 * m.toInt.toNat < 2 ^ 31 := hPm ▸ hD.m_lt
  have ok := lay_ok A s0.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m.toInt.toNat n.toInt.toNat hlen h9 h10
    hp hs hst hAs Dn0 Dnlt Dnle Dmlt
  have mp := entry_mapd A s0.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m n s0.dmem hlen h9 h10 hm hp
    hsz _ hra
  have hlen' := hlen
  simp only [rcLengths, List.map_cons, List.map_nil, List.cons.injEq] at hlen'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hlen'
  have ld := fun k (hk : k < 9) => hptr k hk
  have p1 := ld 1 (by decide); have p2 := ld 2 (by decide); have p3 := ld 3 (by decide)
  have p6 := ld 6 (by decide)
  simp only [Nat.reduceMul, List.getElem!_cons_succ, List.getElem!_cons_zero] at p1 p2 p3 p6
  generalize hLd : layOf A s0.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat = L at *
  have hLA : L.A = A := by rw [← hLd]; rfl
  have hLn : L.n = n.toInt.toNat := by rw [← hLd]; rfl
  have hLm : L.m = m.toInt.toNat := by rw [← hLd]; rfl
  have hLRSP : L.RSP = s0.regs.rsp.toBitVec := by rw [← hLd]; rfl
  have hLG : L.G = r0.1 := by rw [← hLd]; rfl
  have hLLAB : L.LAB = r1.1 := by rw [← hLd]; rfl
  have hLPT : L.PT = r2.1 := by rw [← hLd]; rfl
  have hLNC : L.NC = r3.1 := by rw [← hLd]; rfl
  have hLCNT : L.CNT = r4.1 := by rw [← hLd]; rfl
  have hLACT : L.ACT = r5.1 := by rw [← hLd]; rfl
  have hLWS : L.WS = r6.1 := by rw [← hLd]; rfl
  have hLBK : L.BK = r7.1 := by rw [← hLd]; rfl
  have hLWP : L.WP = r8.1 := by rw [← hLd]; rfl
  have hLPP : L.PP = r9.1 := by rw [h9, Lay.PP, hLBK, hLn]
  obtain ⟨c, p, hr⟩ := hregs
  rw [← hLn] at hPn; rw [← hLm] at hPm
  have FP := (pro_frames L ok s0.dmem ra.toBitVec s0.regs (intAt (regionBytes r2)) level.toInt
    (BitVec.ofInt 32 level.toInt) m).1
  have len : ∀ j, (L.area j).2 ≤ 2 ^ 64 := fun j => by have := ok.len_lt j; omega
  have img : ∀ k (hk : k < 11), Img s0.dmem ([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10][k].1,
      [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10][k].2.1)
      (regionBytes [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10][k]) := fun k hk =>
    img_region hm hp hk (by have := hsz _ (List.getElem_mem hk); omega)
  have keep : ∀ j, j ∉ [1, 6, 9, 10, 11] → ∀ bs, Img s0.dmem (L.area j) bs → Img d.dmem (L.area j) bs :=
    fun j hj bs h => by rw [hdm]; exact h.frame FP (fun a ha => ok.notIn hj ha) (len j)
  have sl := fun o w (hw : o + w ≤ 84) =>
    ok.load (S := [1, 6, 9, 10, 11]) (j := 0) (by decide) FP (b := L.A) rfl (o := o) (w := w) (by simp; omega)
  have i0 := img 0 (by decide); have i1 := img 1 (by decide); have i2 := img 2 (by decide)
  have i3 := img 3 (by decide); have i5 := img 5 (by decide); have i6 := img 6 (by decide)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at i0 i1 i2 i3 i5 i6
  rw [e0, ← hLG, ← hLm, ← hLn, Nat.mul_assoc] at i0
  rw [e1, ← hLLAB, ← hLn] at i1
  rw [e2, ← hLPT, ← hLn] at i2
  rw [e3, ← hLNC] at i3
  rw [e5, ← hLACT, ← hLm] at i5
  rw [e6, ← hLWS, ← hLm] at i6
  -- the zeroed and scanned arrays
  have z := pMem2_zero (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n
  have F3 := ok.frame_pMem3 (S := [6, 11]) (by decide) (by decide)
    (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) (intAt (regionBytes r2)) level.toInt
  have keepI : ∀ j, j ∉ [1] → ∀ bs, Img (pMem3 (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n)
      L.CNT L.BK (intAt (regionBytes r2)) level.toInt L.n) (L.area j) bs → Img d.dmem (L.area j) bs :=
    fun j hj bs h => by
      rw [hdm]
      exact h.frame (ok.frame_inner (S := [1]) (by decide) _ _ _ _ _ _ _ _ _ _ _ _ _) (fun a ha => ok.notIn hj ha)
        (len j)
  have hzb : ∀ (f : Nat → Int) (k : Nat), ∀ i < k, NautyVerified.RefineCore.zeroBelow f k i = 0 :=
    fun f k i hi => by simp only [NautyVerified.RefineCore.zeroBelow]; rw [if_pos hi]
  have c0 : Img (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) (L.CNT, 4 * L.n)
      (ints (NautyVerified.RefineCore.zeroBelow st.count P.n) L.n) :=
    img_zero _ (by rw [hPn]; exact hzb _ _) (fun t ht => (z.1 t ht).1)
  have c1 := img_store_int c0 (by have := ok.len_lt 6; simpa using this) (i := 0) ok.n_pos (L.n : Int)
  rw [Nat.mul_zero, BitVec.add_zero, ← ofNat32_eq] at c1
  have pp0 : Img (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) (L.PP, 4 * L.n)
      (ints (NautyVerified.RefineCore.zeroBelow st.posp P.n) L.n) :=
    img_zero _ (by rw [hPn]; exact hzb _ _) (fun t ht => by
      have := z.2 (4 * (L.n + 2) + t) (by omega)
      rw [← add_ofNat_ofNat] at this; exact this)
  have pp1 := pp0.frame (ok.frame_cnt0 (S := [6]) (by decide) _ (BitVec.ofNat 32 L.n).toInt)
    (fun a ha => ok.notIn (S := [6]) (j := 11) (by decide) ha) (len 11)
  have hscan' : NautyVerified.RefineCore.scan P (intAt (regionBytes r2)) L.n 0 0
      (upd (NautyVerified.RefineCore.zeroBelow st.count P.n) 0 (L.n : Int))
      (NautyVerified.RefineCore.zeroBelow st.posp P.n) = some (count, posp) := by
    rw [← hSptn, ← hPn]; exact hscan
  have sc := img_scan ok P hPn (intAt (regionBytes r2)) L.n 0 0 _ _ _ count posp ok.n_pos c1 pp1 hscan'
  rw [hPlv] at sc
  have bk0 : Img (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) (L.BK, 4 * (L.n + 2))
      (ints (NautyVerified.RefineCore.zeroBelow st.bucket (P.n + 2)) (L.n + 2)) :=
    img_zero _ (by rw [hPn]; exact hzb _ _) (fun t ht => z.2 t (by omega))
  have wp0 : Img (pMem2 (saveMem s0.dmem L.A ra.toBitVec s0.regs) L.CNT L.WP L.BK L.n) (L.WP, 4 * L.n)
      (ints (NautyVerified.RefineCore.zeroBelow st.workperm P.n) L.n) :=
    img_zero _ (by rw [hPn]; exact hzb _ _) (fun t ht => (z.1 t ht).2)
  refine ⟨ok, ?_, hPn, hPm, ?_, mp.frame FP, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hdm]; exact Frame.refl _ _,
    by rw [hr]; try rfl, ?_, by rw [hr]; try rfl, by rw [hr]; try rfl, by rw [hr]; try rfl, by rw [hr]; try rfl,
    by rw [hr, hLRSP], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inInt_zero, inInt_zero, hdf⟩
  · rw [hLm, ofNat_toInt_toNat m (by omega)]
  · rw [BitVec.ofInt_toInt, hPlv]
  · rw [sl 8 8 (by decide), hLA, hLLAB]; exact p1
  · rw [sl 16 8 (by decide), hLA, hLPT]; exact p2
  · rw [sl 24 8 (by decide), hLA, hLNC]; exact p3
  · rw [sl 48 8 (by decide), hLA, hLWS]; exact p6
  · rw [sl 72 4 (by decide), hLA, BitVec.ofInt_toInt]; exact h72
  · rw [sl 76 4 (by decide), hLA]; exact h76
  · rw [hr]
    show (BitVec.ofInt 32 (intAt (regionBytes r3) 0)).signExtend 64 = BitVec.ofNat 64 st.numcells.toNat
    rw [hSnc]; exact rbp_entry (intAt_inInt r3 0) (hSnc ▸ hD.numcells.1)
  · have := img_words_wordAt (regionBytes_lt' r0) i0
    rw [← Nat.mul_assoc, ← hPg] at this
    exact keep 2 (by decide) _ this
  · show Img d.dmem (L.area 3) (ints st.lab L.n)
    rw [hSlab]; exact keep 3 (by decide) _ (img_ints_intAt (regionBytes_lt' r1) i1)
  · show Img d.dmem (L.area 4) (ints st.ptn L.n)
    rw [hSptn]; exact keep 4 (by decide) _ (img_ints_intAt (regionBytes_lt' r2) i2)
  · show Img d.dmem (L.area 5) (intBytes st.numcells)
    rw [hSnc]; exact keep 5 (by decide) _ (img_intBytes_intAt (regionBytes_lt' r3) i3)
  · exact keepI 6 (by decide) _ sc.1
  · show Img d.dmem (L.area 7) (words st.active L.m)
    rw [hSact]; exact keep 7 (by decide) _ (img_words_wordAt (regionBytes_lt' r5) i5)
  · show Img d.dmem (L.area 8) (words st.workset L.m)
    rw [hSws]; exact keep 8 (by decide) _ (img_words_wordAt (regionBytes_lt' r6) i6)
  · exact keepI 9 (by decide) _ (bk0.frame F3 (fun a ha => ok.notIn (S := [6, 11]) (j := 9) (by decide) ha) (len 9))
  · exact keepI 10 (by decide) _ (wp0.frame F3 (fun a ha => ok.notIn (S := [6, 11]) (j := 10) (by decide) ha) (len 10))
  · exact keepI 11 (by decide) _ sc.2
  · intro i _; show NautyVerified.Word.InInt (st.ptn i); rw [hSptn]; exact intAt_inInt r2 i
  · show NautyVerified.Word.InInt st.numcells; rw [hSnc]; exact intAt_inInt r3 0

end

/-! ## The native contract -/

variable [Kraken.WellFormedLayout rc] in
/-- `refine_core.S`, linked with `refine_cells` and `refine_trivial` (`rcProgram`) anywhere,
    implements the frozen byte-level model `RefineCore.onBytes`. -/
theorem rc_native : RcNativeOf NautyVerified.RefineCore.onBytes rc.toExecutable := by
  intro s ra A R level m n res outs hpc hrdi hret hlen hptr h9 h10 h72 h76 h80 hlens hholds hpair hstruct hslot
    hA88 hsmall hon
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rfl⟩ :
      ∃ r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10, R = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] := by
    match R, hlen with
    | [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10], _ => exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rfl⟩
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at h9 h10
  unfold NautyVerified.RefineCore.onBytes at hon
  split at hon
  rotate_left
  · cases hon
  rename_i P st hdec
  obtain ⟨⟨c, sf'⟩, hrun, he⟩ := Option.map_eq_some_iff.mp hon
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold NautyVerified.RefineCore.run at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i hD
  dsimp only at hrun
  split at hrun
  · cases hrun
  rename_i count posp hscan
  split at hrun
  · cases hrun
  rename_i sf hloop
  split at hrun
  · cases hrun
  rename_i hnc
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  -- the decoded parameters
  have hdec' := hdec
  simp only [List.map_cons, List.map_nil, NautyVerified.RefineCore.decode] at hdec'
  split at hdec'
  rotate_left
  · cases hdec'
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨hP, hS⟩ := hdec'
  have hPn : P.n = n.toInt.toNat := by rw [← hP]
  have hPm : P.m = m.toInt.toNat := by rw [← hP]
  have hPlv : P.level = level.toInt := by rw [← hP]
  have hSptn : st.ptn = intAt (regionBytes r2) := by rw [← hS]
  have Dn0 : 0 < n.toInt.toNat := hPn ▸ hD.n_pos
  have Dnlt : n.toInt.toNat < 2 ^ 30 := hPn ▸ hD.n_lt
  have Dnle : n.toInt.toNat ≤ 64 * m.toInt.toNat := hPn ▸ hPm ▸ hD.n_le
  have Dmlt : 64 * m.toInt.toNat < 2 ^ 31 := hPm ▸ hD.m_lt
  have hlast : intAt (regionBytes r2) (n.toInt.toNat - 1) ≤ level.toInt := by
    have := hD.last; rw [hSptn, hPn, hPlv] at this; exact this
  obtain ⟨data, pc⟩ := s
  simp only at hpc
  subst hpc
  have ok := lay_ok A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m.toInt.toNat n.toInt.toNat hlens h9
    h10 hpair hstruct hslot hA88 Dn0 Dnlt Dnle Dmlt
  have mp := entry_mapd A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 m n data.dmem hlens h9 h10 hholds
    hpair hsmall _ hret
  have hsh : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].map sh =
      [(layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 2,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 3,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 4,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 5,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 6,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 7,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 8,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 9,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 10,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 11,
       (layOf A data.regs.rsp.toBitVec r0 r1 r2 r3 r4 r5 r6 r7 r8 m.toInt.toNat n.toInt.toNat).area 1] := by
    have hl := hlens
    simp only [rcLengths, List.map_cons, List.map_nil, List.cons.injEq] at hl
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := hl
    simp only [List.map_cons, List.map_nil, sh, Lay.area1, Lay.area2, Lay.area3, Lay.area4, Lay.area5, Lay.area6,
      Lay.area7, Lay.area8, Lay.area9, Lay.area10, Lay.area11, layOf, Lay.PP, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      e10, h9, h10]
  have p3 := hptr 3 (by decide)
  simp only [Nat.reduceMul, List.getElem!_cons_succ, List.getElem!_cons_zero] at p3
  have PF := pro_frames _ ok data.dmem ra.toBitVec data.regs (intAt (regionBytes r2)) level.toInt
    (BitVec.ofInt 32 level.toInt) m
  refine rc_entry_native data _ ra A r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 level m n hrdi hret hptr h9 h10 h72 h76 h80
    hlens hholds hpair hstruct hslot hA88 hsmall Dn0 Dnlt Dnle Dmlt hlast ?_
  intro L d hregs _ hdm hdf
  have hI := inv_entry data ra A r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 level m n L rfl hret hptr h9 h10 h72 h76 hlens
    hholds hpair hstruct hslot hA88 hsmall hdec hD hscan d hregs hdm hdf
  exact rc_loop _ _ _ sf d hloop hI (fun d' hI' => rc_final data ra r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 hsh hholds
    hpair hret rfl (mp 1 (by decide) (by decide)) p3 PF.1 PF.2 hI' (by omega))

end NautyVerified.Hybrid.RcAsm
