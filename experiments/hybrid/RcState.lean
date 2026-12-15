import RcNative

/-!
# `refine_core`'s memory through its run: the prologue

`Mapped m b len`: the `len` bytes from `b` are mapped. On a native entry every area but the
return slot's neighbourhood is mapped (the regions by `Holds`, the struct's fields by their
loads). `frame_prologue`: instructions 0-161 write only the scratch (1), `count` (6), `bucket`
(9), `workperm` (10) and `posp` (11). `rc_entry` is `rc_prologue` with every hypothesis on an
intermediate memory discharged from facts on the entry memory.
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
set_option linter.deprecated false

/-- The `len` bytes from `b` are mapped. -/
def Mapped (m : DataMem) (b : BitVec 64) (len : Nat) : Prop := ∀ t < len, b + BitVec.ofNat 64 t ∈ m

theorem Mapped.load {m : DataMem} {b : BitVec 64} {len : Nat} (h : Mapped m b len) (o w : Nat)
    (hw : o + w ≤ len) : (Mem.loadInt m (b + BitVec.ofNat 64 o) w).isSome := by
  rw [mapped_iff]
  intro j hj
  rw [add_ofNat_ofNat]
  exact h _ (by omega)

theorem Mapped.frame {X : BitVec 64 → Prop} {m m' : DataMem} {b : BitVec 64} {len : Nat} (h : Mapped m b len)
    (hf : Frame X m m') : Mapped m' b len := fun t ht => hf.keep _ (h t ht)

/-- A region of a view the memory holds is mapped. -/
theorem mapped_of_holds {m : DataMem} {R : List Region} {d} (hm : Holds m (view R d)) (hp : R.Pairwise Apart)
    {k : Nat} (hk : k < R.length) (hL : R[k].2.1 ≤ 2 ^ 64) : Mapped m R[k].1 R[k].2.1 := by
  intro t ht
  rw [Std.ExtHashMap.mem_iff_isSome_getElem?, hm, view_inside hp hk (inside_ofNat _ _ _ ht hL)]
  rfl

section
variable {L : Lay} (h : L.Ok)
include h

/-- The struct's bytes at `o .. o + w` within the scratch. -/
theorem Lay.Ok.scr_load {m : DataMem} (hs : Mapped m (L.A + 88#64) 328) (o w : Nat) (h1 : 88 ≤ o)
    (h2 : o + w ≤ 416) : (Mem.loadInt m (L.A + BitVec.ofNat 64 o) w).isSome := by
  have := hs.load (o - 88) w (by omega)
  rwa [show L.A + 88#64 + BitVec.ofNat 64 (o - 88) = L.A + BitVec.ofNat 64 o by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega] at this

/-- `bucket` and `posp` together, as `bucket`'s `8(n+1)` bytes. -/
theorem Lay.Ok.bk_mapped {m : DataMem} (h9 : Mapped m L.BK (4 * (L.n + 2))) (h11 : Mapped m L.PP (4 * L.n)) :
    Mapped m L.BK (8 * (L.n + 1)) := by
  intro t ht
  by_cases hlt : t < 4 * (L.n + 2)
  · exact h9 t hlt
  · have := h11 (t - 4 * (L.n + 2)) (by omega)
    rwa [Lay.PP, add_ofNat_ofNat, show 4 * (L.n + 2) + (t - 4 * (L.n + 2)) = t by omega] at this

/-- Instructions 0-161 write only the scratch, `count`, `bucket`, `workperm` and `posp`. -/
theorem Lay.Ok.frame_prologue (m : DataMem) (ra : BitVec 64) (r : Reg64s) (ptn : Nat → Int) (lv : Int)
    (G LAB PT NC CNT ACT WS BK WP : BitVec 64) (lv' mm : BitVec 32) :
    Frame (L.In [1, 6, 9, 10, 11]) m (innerMem (pMem3 (pMem2 (saveMem m L.A ra r) L.CNT L.WP L.BK L.n)
      L.CNT L.BK ptn lv L.n) L.A G LAB PT NC CNT ACT WS BK WP lv' mm L.n) :=
  (((h.frame_save (by decide) m ra r).trans (h.frame_pMem2 (by decide) (by decide) (by decide) (by decide) _)).trans
    (h.frame_pMem3 (by decide) (by decide) _ ptn lv)).trans (h.frame_inner (by decide) _ _ _ _ _ _ _ _ _ _ _ _ _)

end

variable [Kraken.WellFormedLayout rc]

/-- `rc_prologue` from the entry memory: the regions written by the prologue are mapped at
    entry, the struct's fields and `ptn`, `*numcells` are read there. -/
theorem rc_entry (L : Lay) (h : L.Ok) (s : MachineData) (P : MachineState → Prop)
    (ra : BitVec 64) (mm nc : BitVec 32) (ptn : Nat → Int) (lv : Int)
    (hlv : NautyVerified.Word.InInt lv) (hptn : ∀ i, NautyVerified.Word.InInt (ptn i))
    (hlast : ptn (L.n - 1) ≤ lv)
    (hA : s.regs.rdi.toBitVec = L.A)
    (hra : Mem.loadInt s.dmem s.regs.rsp.toBitVec 8 = some (ra.toNat : Int))
    (msc : Mapped s.dmem (L.A + 88#64) 328) (mc : Mapped s.dmem L.CNT (4 * L.n))
    (mbk : Mapped s.dmem L.BK (4 * (L.n + 2))) (mwp : Mapped s.dmem L.WP (4 * L.n))
    (mpp : Mapped s.dmem L.PP (4 * L.n))
    (h0 : Mem.loadInt s.dmem L.A 8 = some (L.G.toNat : Int))
    (h8 : Mem.loadInt s.dmem (L.A + 8#64) 8 = some (L.LAB.toNat : Int))
    (h16 : Mem.loadInt s.dmem (L.A + 16#64) 8 = some (L.PT.toNat : Int))
    (h24 : Mem.loadInt s.dmem (L.A + 24#64) 8 = some (L.NC.toNat : Int))
    (h32 : Mem.loadInt s.dmem (L.A + 32#64) 8 = some (L.CNT.toNat : Int))
    (h40 : Mem.loadInt s.dmem (L.A + 40#64) 8 = some (L.ACT.toNat : Int))
    (h48 : Mem.loadInt s.dmem (L.A + 48#64) 8 = some (L.WS.toNat : Int))
    (h56 : Mem.loadInt s.dmem (L.A + 56#64) 8 = some (L.BK.toNat : Int))
    (h64 : Mem.loadInt s.dmem (L.A + 64#64) 8 = some (L.WP.toNat : Int))
    (h72 : Mem.loadInt s.dmem (L.A + 72#64) 4 = some ((BitVec.ofInt 32 lv).toNat : Int))
    (h76 : Mem.loadInt s.dmem (L.A + 76#64) 4 = some (mm.toNat : Int))
    (h80 : Mem.loadInt s.dmem (L.A + 80#64) 4 = some ((BitVec.ofNat 32 L.n).toNat : Int))
    (hpt : ∀ i < L.n, Mem.loadInt s.dmem (L.PT + BitVec.ofNat 64 (4 * i)) 4 =
      some ((BitVec.ofInt 32 (ptn i)).toNat : Int))
    (hnc : Mem.loadInt s.dmem L.NC 4 = some (nc.toNat : Int))
    (hK : ∀ d : MachineData, (∃ c p : UInt64, d.regs = { s.regs with
        rbx := .ofBitVec L.A, rdx := .ofBitVec L.BK, rdi := .ofBitVec L.CNT, r15 := .ofBitVec (BitVec.ofNat 64 L.n),
        rsi := .ofBitVec L.PP, r8 := .ofBitVec L.PT,
        r9 := .ofBitVec ((BitVec.ofInt 32 lv).setWidth 64), rcx := c, r10 := p,
        r11 := .ofBitVec (BitVec.ofInt 64 ((L.n : Int) - 3)),
        rax := .ofBitVec L.NC, rbp := .ofBitVec (nc.signExtend 64), r12 := .ofBitVec 0, r13 := .ofBitVec 0,
        r14 := .ofBitVec L.ACT }) →
      d.zmms = { s.zmms with zmm0 := 0#512 } →
      d.dmem = innerMem (pMem3 (pMem2 (saveMem s.dmem L.A ra s.regs) L.CNT L.WP L.BK L.n) L.CNT L.BK ptn lv L.n)
        L.A L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP (BitVec.ofInt 32 lv) mm L.n →
      d.df = s.df → At 162 d P) :
    At 0 s P := by
  have hn := h.n_lt
  have hn0 := h.n_pos
  have fS := h.frame_save (S := [1]) (by decide) s.dmem ra s.regs
  have fS' := h.frame_save (S := [1, 6, 9, 10, 11]) (by decide) s.dmem ra s.regs
  have f2 := fS'.trans (h.frame_pMem2 (by decide) (by decide) (by decide) (by decide) _)
  have f2' := f2.trans (h.frame_cnt0 (S := [1, 6, 9, 10, 11]) (by decide) _ (BitVec.ofNat 32 L.n).toInt)
  have f3 := f2.trans (h.frame_pMem3 (by decide) (by decide) _ ptn lv)
  have fp := h.frame_prologue s.dmem ra s.regs ptn lv L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP
    (BitVec.ofInt 32 lv) mm
  have mbk' := h.bk_mapped mbk mpp
  -- loads of the struct's fields after a frame of `[1, 6, 9, 10, 11]`
  have ld : ∀ {m' : DataMem}, Frame (L.In [1, 6, 9, 10, 11]) s.dmem m' → ∀ o w, o + w ≤ 84 →
      Mem.loadInt m' (L.A + BitVec.ofNat 64 o) w = Mem.loadInt s.dmem (L.A + BitVec.ofNat 64 o) w :=
    fun hf o w hw => h.load (j := 0) (by decide) hf rfl (by simpa using hw)
  refine rc_prologue s P L.A ra L.G L.LAB L.PT L.NC L.CNT L.ACT L.WS L.BK L.WP mm nc ptn lv L.n hn0 (by omega)
    hlv hptn hlast hA hra (h.scr_load msc _ _ (by decide) (by decide)) (h.scr_load msc _ _ (by decide) (by decide))
    (h.scr_load msc _ _ (by decide) (by decide)) (h.scr_load msc _ _ (by decide) (by decide))
    (h.scr_load msc _ _ (by decide) (by decide)) (h.scr_load msc _ _ (by decide) (by decide))
    (h.scr_load msc _ _ (by decide) (by decide)) h80 h32 h64 h56 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 h8 h16 h24 h40 h48 h72 h76
    ?_ hK
  · intro i hi
    exact ⟨(mc.frame fS).load _ _ (by omega), (mwp.frame fS).load _ _ (by omega)⟩
  · intro hodd
    exact ⟨(mc.frame fS).load _ _ (by omega), (mwp.frame fS).load _ _ (by omega)⟩
  · intro i hi
    exact (mbk'.frame fS).load _ _ (by omega)
  · rw [ld f2' 16 8 (by decide)]; exact h16
  · rw [ld f2' 72 4 (by decide)]; exact h72
  · exact { ptn := fun i hi => by
                rw [h.load (j := 4) (by decide) f2 (b := L.PT) rfl (by simp; omega)]; exact hpt i hi
            cnt := fun i hi => (mc.frame f2).load _ _ (by omega)
            posp := fun i hi => (mpp.frame f2).load _ _ (by omega)
            apC := fun x hx => h.sep' (i := 4) (j := 6) (by decide) x hx
            apP := fun x hx => h.sep' (i := 4) (j := 11) (by decide) x hx
            n_lt := by omega }
  · exact h.scr_load (msc.frame f3) 88 328 (by decide) (by decide)
  · intro o k hk
    have := ld f3 o.toNat k hk
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := h.load (j := 5) (by decide) fp (b := L.NC) rfl (o := 0) (w := 4) (by simp)
    simp only [Lay.area5, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
    rw [this]; exact hnc

end NautyVerified.Hybrid.RcAsm
