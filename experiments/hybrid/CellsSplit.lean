import CellsSplitBlk
import CellsTwoBlk
import CellsTwo
import CellsImgOps

/-!
# A cell that splits

`cell_split` runs `.Lsplit` for a nontrivial cell whose counts are not all equal:
zero and fill the buckets, scan the groups, place and copy the vertices and fix
`active`, up to `.Lfixed` (instruction 445). When the counts take just the two values
`bmin` and `bmin + 1`, `.Ltwo` writes the two buckets directly (their number of
`bmin + 1` counts from the sum `.Ltsum`) and `.Ltp` places with both write positions
in registers; both give the model's image of the zero, fill and placement loops.
`cell_wf` says the model's `cell` keeps the facts the native code needs.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- The facts about the model state that the native code relies on between cells. -/
structure Wf (P : Par) (s : St) : Prop where
  lab : ∀ j < P.n, 0 ≤ s.lab j ∧ s.lab j < P.n
  ptn : ∀ j < P.n, -2 ^ 31 ≤ s.ptn j ∧ s.ptn j < 2 ^ 31
  last : s.ptn (P.n - 1) ≤ P.level
  code : s.longcode < 32768

/-- The scan keeps `ScanInv` to its end. -/
theorem scan_inv {n : Nat} {level : Int} {cnt : Nat → Int} {cell1 cell2 bmin bmax : Nat} :
    ∀ (k i : Nat) (st : Scan), ScanInv n level cnt cell1 cell2 bmin bmax i st → bmin ≤ i →
      i + k = bmax + 1 → ScanInv n level cnt cell1 cell2 bmin bmax (bmax + 1) (scan level cell1 cell2 k i st)
  | 0, i, st, h, _, hk => by simp only [scan]; rw [show i = bmax + 1 by omega] at h; exact h
  | k + 1, i, st, h, hi, hk => by
    simp only [scan]
    exact scan_inv k (i + 1) _ (h.step hi (by omega)) (by omega) (by omega)

/-- The scan writes only `level` into `ptn`. -/
theorem scan_ptn (level : Int) (cell1 cell2 : Nat) (R : Nat → Int → Prop) (hl : ∀ j, R j level) :
    ∀ (k i : Nat) (st : Scan), (∀ j, R j (st.ptn j)) → ∀ j, R j ((scan level cell1 cell2 k i st).ptn j)
  | 0, i, st, h => by simp only [scan]; exact h
  | k + 1, i, st, h => by
    simp only [scan]
    refine scan_ptn level cell1 cell2 R hl k (i + 1) _ ?_
    intro j
    by_cases hb : st.bucket i = 0
    · have e : scanStep level cell1 cell2 i st = st := by simp [scanStep, hb]
      rw [e]; exact h j
    · rw [scanStep_eq _ _ _ _ _ hb]
      simp only
      split
      · simp only [upd]; split
        · exact hl j
        · exact h j
      · exact h j

/-- The placement keeps `PlaceInv` to the end of the cell. -/
theorem place_inv {n : Nat} {cnt : Nat → Int} {cell1 cell2 bmin bmax : Nat} {S : Nat → Int} (lab : Nat → Int)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N cnt cell1 cell2 v →
      (cell1 : Int) ≤ S v ∧ S v + N cnt cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ lab j ∧ lab j < n) :
    ∀ (k i : Nat) (bucket wp : Nat → Int), PlaceInv n cnt cell1 cell2 bmin bmax S i bucket wp →
      cell1 ≤ i → i + k = cell2 + 1 →
      PlaceInv n cnt cell1 cell2 bmin bmax S (cell2 + 1) (place cnt lab k i bucket wp).1
        (place cnt lab k i bucket wp).2
  | 0, i, bucket, wp, h, _, hk => by simp only [place]; rw [show i = cell2 + 1 by omega] at h; exact h
  | k + 1, i, bucket, wp, h, hi, hk => by
    simp only [place]
    obtain ⟨-, -, h'⟩ := h.step lab hi (by omega) hcnt hS (hlab i hi (by omega))
    exact place_inv lab hcnt hS hlab k (i + 1) _ _ h' (by omega) (by omega)

/-- The model's `cell` keeps `Wf`. -/
theorem cell_wf (P : Par) (st st' : St) (cell1 cell2 : Nat) (hc : cell1 < cell2) (hc2 : cell2 < P.n)
    (hlv : -2 ^ 31 ≤ P.level ∧ P.level < 2 ^ 31)
    (hwf : Wf P st) (hcell : cell P cell1 cell2 st = some st') : Wf P st' := by
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ :=
    members_spec P st.lab (cell2 + 1 - cell1) cell1 st.count (P.n + 1) 0
  generalize hR : members P st.lab (cell2 + 1 - cell1) cell1 st.count (P.n + 1) 0 = R
    at hr1 hr2 hr3 hr4 hr5
  obtain ⟨cnt, bmin, bmax⟩ := R
  simp only at hr1 hr2 hr3 hr4 hr5
  simp only [cell, hR] at hcell
  by_cases hb : bmin = bmax
  · rw [if_pos hb] at hcell
    cases hcell
    exact ⟨hwf.lab, hwf.ptn, hwf.last, mash_lt _ _⟩
  rw [if_neg hb] at hcell
  by_cases hbx : bmax > P.n + 1
  · rw [if_pos hbx] at hcell; cases hcell
  rw [if_neg hbx] at hcell
  simp only [Option.some.injEq] at hcell
  subst hcell
  have hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax := by
    intro j h1 h2
    have e := hr2 j h1 (by omega)
    have := hr3 j h1 (by omega)
    rw [e, Int.toNat_natCast]; omega
  have hbm1 : bmin ≤ bmax := by have := hcnt cell1 (by omega) (by omega); omega
  have hbk : ∀ v, bmin ≤ v → v ≤ bmax →
      fill cnt (zero st.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1 v =
        N cnt cell1 cell2 v := by
    intro v h1 h2
    rw [fill_eq, zero_eq, if_pos ⟨h1, by omega⟩]
    simp [N]
  generalize hS0 : (⟨cell1, -1, fill cnt (zero st.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1,
    st.ptn, st.active, st.numcells, st.hint, st.maxpos, st.longcode, st.posp⟩ : Scan) = S0
  have hinv := ScanInv.init (n := P.n) (level := P.level) (cnt := cnt) (cell1 := cell1) (cell2 := cell2)
    (bmin := bmin) (bmax := bmax) S0 (by rw [← hS0]) (by rw [← hS0]) (by rw [← hS0]; exact hbk)
    (fun j h1 h2 => (hcnt j h1 h2).1) (by rw [← hS0]; exact hwf.last) (by rw [← hS0]; exact hwf.code)
    (Nat.le_of_lt hc)
  have hsc := scan_inv (bmax + 1 - bmin) bmin S0 hinv (Nat.le_refl _) (by omega)
  have hfin := ScanInv.final hsc (Nat.le_of_lt hc) (fun j h1 h2 => (hcnt j h1 h2).2)
  have hpl := place_inv (n := P.n) st.lab hcnt (fun v h1 h2 h3 => hsc.start v h1 (by omega) h3)
    (fun j _ h2 => hwf.lab j (by omega)) (cell2 + 1 - cell1) cell1 _ st.workperm (PlaceInv.init _ _)
    (Nat.le_refl _) (by omega)
  refine ⟨fun i hi => ?_, fun j _ => ?_, hsc.last, hsc.code⟩
  · dsimp only
    rw [copy_eq]
    split
    · rename_i hin
      refine PlaceInv.final hpl ?_ i hin.1 (by omega)
      intro p hp1 hp2
      exact hsc.cover p hp1 (by omega)
    · exact hwf.lab i hi
  · refine scan_ptn P.level cell1 cell2 (fun j x => j < P.n → -2 ^ 31 ≤ x ∧ x < 2 ^ 31) (fun _ _ => hlv)
      _ _ S0 ?_ j (by assumption)
    intro j hj
    rw [← hS0]
    exact hwf.ptn j hj

private theorem sx_add (X Y : BitVec 64) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 X) + Y) = BitVec.setWidth 32 (X + Y) := by
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

private theorem mash_sx (L x : Nat) (hL : L < 2 ^ 63) (hx : x < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x)) +
      (BitVec.ofNat 64 L ^^^ 27421#64)) &&& 32767#32) = BitVec.ofNat 64 (mash L x) := by
  rw [sx_add]
  apply BitVec.eq_of_toNat_eq
  have hxor : L ^^^ 27421 < 2 ^ 64 := Nat.xor_lt_two_pow (by omega) (by omega)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor, BitVec.toNat_ofNat,
    mash, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 27421 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 32767 < 2 ^ 32 by omega)]
  rw [show 32767 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 32), Nat.mod_mod_of_dvd _ (by decide : 2 ^ 15 ∣ 2 ^ 64),
    Nat.add_comm x]

private theorem sw32_64 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem m1_32 : (4294967295#64) = (BitVec.ofInt 32 (-1)).setWidth 64 := by decide

private theorem lea_x1 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 (1 * b) = BitVec.ofNat 64 (a + b) := by
  rw [Nat.one_mul, ← BitVec.ofNat_add]

private theorem lea_zx (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (a + b))) = BitVec.ofNat 64 (a + b) := by
  rw [setWidth_ofNat _ h, setWidth_ofNat' _ h]

variable [Kraken.WellFormedLayout cells]

/-- Sequencing a block with what follows it (as `At.seq` in `CellsLoopA`). -/
private theorem at_seq {pc K : Nat} {s : MachineData} {r : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool}
    {P : MachineState → Prop} (h1 : At pc s (Post K r z m df))
    (h2 : ∀ d : MachineData, d.regs = r → d.zmms = z → d.dmem = m → d.df = df → At K d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hr, hz, hm, hdf⟩
  simp only at hpc hr hz hm hdf
  subst hpc
  exact h2 d hr hz hm hdf

omit [Kraken.WellFormedLayout cells] in
private theorem toInt_ofInt_zero : (BitVec.ofInt 32 0).toInt = 0 := by decide

omit [Kraken.WellFormedLayout cells] in
private theorem toNat_ofInt32' (x : Int) : ((BitVec.ofInt 32 x).toNat : Int) = x % 2 ^ 32 := by
  rw [BitVec.toNat_ofInt]; simp; omega

omit [Kraken.WellFormedLayout cells] in
private theorem ofInt32_succ (x : Int) : BitVec.ofInt 32 x + 1 = BitVec.ofInt 32 (x + 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [show (1 : BitVec 32).toInt = 1 by decide]
  rw [Int.bmod_add_bmod]

/-- Close a region-list equation after a store. -/
syntax "kregs" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
macro_rules
  | `(tactic| kregs [$args,*]) => `(tactic| (
    simp only [Ctx.regions, List.set_cons_succ, List.set_cons_zero, List.getElem_cons_succ,
      List.getElem_cons_zero, $args,*]
    try rfl))

omit [Kraken.WellFormedLayout cells] in
private theorem toNat_ofNat32' (v : Nat) (h : v < 2 ^ 32) : ((BitVec.ofNat 32 v).toNat : Int) = v := by
  simp [Nat.mod_eq_of_lt h]

omit [Kraken.WellFormedLayout cells] in
private theorem a92 (A : BitVec 64) : A + 92#64 = (A + 92) + BitVec.ofNat 64 (4 * 0) := by bv_omega

omit [Kraken.WellFormedLayout cells] in
private theorem a96 (A : BitVec 64) : A + 96#64 = (A + 92) + BitVec.ofNat 64 (4 * 1) := by bv_omega

set_option maxHeartbeats 1000000 in
/-- `blk_gstep1` with `i + c1` below `2 ^ 32` only; `rcx` is then the sign-extended low word. -/
private theorem blk_gstep1x (s : MachineData) (B : BitVec 64) (c1 b i L : Nat) (mc : BitVec 32)
    (h1 : c1 + b < 2 ^ 31) (h2 : i + c1 < 2 ^ 32) (hL : L < 2 ^ 63)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hr15 : s.regs.r15.toBitVec = B) (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 i)
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 L) (hr12 : s.regs.r12.toBitVec = mc.setWidth 64)
    (hm : (Mem.loadInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4).isSome) :
    At 397 s (Post (if (b : Int) ≤ mc.toInt then 408 else 406)
      { s.regs with
          rdx := .ofBitVec (BitVec.ofNat 64 (c1 + b)),
          rcx := .ofBitVec (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (i + c1)))),
          r13 := .ofBitVec (BitVec.ofNat 64 (mash L (i + c1))) }
      s.zmms (Mem.storeInt s.dmem (B + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 c1).toInt) s.df) := by
  unfold At
  sym =>
    kstep 1
    kstep 1
    case mapped => tactic => knorm [hr15, hrbp]; exact hm
    kstep 7
    tactic =>
      knorm [hr8, hrax, hr15, hrbp, hr13, hr12, sw32_64, setWidth_ofNat c1 (by omega), setWidth_ofNat b (by omega),
        setWidth_ofNat i (by omega), lea_x1, lea_zx c1 b (by omega), mash_sx L (i + c1) hL h2]
      rw [le32' _ _ _ _ rfl rfl, toInt_ofNat32 b (by omega)]
      by_cases h : (b : Int) ≤ mc.toInt
      · simp only [h, decide_true, Int.ofNat_le, Int.ofNat_lt, Bool.not_true, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin
      · simp only [h, decide_false, Int.ofNat_le, Int.ofNat_lt, Bool.not_false, ↓reduceIte, Kraken.Effects.All, Bool.false_eq_true]
        kfin

section loops
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (S : St) (r1 : Reg64s) (z : RegZmms) (df : Bool)
  (Q : MachineState → Prop)
include h


omit [Kraken.WellFormedLayout cells] h in
private theorem hint_load {s : St} {m : DataMem} (hm : E.Img s m) (h : E.Ok lc) :
    Mem.loadInt m (E.A + 92#64) 4 = some (s.hint % 2 ^ 32) := by
  rw [a92]; exact h.load_int hm 7 (by simp [Ctx.regions]) (hmf s) rfl 0 (by simp [Ctx.regions])

omit [Kraken.WellFormedLayout cells] h in
private theorem maxpos_load {s : St} {m : DataMem} (hm : E.Img s m) (h : E.Ok lc) :
    Mem.loadInt m (E.A + 96#64) 4 = some (s.maxpos % 2 ^ 32) := by
  rw [a96]; exact h.load_int hm 7 (by simp [Ctx.regions]) (hmf s) rfl 1 (by simp [Ctx.regions])

omit [Kraken.WellFormedLayout cells] h in
private theorem hint_store {s : St} {m : DataMem} (hm : E.Img s m) (h : E.Ok lc) (x : Int) :
    E.Img { s with hint := x } (Mem.storeInt m (E.A + 92#64) 4 (BitVec.ofInt 32 x).toInt) := by
  rw [a92]
  exact h.store_int hm 7 (by simp [Ctx.regions]) (hmf s) rfl 0 (by simp [Ctx.regions]) x _
    (by kregs [hmf_hint])

omit [Kraken.WellFormedLayout cells] h in
private theorem maxpos_store {s : St} {m : DataMem} (hm : E.Img s m) (h : E.Ok lc) (x : Int) :
    E.Img { s with maxpos := x } (Mem.storeInt m (E.A + 96#64) 4 (BitVec.ofInt 32 x).toInt) := by
  rw [a96]
  exact h.store_int hm 7 (by simp [Ctx.regions]) (hmf s) rfl 1 (by simp [Ctx.regions]) x _
    (by kregs [hmf_maxpos])

/-- `.Lzero`: `bucket[i] = 0` for `i ∈ [i, bmax]`. -/
theorem loop_zero (bmax : Nat) (hbx : bmax ≤ E.P.n + 1) (hrsi : r1.rsi.toBitVec = BitVec.ofNat 64 bmax)
    (hr15 : r1.r15.toBitVec = E.bucket) (res : Nat → Int)
    (cont : ∀ d : MachineData, d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 (bmax + 1)) } →
      d.zmms = z → d.df = df → E.Img { S with bucket := res } d.dmem → At 383 d Q) :
    ∀ t i (b : Nat → Int) (d : MachineData), i + t = bmax + 1 → 0 < t → zero b t i = res →
      d.regs = { r1 with rax := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img { S with bucket := b } d.dmem → At 378 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  intro t
  induction t with
  | zero => intro i b d _ ht; omega
  | succ t ih =>
    intro i b d hk _ hres hd hz hdf himg
    have hl : Mem.loadInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * i)) 4 = some (b i % 2 ^ 32) :=
      h.load_int himg 5 (by simp [Ctx.regions]) b rfl i (by simp [Ctx.regions]; omega)
    refine at_seq (blk_zero d E.bucket i bmax (by omega) (by omega) (by rw [hd]) (by rw [hd]; exact hrsi)
      (by rw [hd]; exact hr15) (by rw [hl]; rfl)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have himg1 : E.Img { S with bucket := upd b i 0 } d1.dmem := by
      rw [hm1, ← toInt_ofInt_zero]
      exact h.store_int himg 5 (by simp [Ctx.regions]) b rfl i (by simp [Ctx.regions]; omega) _ _ rfl
    have hres' : zero (upd b i 0) t (i + 1) = res := hres
    by_cases hc : i + 1 ≤ bmax
    · rw [if_pos hc]
      exact ih (i + 1) _ d1 (by omega) (by omega) hres' (by rw [hr1, hd]) (by rw [hz1, hz])
        (by rw [hdf1, hdf]) himg1
    · rw [if_neg hc]
      have ht0 : t = 0 := by omega
      subst ht0
      have hi : i = bmax := by omega
      subst hi
      refine cont d1 (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
      rw [← hres']; exact himg1

/-- `.Lfill`: `++bucket[count[i]]` for `i ∈ [i, cell2]`. -/
theorem loop_fill (lo cell2 : Nat) (hc2 : cell2 < E.P.n)
    (hcnt : ∀ j, lo ≤ j → j ≤ cell2 → 0 ≤ S.count j ∧ S.count j ≤ E.P.n + 1)
    (hrbx : r1.rbx.toBitVec = E.count) (hr15 : r1.r15.toBitVec = E.bucket)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (res : Nat → Int)
    (cont : ∀ (d : MachineData) (a : UInt64),
      d.regs = { r1 with rdx := a, rax := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { S with bucket := res } d.dmem → At 390 d Q) :
    ∀ t i (b : Nat → Int) (d : MachineData) (a : UInt64), i + t = cell2 + 1 → 0 < t → lo ≤ i →
      fill S.count b t i = res →
      d.regs = { r1 with rdx := a, rax := .ofBitVec (BitVec.ofNat 64 i) } → d.zmms = z → d.df = df →
      E.Img { S with bucket := b } d.dmem → At 384 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  intro t
  induction t with
  | zero => intro i b d a _ ht; omega
  | succ t ih =>
    intro i b d a hk _ hlo hres hd hz hdf himg
    obtain ⟨hc0, hc1⟩ := hcnt i hlo (by omega)
    have hcv : S.count i = ((S.count i).toNat : Int) := (Int.toNat_of_nonneg hc0).symm
    have hl : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (S.count i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) S.count rfl i (by simp [Ctx.regions]; omega)
    have hlb : Mem.loadInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * (S.count i).toNat)) 4 =
        some (b (S.count i).toNat % 2 ^ 32) :=
      h.load_int himg 5 (by simp [Ctx.regions]) b rfl (S.count i).toNat (by simp [Ctx.regions]; omega)
    refine at_seq (blk_fill d E.count E.bucket i (S.count i).toNat cell2 (BitVec.ofInt 32 (b (S.count i).toNat))
      (by omega) (by omega) (by omega) (by rw [hd]; exact hrbx) (by rw [hd]) (by rw [hd]; exact hr15)
      (by rw [hd]; exact hr9) ?_ ?_) ?_
    · rw [hl, toNat_ofNat32' _ (by omega)]; congr 1; omega
    · rw [hlb, toNat_ofInt32']
    intro d1 hr1 hz1 hm1 hdf1
    have himg1 : E.Img { S with bucket := upd b (S.count i).toNat (b (S.count i).toNat + 1) } d1.dmem := by
      rw [hm1, ofInt32_succ]
      exact h.store_int himg 5 (by simp [Ctx.regions]) b rfl _ (by simp [Ctx.regions]; omega) _ _ rfl
    have hres' : fill S.count (upd b (S.count i).toNat (b (S.count i).toNat + 1)) t (i + 1) = res := hres
    by_cases hc : i + 1 ≤ cell2
    · rw [if_pos hc]
      exact ih (i + 1) _ d1 _ (by omega) (by omega) (by omega) hres' (by rw [hr1, hd]) (by rw [hz1, hz])
        (by rw [hdf1, hdf]) himg1
    · rw [if_neg hc]
      have ht0 : t = 0 := by omega
      subst ht0
      have hi : i = cell2 := by omega
      subst hi
      refine cont d1 _ (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
      rw [← hres']; exact himg1

/-- The memory image during the group scan. -/
def scanSt (S : St) (sc : Scan) : St :=
  { S with bucket := sc.bucket, ptn := sc.ptn, active := sc.active, numcells := sc.numcells,
           hint := sc.hint, maxpos := sc.maxpos, posp := sc.posp }

omit [Kraken.WellFormedLayout cells] h in
/-- The native group step, case by case, is the model's `scanStep` on the image. -/
theorem step_st (level : Int) (sc sc2 sc3 : Scan) (i c1 b cell1 cell2 : Nat) (hb0 : 0 < b)
    (hsc1 : sc.c1 = c1) (hsb : sc.bucket i = b)
    (hsc2 : sc2 = if (b : Int) > sc.maxcell then
        { sc with bucket := upd sc.bucket i (c1 : Int), maxcell := b, maxpos := c1 }
        else { sc with bucket := upd sc.bucket i (c1 : Int) })
    (hsc3 : sc3 = if c1 = cell1 then sc2 else
        { sc2 with active := addElt sc2.active c1, numcells := sc2.numcells + 1,
                   hint := if b = 1 then (c1 : Int) else sc2.hint }) :
    scanSt S { (if ((c1 + b : Nat) : Int) ≤ cell2 then { sc3 with ptn := upd sc3.ptn (c1 + b - 1) level } else sc3)
        with posp := upd sc3.posp c1 (((c1 + b : Nat) : Int) - 1) } =
      scanSt S (scanStep level cell1 cell2 i sc) := by
  subst hsc3 hsc2
  have hb' : sc.bucket i ≠ 0 := by omega
  rw [scanStep_eq _ _ _ _ _ hb']
  simp only [scanSt, hsc1, hsb]
  have hidx : ((c1 : Int) + b).toNat = c1 + b := by omega
  by_cases hc : c1 = cell1
  · subst hc
    by_cases hgt : (b : Int) > sc.maxcell <;> by_cases hp : (c1 : Int) + b ≤ cell2 <;> simp [hgt, hp, hidx]
  · have hcI : ¬ ((c1 : Int) = cell1) := by omega
    have hbI : ((b : Int) = 1) ↔ b = 1 := by omega
    by_cases hgt : (b : Int) > sc.maxcell <;> by_cases hp : (c1 : Int) + b ≤ cell2 <;>
      by_cases hb1 : b = 1 <;> (simp [hgt, hp, hidx, hc, hcI, hbI]; try simp [hb1])

/-- Instructions 384-396: `ptn[c2 - 1] = level` if the group ends inside the cell;
    `posp[c1] = c2 - 1`; `c1 = c2`. -/
theorem grp_ptn (sc : Scan) (c1 c2 cell2 : Nat) (h1 : 1 ≤ c2) (h2 : c2 < 2 ^ 31) (hc2 : cell2 < E.P.n)
    (hc1 : c1 < E.P.n) (d : MachineData) (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hr15 : d.regs.r15.toBitVec = E.bucket)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) (hrdi : d.regs.rdi.toBitVec = E.A)
    (himg : E.Img (scanSt S sc) d.dmem)
    (cont : ∀ (d' : MachineData) (a b e : UInt64),
      d'.regs = { d.regs with rax := a, rcx := b, r11 := e, r8 := .ofBitVec (BitVec.ofNat 64 c2) } →
      d'.zmms = d.zmms → d'.df = d.df →
      E.Img (scanSt S { (if (c2 : Int) ≤ cell2 then { sc with ptn := upd sc.ptn (c2 - 1) E.P.level } else sc)
        with posp := upd sc.posp c1 ((c2 : Int) - 1) }) d'.dmem → At 439 d' Q) :
    At 426 d Q := by
  have hn31 := h.n_lt
  -- `.Lpast`, from either branch
  have past : ∀ (sc2 : Scan) (d2 : MachineData) (a b e : UInt64),
      d2.regs = { d.regs with rax := a, rcx := b, r11 := e } → d2.zmms = d.zmms → d2.df = d.df →
      E.Img (scanSt S sc2) d2.dmem →
      (∀ (d' : MachineData) (a b e : UInt64),
        d'.regs = { d.regs with rax := a, rcx := b, r11 := e, r8 := .ofBitVec (BitVec.ofNat 64 c2) } →
        d'.zmms = d.zmms → d'.df = d.df →
        E.Img (scanSt S { sc2 with posp := upd sc2.posp c1 ((c2 : Int) - 1) }) d'.dmem → At 439 d' Q) →
      At 433 d2 Q := by
    intro sc2 d2 a b e hr2 hz2 hdf2 himg2 k
    have hl : Mem.loadInt d2.dmem (E.bucket + BitVec.ofNat 64 (4 * (E.P.n + 2)) + BitVec.ofNat 64 (4 * c1)) 4 =
        some (sc2.posp c1 % 2 ^ 32) :=
      h.load_int himg2 8 (by simp [Ctx.regions]) sc2.posp rfl c1 (by simp [Ctx.regions]; omega)
    refine at_seq (blk_gpos d2 E.A E.bucket E.P.n c1 c2 hn31 h1 h2 (by omega) (by rw [hr2]; exact hrdi)
      (by rw [hr2]; exact hr15) (by rw [hr2]; exact hr8) (by rw [hr2]; exact hrdx)
      (by rw [toNat_ofNat32' _ (by omega)]; exact (h.load_struct himg2 80 4 (by omega)).trans h.f_n)
      (by rw [hl]; rfl)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine k d3 _ _ _ (by rw [hr3, hr2]) (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) ?_
    rw [hm3, show (BitVec.ofNat 32 (c2 - 1)).toInt = (BitVec.ofInt 32 ((c2 : Int) - 1)).toInt by
      rw [show ((c2 : Int) - 1) = ((c2 - 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]]
    exact h.store_int himg2 8 (by simp [Ctx.regions]) sc2.posp rfl c1 (by simp [Ctx.regions]; omega) _ _ rfl
  refine at_seq (blk_gptn d c2 cell2 h2 (by omega) hrdx hr9) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hc : cell2 < c2
  · rw [if_pos hc]
    refine past sc d1 d.regs.rax d.regs.rcx d.regs.r11 (by rw [hr1]) (by rw [hz1]) (by rw [hdf1])
      (by rw [hm1]; exact himg) ?_
    intro d' a b e hr' hz' hdf' himg'
    refine cont d' a b e hr' hz' hdf' ?_
    rw [if_neg (by omega)]; exact himg'
  · rw [if_neg hc]
    have h16 : Mem.loadInt d1.dmem (E.A + 16#64) 8 = some (E.ptn.toNat : Int) := by
      rw [hm1, h.load_struct himg 16 8 (by omega)]; exact h.p_ptn
    have h72 : Mem.loadInt d1.dmem (E.A + 72#64) 4 = some ((BitVec.ofInt 32 E.P.level).toNat : Int) := by
      rw [hm1, h.load_struct himg 72 4 (by omega), toNat_ofInt32']; exact h.f_level
    have hl : Mem.loadInt d.dmem (E.ptn + BitVec.ofNat 64 (4 * (c2 - 1))) 4 = some (sc.ptn (c2 - 1) % 2 ^ 32) :=
      h.load_int himg 1 (by simp [Ctx.regions]) sc.ptn rfl (c2 - 1) (by simp [Ctx.regions]; omega)
    refine at_seq (blk_gptnw d1 E.A E.ptn (BitVec.ofInt 32 E.P.level) c2 h1 h2 (by rw [hr1]; exact hrdi)
      (by rw [hr1]; exact hrdx) h16 h72 (by rw [hm1, hl]; rfl)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine past { sc with ptn := upd sc.ptn (c2 - 1) E.P.level } d2 _ _ _ (by rw [hr2, hr1]) (by rw [hz2, hz1])
      (by rw [hdf2, hdf1]) ?_ ?_
    · rw [hm2, hm1]
      exact h.store_int himg 1 (by simp [Ctx.regions]) sc.ptn rfl (c2 - 1) (by simp [Ctx.regions]; omega) _ _ rfl
    intro d' a b e hr' hz' hdf' himg'
    refine cont d' a b e hr' hz' hdf' ?_
    rw [if_pos (by omega)]; exact himg'

/-- Instructions 372-383 on the image: `++*numcells`, `ADDELEMENT(active, c1)`. -/
theorem grp_add (sc : Scan) (c1 : Nat) (hc1 : c1 < E.P.n) (d : MachineData)
    (hrdi : d.regs.rdi.toBitVec = E.A) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (himg : E.Img (scanSt S sc) d.dmem)
    (cont : ∀ (d' : MachineData) (a e f : UInt64),
      d'.regs = { d.regs with rax := a, r11 := e, rcx := f } → d'.zmms = d.zmms → d'.df = d.df →
      E.Img (scanSt S { sc with active := addElt sc.active c1, numcells := sc.numcells + 1 }) d'.dmem →
      At 426 d' Q) :
    At 414 d Q := by
  have hn31 := h.n_lt
  have hnm := h.n_le
  have h24 : Mem.loadInt d.dmem (E.A + 24#64) 8 = some (E.nc.toNat : Int) := by
    rw [h.load_struct himg 24 8 (by omega)]; exact h.p_nc
  have hy : Mem.loadInt d.dmem (E.nc + BitVec.ofNat 64 (4 * 0)) 4 = some (ncf (scanSt S sc) 0 % 2 ^ 32) :=
    h.load_int himg 2 (by simp [Ctx.regions]) (ncf (scanSt S sc)) rfl 0 (by simp [Ctx.regions])
  simp only [Nat.mul_zero, BitVec.add_zero] at hy
  have himg1 : E.Img (scanSt S { sc with numcells := sc.numcells + 1 })
      (Mem.storeInt d.dmem E.nc 4 (BitVec.ofInt 32 (sc.numcells + 1)).toInt) := by
    have := h.store_int himg 2 (by simp [Ctx.regions]) (ncf (scanSt S sc)) rfl 0 (by simp [Ctx.regions])
      (sc.numcells + 1) (scanSt S { sc with numcells := sc.numcells + 1 }) (by
        rw [show scanSt S { sc with numcells := sc.numcells + 1 } =
          { scanSt S sc with numcells := sc.numcells + 1 } from rfl]
        kregs [ncf_upd])
    rw [show E.nc = E.nc + BitVec.ofNat 64 (4 * 0) by simp]
    exact this
  have h40 : Mem.loadInt (Mem.storeInt d.dmem E.nc 4 (BitVec.ofInt 32 (sc.numcells + 1)).toInt)
      (E.A + 40#64) 8 = some (E.active.toNat : Int) :=
    (h.load_struct himg1 40 8 (by omega)).trans h.p_active
  have hw := h.load_word himg1 (c1 / 64) (by omega)
  refine at_seq (blk_gwide d E.A E.nc E.active ((scanSt S { sc with numcells := sc.numcells + 1 }).active (c1 / 64))
    c1 (BitVec.ofInt 32 sc.numcells) (by omega) hrdi hr8 h24 ?_ ?_ ?_) ?_
  · rw [hy, toNat_ofInt32']; rfl
  · rw [ofInt32_succ]; exact h40
  · rw [ofInt32_succ]; exact hw
  intro d1 hr1 hz1 hm1 hdf1
  refine cont d1 _ _ _ (by rw [hr1]) hz1 hdf1 ?_
  rw [hm1, ofInt32_succ]
  exact h.store_word himg1 (c1 / 64) (by omega) _ _ rfl

/-- Instructions 366-383: a group other than the first: `hint` if a singleton, then
    `++*numcells` and `ADDELEMENT(active, c1)`. -/
theorem grp_first (sc : Scan) (c1 cell1 b : Nat) (hc1 : c1 < E.P.n) (hb : b < 2 ^ 32) (hcl : cell1 < 2 ^ 32)
    (d : MachineData) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell1)
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hrdi : d.regs.rdi.toBitVec = E.A) (himg : E.Img (scanSt S sc) d.dmem)
    (cont : ∀ (d' : MachineData) (a e f : UInt64),
      d'.regs = { d.regs with rax := a, r11 := e, rcx := f } → d'.zmms = d.zmms → d'.df = d.df →
      E.Img (scanSt S (if c1 = cell1 then sc else
        { sc with active := addElt sc.active c1, numcells := sc.numcells + 1,
                  hint := if b = 1 then (c1 : Int) else sc.hint })) d'.dmem →
      At 426 d' Q) :
    At 408 d Q := by
  have hn31 := h.n_lt
  refine at_seq (blk_gfirst d cell1 c1 hcl (by omega) hr14 hr8) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hc : c1 = cell1
  · rw [if_pos hc]
    refine cont d1 d.regs.rax d.regs.r11 d.regs.rcx (by rw [hr1]) hz1 hdf1 ?_
    rw [if_pos hc, hm1]; exact himg
  rw [if_neg hc]
  refine at_seq (blk_gone d1 b hb (by rw [hr1]; exact hrax)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  by_cases hb1 : b = 1
  · rw [if_pos hb1]
    refine at_seq (blk_ghint d2 E.A c1 (by omega) (by rw [hr2, hr1]; exact hrdi) (by rw [hr2, hr1]; exact hr8)
      (by rw [hm2, hm1, hint_load himg h]; rfl)) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have himg3 : E.Img (scanSt S { sc with hint := (c1 : Int) }) d3.dmem := by
      rw [hm3, hm2, hm1, ← BitVec.ofInt_natCast]; exact hint_store himg h _
    refine grp_add h S Q _ c1 hc1 d3 (by rw [hr3, hr2, hr1]; exact hrdi) (by rw [hr3, hr2, hr1]; exact hr8)
      himg3 ?_
    intro d4 a e f hr4 hz4 hdf4 himg4
    refine cont d4 a e f (by rw [hr4, hr3, hr2, hr1]) (by rw [hz4, hz3, hz2, hz1])
      (by rw [hdf4, hdf3, hdf2, hdf1]) ?_
    rw [if_neg hc, if_pos hb1]; exact himg4
  · rw [if_neg hb1]
    refine grp_add h S Q sc c1 hc1 d2 (by rw [hr2, hr1]; exact hrdi) (by rw [hr2, hr1]; exact hr8)
      (by rw [hm2, hm1]; exact himg) ?_
    intro d4 a e f hr4 hz4 hdf4 himg4
    refine cont d4 a e f (by rw [hr4, hr2, hr1]) (by rw [hz4, hz2, hz1]) (by rw [hdf4, hdf2, hdf1]) ?_
    rw [if_neg hc, if_neg hb1]; exact himg4

omit [Kraken.WellFormedLayout cells] h in
private theorem sw_ofInt_nat (b : Nat) (hb : b < 2 ^ 32) :
    (BitVec.ofInt 32 (b : Int)).setWidth 64 = BitVec.ofNat 64 b := by
  rw [BitVec.ofInt_natCast, setWidth_ofNat' b hb]

/-- Instructions 355-396: a nonempty group, as the model's `scanStep`. -/
theorem grp_body (sc : Scan) (i c1 b cell1 cell2 : Nat) (hb0 : 0 < b) (hcb : c1 + b ≤ cell2 + 1)
    (hc2 : cell2 < E.P.n) (hc1lo : cell1 ≤ c1) (hi : i ≤ E.P.n + 1) (hsc1 : sc.c1 = c1)
    (hsb : sc.bucket i = b) (hmc : -1 ≤ sc.maxcell ∧ sc.maxcell < 2 ^ 31) (hlc : sc.longcode < 32768)
    (d : MachineData) (hrdi : d.regs.rdi.toBitVec = E.A) (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b) (hr15 : d.regs.r15.toBitVec = E.bucket)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 i)
    (hr13 : d.regs.r13.toBitVec = BitVec.ofNat 64 sc.longcode)
    (hr12 : d.regs.r12.toBitVec = (BitVec.ofInt 32 sc.maxcell).setWidth 64)
    (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell1) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (himg : E.Img (scanSt S sc) d.dmem)
    (cont : ∀ (d' : MachineData) (a b' c e : UInt64),
      d'.regs = { d.regs with
        rax := a, rcx := b', rdx := c, r11 := e, r8 := .ofBitVec (BitVec.ofNat 64 (c1 + b)),
        r12 := .ofBitVec ((BitVec.ofInt 32 (if (b : Int) > sc.maxcell then b else sc.maxcell)).setWidth 64),
        r13 := .ofBitVec (BitVec.ofNat 64 (mash sc.longcode (i + c1))) } →
      d'.zmms = d.zmms → d'.df = d.df →
      E.Img (scanSt S (scanStep E.P.level cell1 cell2 i sc)) d'.dmem → At 439 d' Q) :
    At 397 d Q := by
  have hn31 := h.n_lt
  have hl : Mem.loadInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * i)) 4 = some (sc.bucket i % 2 ^ 32) :=
    h.load_int himg 5 (by simp [Ctx.regions]) sc.bucket rfl i (by simp [Ctx.regions]; omega)
  have := h.n_le; have := h.m_lt
  refine at_seq (blk_gstep1x d E.bucket c1 b i sc.longcode (BitVec.ofInt 32 sc.maxcell) (by omega) (by omega)
    (by omega) hr8 hrax hr15 hrbp hr13 hr12 (by rw [hl]; rfl)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have himg1 : E.Img (scanSt S { sc with bucket := upd sc.bucket i (c1 : Int) }) d1.dmem := by
    rw [hm1, show (BitVec.ofNat 32 c1).toInt = (BitVec.ofInt 32 (c1 : Int)).toInt by rw [BitVec.ofInt_natCast]]
    exact h.store_int himg 5 (by simp [Ctx.regions]) sc.bucket rfl i (by simp [Ctx.regions]; omega) (c1 : Int)
      (scanSt S { sc with bucket := upd sc.bucket i (c1 : Int) }) rfl
  rw [toInt_ofInt32 _ (by omega) hmc.2]
  -- from `.Lsmall` on, for either outcome of the comparison
  have hk : ∀ (sc2 : Scan) (d2 : MachineData),
      sc2 = (if (b : Int) > sc.maxcell then
        { sc with bucket := upd sc.bucket i (c1 : Int), maxcell := b, maxpos := c1 }
        else { sc with bucket := upd sc.bucket i (c1 : Int) }) →
      d2.regs = { d1.regs with
        r12 := .ofBitVec ((BitVec.ofInt 32 (if (b : Int) > sc.maxcell then b else sc.maxcell)).setWidth 64) } →
      d2.zmms = d1.zmms → d2.df = d1.df → E.Img (scanSt S sc2) d2.dmem → At 408 d2 Q := by
    intro sc2 d2 hsc2 hr2 hz2 hdf2 himg2
    refine grp_first h S Q sc2 c1 cell1 b (by omega) (by omega) (by omega) d2
      (by rw [hr2, hr1]; exact hr14) (by rw [hr2, hr1]; exact hr8) (by rw [hr2, hr1]; exact hrax)
      (by rw [hr2, hr1]; exact hrdi) himg2 ?_
    intro d3 a3 e3 f3 hr3 hz3 hdf3 himg3
    refine grp_ptn h S Q _ c1 (c1 + b) cell2 (by omega) (by omega) hc2 (by omega) d3
      (by rw [hr3, hr2, hr1]) (by rw [hr3, hr2, hr1]; exact hr8) (by rw [hr3, hr2, hr1]; exact hr15)
      (by rw [hr3, hr2, hr1]; exact hr9) (by rw [hr3, hr2, hr1]; exact hrdi) himg3 ?_
    intro d4 a4 b4 e4 hr4 hz4 hdf4 himg4
    refine cont d4 d4.regs.rax d4.regs.rcx d4.regs.rdx d4.regs.r11 (by rw [hr4, hr3, hr2, hr1])
      (by rw [hz4, hz3, hz2, hz1]) (by rw [hdf4, hdf3, hdf2, hdf1]) ?_
    refine Ctx.img_congr (congrArg E.regions ?_) himg4
    exact step_st S E.P.level sc sc2 _ i c1 b cell1 cell2 hb0 hsc1 hsb hsc2 rfl
  by_cases hm : (b : Int) ≤ sc.maxcell
  · rw [if_pos hm]
    have e12 : d.regs.r12 = .ofBitVec ((BitVec.ofInt 32 sc.maxcell).setWidth 64) :=
      uint64_ext (by rw [hr12])
    refine hk _ d1 (by rw [if_neg (by omega)]) ?_ rfl rfl himg1
    rw [if_neg (show ¬ (b : Int) > sc.maxcell by omega), hr1, ← e12]
  · rw [if_neg hm]
    refine at_seq (blk_gmax d1 E.A c1 b (by omega) (by omega) (by rw [hr1]; exact hrax)
      (by rw [hr1]; exact hrdi) (by rw [hr1]; exact hr8) (by rw [maxpos_load himg1 h]; rfl)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine hk _ d2 (by rw [if_pos (by omega)]) ?_ (by rw [hz2]) (by rw [hdf2]) ?_
    · rw [hr2, if_pos (show (b : Int) > sc.maxcell by omega), sw_ofInt_nat b (by omega)]
    · rw [hm2, ← BitVec.ofInt_natCast]
      exact maxpos_store himg1 h _

/-- Instructions 351-400: the group scan, from bucket index `i` to `bmax`. -/
theorem loop_grp (cnt : Nat → Int) (cell1 cell2 bmin bmax : Nat) (hc2 : cell2 < E.P.n)
    (hbx : bmax ≤ E.P.n + 1)
    (hrsi : r1.rsi.toBitVec = BitVec.ofNat 64 bmax) (hr15 : r1.r15.toBitVec = E.bucket)
    (hrdi : r1.rdi.toBitVec = E.A) (hr14 : r1.r14.toBitVec = BitVec.ofNat 64 cell1)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (res : Scan)
    (cont : ∀ (d : MachineData) (a b c e f g k : UInt64),
      d.regs = { r1 with
        rax := a, rcx := b, rdx := c, r11 := e, rbp := f, r8 := g, r12 := k,
        r13 := .ofBitVec (BitVec.ofNat 64 res.longcode) } →
      d.zmms = z → d.df = df → E.Img (scanSt S res) d.dmem → At 443 d Q) :
    ∀ t i (sc : Scan) (d : MachineData) (a b c e : UInt64), i + t = bmax + 1 → 0 < t → bmin ≤ i →
      scan E.P.level cell1 cell2 t i sc = res →
      ScanInv E.P.n E.P.level cnt cell1 cell2 bmin bmax i sc →
      d.regs = { r1 with
        rax := a, rcx := b, rdx := c, r11 := e, rbp := .ofBitVec (BitVec.ofNat 64 i),
        r8 := .ofBitVec (BitVec.ofNat 64 sc.c1.toNat),
        r12 := .ofBitVec ((BitVec.ofInt 32 sc.maxcell).setWidth 64),
        r13 := .ofBitVec (BitVec.ofNat 64 sc.longcode) } →
      d.zmms = z → d.df = df → E.Img (scanSt S sc) d.dmem → At 393 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  intro t
  induction t with
  | zero => intro i sc d a b c e _ ht; omega
  | succ t ih =>
    intro i sc d a b c e hk _ hlo hres hinv hd hz hdf himg
    obtain ⟨hb, hNle, hpos⟩ := hinv.visit (by omega)
    have hc1lo := hinv.c1_lo
    have hcode := hinv.code
    have hmc : -1 ≤ sc.maxcell ∧ sc.maxcell < 2 ^ 31 := by
      rcases hinv.max with ⟨-, h1⟩ | ⟨h1, h2, -⟩ <;> omega
    obtain ⟨c1, hc1n⟩ : ∃ c1 : Nat, sc.c1 = c1 := ⟨sc.c1.toNat, by omega⟩
    rw [hc1n, Int.toNat_natCast] at hd
    have hl : Mem.loadInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * i)) 4 = some (sc.bucket i % 2 ^ 32) :=
      h.load_int himg 5 (by simp [Ctx.regions]) sc.bucket rfl i (by simp [Ctx.regions]; omega)
    have hres' : scan E.P.level cell1 cell2 t (i + 1) (scanStep E.P.level cell1 cell2 i sc) = res := hres
    have hinv' := hinv.step hlo (by omega)
    -- from `.Lnext` (141) with the stepped scan state
    have hnext : ∀ (d2 : MachineData) (a b c e : UInt64),
        d2.regs = { r1 with
          rax := a, rcx := b, rdx := c, r11 := e, rbp := .ofBitVec (BitVec.ofNat 64 i),
          r8 := .ofBitVec (BitVec.ofNat 64 (scanStep E.P.level cell1 cell2 i sc).c1.toNat),
          r12 := .ofBitVec ((BitVec.ofInt 32 (scanStep E.P.level cell1 cell2 i sc).maxcell).setWidth 64),
          r13 := .ofBitVec (BitVec.ofNat 64 (scanStep E.P.level cell1 cell2 i sc).longcode) } →
        d2.zmms = z → d2.df = df → E.Img (scanSt S (scanStep E.P.level cell1 cell2 i sc)) d2.dmem →
        At 439 d2 Q := by
      intro d2 a2 b2 c2 e2 hd2 hz2 hdf2 himg2
      refine at_seq (blk_gnext d2 i bmax (by omega) (by omega) (by rw [hd2]) (by rw [hd2]; exact hrsi)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      by_cases hc : i + 1 ≤ bmax
      · rw [if_pos hc]
        exact ih (i + 1) _ d3 a2 b2 c2 e2 (by omega) (by omega) (by omega) hres' hinv' (by rw [hr3, hd2])
          (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) (by rw [hm3]; exact himg2)
      · rw [if_neg hc]
        have ht0 : t = 0 := by omega
        subst ht0
        have e0 : scanStep E.P.level cell1 cell2 i sc = res := hres'
        refine cont d3 a2 b2 c2 e2 _ _ _ (by rw [hr3, hd2, e0]) (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) ?_
        rw [hm3, ← e0]; exact himg2
    refine at_seq (blk_gload d E.bucket i (N cnt cell1 cell2 i) (by omega) (by rw [hd]; exact hr15) (by rw [hd])
      ?_) ?_
    · rw [hl, hb, toNat_ofNat32' _ (by omega)]; congr 1; omega
    intro d1 hr1 hz1 hm1 hdf1
    by_cases hN : N cnt cell1 cell2 i = 0
    · rw [if_pos hN]
      have e0 : scanStep E.P.level cell1 cell2 i sc = sc := by simp [scanStep, hb, hN]
      refine hnext d1 _ b c e (by rw [hr1, hd, e0, hc1n, Int.toNat_natCast]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
      rw [hm1, e0]; exact himg
    · rw [if_neg hN]
      have hbne : sc.bucket i ≠ 0 := by omega
      have hp := hpos (by omega)
      refine grp_body h S Q sc i c1 (N cnt cell1 cell2 i) cell1 cell2 (by omega) (by omega) hc2 (by omega)
        (by omega) hc1n hb hmc hcode d1 (by rw [hr1, hd]; exact hrdi) (by rw [hr1, hd]) (by rw [hr1])
        (by rw [hr1, hd]; exact hr15) (by rw [hr1, hd]) (by rw [hr1, hd]) (by rw [hr1, hd])
        (by rw [hr1, hd]; exact hr14) (by rw [hr1, hd]; exact hr9) (by rw [hm1]; exact himg) ?_
      intro d2 a2 b2 c2 e2 hr2 hz2 hdf2 himg2
      have e1 : ((c1 : Int) + (N cnt cell1 cell2 i : Int)).toNat = c1 + N cnt cell1 cell2 i := by omega
      refine hnext d2 a2 b2 c2 e2 ?_ (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf]) himg2
      rw [hr2, hr1, hd, scanStep_eq _ _ _ _ _ hbne]
      simp only [hc1n, hb, e1, Int.toNat_natCast]

/-- Instructions 407-416: the placement loop, from `i` to `cell2`. -/
theorem loop_place (Sv : Nat → Int) (cell1 cell2 bmin bmax : Nat) (hc2 : cell2 < E.P.n)
    (hbx : bmax ≤ E.P.n + 1)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (S.count j).toNat ∧ (S.count j).toNat ≤ bmax)
    (hcnt0 : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ S.count j)
    (hS : ∀ v, bmin ≤ v → v ≤ bmax → 0 < N S.count cell1 cell2 v →
      (cell1 : Int) ≤ Sv v ∧ Sv v + N S.count cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ S.lab j ∧ S.lab j < E.P.n)
    (hrbx : r1.rbx.toBitVec = E.count) (hr15 : r1.r15.toBitVec = E.bucket)
    (hr10 : r1.r10.toBitVec = E.lab) (hr11 : r1.r11.toBitVec = E.wp)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (res : (Nat → Int) × (Nat → Int))
    (cont : ∀ (d : MachineData) (a c g : UInt64),
      d.regs = { r1 with rdx := a, rcx := c, r8 := g, rax := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { S with bucket := res.1, workperm := res.2 } d.dmem → At 459 d Q) :
    ∀ t i (bk wp : Nat → Int) (d : MachineData) (a c g : UInt64), i + t = cell2 + 1 → 0 < t → cell1 ≤ i →
      place S.count S.lab t i bk wp = res →
      PlaceInv E.P.n S.count cell1 cell2 bmin bmax Sv i bk wp →
      d.regs = { r1 with rdx := a, rcx := c, r8 := g, rax := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { S with bucket := bk, workperm := wp } d.dmem → At 449 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  intro t
  induction t with
  | zero => intro i bk wp d a c g _ ht; omega
  | succ t ih =>
    intro i bk wp d a c g hk _ hlo hres hinv hd hz hdf himg
    obtain ⟨hb1, hb2, hinv'⟩ := hinv.step S.lab hlo (by omega) hcnt hS (hlab i hlo (by omega))
    have hc0 := hcnt0 i hlo (by omega)
    have hcb := (hcnt i hlo (by omega)).2
    have hl : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (S.count i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) S.count rfl i (by simp [Ctx.regions]; omega)
    have hlb : Mem.loadInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * (S.count i).toNat)) 4 =
        some (bk (S.count i).toNat % 2 ^ 32) :=
      h.load_int himg 5 (by simp [Ctx.regions]) bk rfl (S.count i).toNat (by simp [Ctx.regions]; omega)
    have himg1 : E.Img { S with bucket := upd bk (S.count i).toNat (bk (S.count i).toNat + 1), workperm := wp }
        (Mem.storeInt d.dmem (E.bucket + BitVec.ofNat 64 (4 * (S.count i).toNat)) 4
          (BitVec.ofNat 32 ((bk (S.count i).toNat).toNat + 1)).toInt) := by
      rw [show BitVec.ofNat 32 ((bk (S.count i).toNat).toNat + 1) = BitVec.ofInt 32 (bk (S.count i).toNat + 1) by
        rw [← BitVec.ofInt_natCast]; congr 1; omega]
      exact h.store_int himg 5 (by simp [Ctx.regions]) bk rfl _ (by simp [Ctx.regions]; omega) _ _ rfl
    have hv := h.load_int himg1 0 (by simp [Ctx.regions]) S.lab rfl i (by simp [Ctx.regions]; omega)
    have hw := h.load_int himg1 6 (by simp [Ctx.regions]) wp rfl (bk (S.count i).toNat).toNat
      (by simp [Ctx.regions]; omega)
    refine at_seq (blk_place d E.count E.bucket E.lab E.wp i (S.count i).toNat (bk (S.count i).toNat).toNat cell2
      (BitVec.ofInt 32 (S.lab i)) (by omega) (by omega) (by omega) (by omega) (by rw [hd]; exact hrbx) (by rw [hd])
      (by rw [hd]; exact hr15) (by rw [hd]; exact hr10) (by rw [hd]; exact hr11) (by rw [hd]; exact hr9)
      ?_ ?_ ?_ ?_) ?_
    · rw [hl, toNat_ofNat32' _ (by omega)]; congr 1; omega
    · rw [hlb, toNat_ofNat32' _ (by omega)]; congr 1; omega
    · rw [toNat_ofInt32']; exact hv
    · simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at hw; rw [hw]; rfl
    intro d1 hr1 hz1 hm1 hdf1
    have himg2 : E.Img { S with
        bucket := upd bk (S.count i).toNat (bk (S.count i).toNat + 1),
        workperm := upd wp (bk (S.count i).toNat).toNat (S.lab i) } d1.dmem := by
      rw [hm1]
      exact h.store_int himg1 6 (by simp [Ctx.regions]) wp rfl _ (by simp [Ctx.regions]; omega) _ _ rfl
    have hres' : place S.count S.lab t (i + 1) (upd bk (S.count i).toNat (bk (S.count i).toNat + 1))
        (upd wp (bk (S.count i).toNat).toNat (S.lab i)) = res := hres
    by_cases hc : i + 1 ≤ cell2
    · rw [if_pos hc]
      exact ih (i + 1) _ _ d1 _ _ _ (by omega) (by omega) (by omega) hres' hinv' (by rw [hr1, hd])
        (by rw [hz1, hz]) (by rw [hdf1, hdf]) himg2
    · rw [if_neg hc]
      have ht0 : t = 0 := by omega
      subst ht0
      have hi : i = cell2 := by omega
      subst hi
      refine cont d1 _ _ _ (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
      rw [← hres']; exact himg2

/-- Instructions 419-424: the copy back to `lab`, from `i` to `cell2`. -/
theorem loop_copy (cell2 : Nat) (hc2 : cell2 < E.P.n)
    (hr10 : r1.r10.toBitVec = E.lab) (hr11 : r1.r11.toBitVec = E.wp)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (res : Nat → Int)
    (cont : ∀ (d : MachineData) (c : UInt64),
      d.regs = { r1 with rcx := c, rax := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → E.Img { S with lab := res } d.dmem → At 467 d Q) :
    ∀ t i (l : Nat → Int) (d : MachineData) (c : UInt64), i + t = cell2 + 1 → 0 < t →
      copy S.workperm t i l = res →
      d.regs = { r1 with rcx := c, rax := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { S with lab := l } d.dmem → At 461 d Q := by
  have hn31 := h.n_lt
  intro t
  induction t with
  | zero => intro i l d c _ ht; omega
  | succ t ih =>
    intro i l d c hk _ hres hd hz hdf himg
    have hv := h.load_int himg 6 (by simp [Ctx.regions]) S.workperm rfl i (by simp [Ctx.regions]; omega)
    have hw := h.load_int himg 0 (by simp [Ctx.regions]) l rfl i (by simp [Ctx.regions]; omega)
    refine at_seq (blk_copy d E.wp E.lab i cell2 (BitVec.ofInt 32 (S.workperm i)) (by omega) (by omega)
      (by rw [hd]; exact hr11) (by rw [hd]) (by rw [hd]; exact hr10) (by rw [hd]; exact hr9) ?_ ?_) ?_
    · rw [toNat_ofInt32']; exact hv
    · simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at hw; rw [hw]; rfl
    intro d1 hr1 hz1 hm1 hdf1
    have himg1 : E.Img { S with lab := upd l i (S.workperm i) } d1.dmem := by
      rw [hm1]
      exact h.store_int himg 0 (by simp [Ctx.regions]) l rfl _ (by simp [Ctx.regions]; omega) _ _ rfl
    have hres' : copy S.workperm t (i + 1) (upd l i (S.workperm i)) = res := hres
    by_cases hc : i + 1 ≤ cell2
    · rw [if_pos hc]
      exact ih (i + 1) _ d1 _ (by omega) (by omega) hres' (by rw [hr1, hd]) (by rw [hz1, hz])
        (by rw [hdf1, hdf]) himg1
    · rw [if_neg hc]
      have ht0 : t = 0 := by omega
      subst ht0
      have hi : i = cell2 := by omega
      subst hi
      refine cont d1 _ (by rw [hr1, hd]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) ?_
      rw [← hres']; exact himg1

/-- Instructions 425-444: put `cell1` into `active` and take `maxpos` out, unless
    `cell1` is already there. -/
theorem grp_active (cell1 : Nat) (hc1 : cell1 < E.P.n) (hmp : 0 ≤ S.maxpos ∧ S.maxpos < E.P.n)
    (d : MachineData) (hrdi : d.regs.rdi.toBitVec = E.A) (hr14 : d.regs.r14.toBitVec = BitVec.ofNat 64 cell1)
    (himg : E.Img S d.dmem)
    (cont : ∀ (d' : MachineData) (a b c e : UInt64),
      d'.regs = { d.regs with rax := a, rcx := b, rdx := c, r11 := e } → d'.zmms = d.zmms → d'.df = d.df →
      E.Img { S with
        active := if isElt S.active cell1 then S.active else delElt (addElt S.active cell1) S.maxpos.toNat }
        d'.dmem → At 487 d' Q) :
    At 467 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  have h40 : Mem.loadInt d.dmem (E.A + 40#64) 8 = some (E.active.toNat : Int) :=
    (h.load_struct himg 40 8 (by omega)).trans h.p_active
  have hw := h.load_word himg (cell1 / 64) (by omega)
  refine at_seq (blk_atest d E.A E.active (S.active (cell1 / 64)) cell1 (by omega) hrdi hr14 h40 hw) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hz : S.active (cell1 / 64) &&& bit cell1 = 0#64
  · rw [if_pos hz]
    have hne : isElt S.active cell1 = false := by simp [isElt, hz]
    have himg1 : E.Img { S with active := addElt S.active cell1 }
        (Mem.storeInt d1.dmem (E.active + BitVec.ofNat 64 (8 * (cell1 / 64))) 8
          (S.active (cell1 / 64) ||| bit cell1).toInt) := by
      rw [hm1]; exact h.store_word himg (cell1 / 64) (by omega) _ _ rfl
    have h96 := maxpos_load himg1 h
    have hu := h.load_word himg1 (S.maxpos.toNat / 64) (by omega)
    refine at_seq (blk_aset d1 E.A E.active (E.active + BitVec.ofNat 64 (8 * (cell1 / 64))) (S.active (cell1 / 64))
      _ cell1 S.maxpos.toNat (by omega) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hrdi) (by rw [hr1])
      (by rw [hm1]; exact hw) ?_ hu) ?_
    · rw [h96, toNat_ofNat32' _ (by omega)]; congr 1; dsimp only; omega
    intro d2 hr2 hz2 hm2 hdf2
    refine cont d2 _ _ _ _ (by rw [hr2, hr1]) (by rw [hz2, hz1]) (by rw [hdf2, hdf1]) ?_
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hm2]
    exact h.store_word himg1 (S.maxpos.toNat / 64) (by omega) _ _ rfl
  · rw [if_neg hz]
    have hin : isElt S.active cell1 = true := by simp [isElt, hz]
    refine cont d1 _ _ _ _ (by rw [hr1]) hz1 hdf1 ?_
    simp only [hin, ↓reduceIte]
    rw [hm1]; exact himg

omit [Kraken.WellFormedLayout cells] h in
private theorem low_succ (X : BitVec 64) (x : Int) (hX : X.setWidth 32 = BitVec.ofInt 32 x) :
    (X + 1).setWidth 32 = BitVec.ofInt 32 (x + 1) := by
  rw [BitVec.setWidth_add _ _ (by omega), hX, show (1 : BitVec 64).setWidth 32 = 1 by decide, ofInt32_succ]

/-- `.Ltsum`: `edx = #{j ∈ [cell1, i) : count[j] = bmin + 1}`, from `i` to `cell2`. -/
theorem loop_tsum (m : DataMem) (himg : E.Img S m) (lo cell1 cell2 : Nat) (hc2 : cell2 < E.P.n)
    (hlo : lo + 1 < 2 ^ 31)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → S.count j = lo ∨ S.count j = lo + 1)
    (hrbx : r1.rbx.toBitVec = E.count) (hrbp : r1.rbp.toBitVec = BitVec.ofNat 64 lo)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2)
    (cont : ∀ (d : MachineData) (c : UInt64),
      d.regs = { r1 with
        rcx := c, rdx := .ofBitVec (BitVec.ofNat 64 (occ S.count (lo + 1) cell1 (cell2 + 1 - cell1))),
        rax := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      d.zmms = z → d.df = df → d.dmem = m → At 587 d Q) :
    ∀ t i (d : MachineData) (c : UInt64), i + t = cell2 + 1 → 0 < t → cell1 ≤ i →
      d.regs = { r1 with
        rcx := c, rdx := .ofBitVec (BitVec.ofNat 64 (occ S.count (lo + 1) cell1 (i - cell1))),
        rax := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → d.dmem = m → At 580 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  intro t
  induction t with
  | zero => intro i d c _ ht; omega
  | succ t ih =>
    intro i d c hk _ hi hd hz hdf hm
    have hc := hcnt i hi (by omega)
    have hcv : S.count i = ((S.count i).toNat : Int) := by omega
    have hl : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (S.count i % 2 ^ 32) := by
      rw [hm]; exact h.load_int himg 3 (by simp [Ctx.regions]) S.count rfl i (by simp [Ctx.regions]; omega)
    have hacc := occ_le S.count (lo + 1) cell1 (i - cell1)
    have hsn := occ_snoc S.count (lo + 1) cell1 (i - cell1)
    rw [show cell1 + (i - cell1) = i by omega] at hsn
    have hd1 : (S.count i).toNat - lo = if (S.count i).toNat = lo + 1 then 1 else 0 := by
      split <;> omega
    refine at_seq (blk_tsum d E.count i (S.count i).toNat lo (occ S.count (lo + 1) cell1 (i - cell1)) cell2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hd]; exact hrbx) (by rw [hd])
      (by rw [hd]; exact hrbp) (by rw [hd]) (by rw [hd]; exact hr9) ?_) ?_
    · rw [hl, toNat_ofNat32' _ (by omega)]; congr 1; omega
    intro d1 hr1 hz1 hm1 hdf1
    have e1 : occ S.count (lo + 1) cell1 (i - cell1) + ((S.count i).toNat - lo) =
        occ S.count (lo + 1) cell1 (i + 1 - cell1) := by
      rw [show i + 1 - cell1 = i - cell1 + 1 by omega, hsn, hd1]
    by_cases hc' : i + 1 ≤ cell2
    · rw [if_pos hc']
      exact ih (i + 1) d1 _ (by omega) (by omega) (by omega) (by rw [hr1, hd, e1]) (by rw [hz1, hz])
        (by rw [hdf1, hdf]) (by rw [hm1, hm])
    · rw [if_neg hc']
      have hi' : i = cell2 := by omega
      subst hi'
      exact cont d1 _ (by rw [hr1, hd, e1]) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1, hm])

/-- `.Ltp`: the two-group placement with `p0`, `p1` in `r8`, `r12`, from `i` to `cell2`. -/
theorem loop_tp (Sv : Nat → Int) (lo cell1 cell2 : Nat) (hc2 : cell2 < E.P.n) (hlo : lo + 1 ≤ E.P.n + 1)
    (hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → S.count j = lo ∨ S.count j = lo + 1)
    (hS : ∀ v, lo ≤ v → v ≤ lo + 1 → 0 < N S.count cell1 cell2 v →
      (cell1 : Int) ≤ Sv v ∧ Sv v + N S.count cell1 cell2 v ≤ cell2 + 1)
    (hlab : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ S.lab j ∧ S.lab j < E.P.n)
    (hrbx : r1.rbx.toBitVec = E.count) (hrcx : r1.rcx.toBitVec = BitVec.ofNat 64 lo)
    (hr10 : r1.r10.toBitVec = E.lab) (hr11 : r1.r11.toBitVec = E.wp)
    (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (res : (Nat → Int) × (Nat → Int))
    (cont : ∀ (d : MachineData) (a b c e g : UInt64),
      d.regs = { r1 with
        rdx := a, rbp := b, rsi := c, r8 := e, r12 := g, rax := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
      e.toBitVec.setWidth 32 = BitVec.ofInt 32 (res.1 lo) →
      g.toBitVec.setWidth 32 = BitVec.ofInt 32 (res.1 (lo + 1)) →
      d.zmms = z → d.df = df → E.Img { S with workperm := res.2 } d.dmem → At 611 d Q) :
    ∀ t i (bk wp : Nat → Int) (d : MachineData) (a b c e g : UInt64), i + t = cell2 + 1 → 0 < t →
      cell1 ≤ i → place S.count S.lab t i bk wp = res →
      PlaceInv E.P.n S.count cell1 cell2 lo (lo + 1) Sv i bk wp →
      d.regs = { r1 with
        rdx := a, rbp := b, rsi := c, r8 := e, r12 := g, rax := .ofBitVec (BitVec.ofNat 64 i) } →
      e.toBitVec.setWidth 32 = BitVec.ofInt 32 (bk lo) →
      g.toBitVec.setWidth 32 = BitVec.ofInt 32 (bk (lo + 1)) →
      d.zmms = z → d.df = df → E.Img { S with workperm := wp } d.dmem → At 597 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  have hcnt' : ∀ j, cell1 ≤ j → j ≤ cell2 → lo ≤ (S.count j).toNat ∧ (S.count j).toNat ≤ lo + 1 := by
    intro j h1 h2; rcases hcnt j h1 h2 with e | e <;> omega
  intro t
  induction t with
  | zero => intro i bk wp d a b c e g _ ht; omega
  | succ t ih =>
    intro i bk wp d a b c e g hk _ hlo' hres hinv hd he hg hz hdf himg
    obtain ⟨hb1, hb2, hinv'⟩ := hinv.step S.lab hlo' (by omega) hcnt' hS (hlab i hlo' (by omega))
    have hl : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (S.count i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) S.count rfl i (by simp [Ctx.regions]; omega)
    have hv := h.load_int himg 0 (by simp [Ctx.regions]) S.lab rfl i (by simp [Ctx.regions]; omega)
    have hres' : place S.count S.lab t (i + 1)
        (upd bk (S.count i).toNat (bk (S.count i).toNat + 1))
        (upd wp (bk (S.count i).toNat).toNat (S.lab i)) = res := hres
    have hp32 : BitVec.ofInt 32 (bk (S.count i).toNat) = BitVec.ofNat 32 (bk (S.count i).toNat).toNat := by
      rw [← BitVec.ofInt_natCast]; congr 1; omega
    have hw := h.load_int himg 6 (by simp [Ctx.regions]) wp rfl (bk (S.count i).toNat).toNat
      (by simp [Ctx.regions]; omega)
    have himg2 : E.Img { S with workperm := upd wp (bk (S.count i).toNat).toNat (S.lab i) }
        (Mem.storeInt d.dmem (E.wp + BitVec.ofNat 64 (4 * (bk (S.count i).toNat).toNat)) 4
          (BitVec.ofInt 32 (S.lab i)).toInt) :=
      h.store_int himg 6 (by simp [Ctx.regions]) wp rfl _ (by simp [Ctx.regions]; omega) _ _ rfl
    -- after the step, either way
    have next : ∀ (d1 : MachineData) (a1 b1 c1 e1 g1 : UInt64),
        d1.regs = { r1 with
          rdx := a1, rbp := b1, rsi := c1, r8 := e1, r12 := g1, rax := .ofBitVec (BitVec.ofNat 64 (i + 1)) } →
        e1.toBitVec.setWidth 32 = BitVec.ofInt 32 (upd bk (S.count i).toNat (bk (S.count i).toNat + 1) lo) →
        g1.toBitVec.setWidth 32 =
          BitVec.ofInt 32 (upd bk (S.count i).toNat (bk (S.count i).toNat + 1) (lo + 1)) →
        d1.zmms = z → d1.df = df →
        d1.dmem = Mem.storeInt d.dmem (E.wp + BitVec.ofNat 64 (4 * (bk (S.count i).toNat).toNat)) 4
          (BitVec.ofInt 32 (S.lab i)).toInt →
        At (if i + 1 ≤ cell2 then 597 else 611) d1 Q := by
      intro d1 a1 b1 c1 e1 g1 hd1 he1 hg1 hz1 hdf1 hm1
      by_cases hc : i + 1 ≤ cell2
      · rw [if_pos hc]
        exact ih (i + 1) _ _ d1 a1 b1 c1 e1 g1 (by omega) (by omega) (by omega) hres' hinv' hd1 he1 hg1 hz1 hdf1
          (by rw [hm1]; exact himg2)
      · rw [if_neg hc]
        have ht0 : t = 0 := by omega
        subst ht0
        have hi : i = cell2 := by omega
        subst hi
        rw [← hres'] at cont
        exact cont d1 a1 b1 c1 e1 g1 hd1 he1 hg1 hz1 hdf1 (by rw [hm1]; exact himg2)
    have hv' : Mem.loadInt d.dmem (E.lab + BitVec.ofNat 64 (4 * i)) 4 =
        some ((BitVec.ofInt 32 (S.lab i)).toNat : Int) := by
      rw [toNat_ofInt32']; exact hv
    have hw' : (Mem.loadInt d.dmem (E.wp + BitVec.ofNat 64 (4 * (bk (S.count i).toNat).toNat)) 4).isSome := by
      simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at hw; rw [hw]; rfl
    rcases hcnt i hlo' (by omega) with e0 | e0
    · have eb : (S.count i).toNat = lo := by omega
      rw [eb] at hp32 hw' hres' himg2 next hb1 hb2
      refine at_seq (blk_tp0 d E.count E.lab E.wp e.toBitVec g.toBitVec i lo cell2 (bk lo).toNat
        (BitVec.ofInt 32 (S.lab i)) (by omega) (by omega) (by omega) (by omega) (by rw [hd]; exact hrbx)
        (by rw [hd]) (by rw [hd]; exact hrcx) (by rw [hd]) (by rw [hd]) (by rw [hd]; exact hr10)
        (by rw [hd]; exact hr11) (by rw [hd]; exact hr9) (by rw [he, hp32]) ?_ hv' hw') ?_
      · rw [hl, e0, toNat_ofNat32' _ (by omega)]; congr 1; omega
      intro d1 hr1 hz1 hm1 hdf1
      refine next d1 _ _ _ _ _ (by rw [hr1, hd]) ?_ ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) hm1
      · simp only [upd, ↓reduceIte]; exact low_succ _ _ he
      · simp only [upd, show lo + 1 ≠ lo by omega, ↓reduceIte]; exact hg
    · have eb : (S.count i).toNat = lo + 1 := by omega
      rw [eb] at hp32 hw' hres' himg2 next hb1 hb2
      refine at_seq (blk_tp1 d E.count E.lab E.wp e.toBitVec g.toBitVec i lo cell2 (bk (lo + 1)).toNat
        (BitVec.ofInt 32 (S.lab i)) (by omega) (by omega) (by omega) (by omega) (by rw [hd]; exact hrbx)
        (by rw [hd]) (by rw [hd]; exact hrcx) (by rw [hd]) (by rw [hd]) (by rw [hd]; exact hr10)
        (by rw [hd]; exact hr11) (by rw [hd]; exact hr9) (by rw [hg, hp32]) ?_ hv' hw') ?_
      · rw [hl, e0, toNat_ofNat32' _ (by omega)]; congr 1; omega
      intro d1 hr1 hz1 hm1 hdf1
      refine next d1 _ _ _ _ _ (by rw [hr1, hd]) ?_ ?_ (by rw [hz1, hz]) (by rw [hdf1, hdf]) hm1
      · simp only [upd, show lo ≠ lo + 1 by omega, ↓reduceIte]; exact he
      · simp only [upd, ↓reduceIte]; exact low_succ _ _ hg

end loops


omit [Kraken.WellFormedLayout cells] in
private theorem sx_low (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_signExtend, hk]
  intro _; omega

/-- `.Lsplit` up to `.Lfixed` (instructions 324-444, with the two-valued path 535-571): a
    cell `[cell1, cell2]` whose counts `cnt` (from the member loop, with minimum `bmin` and
    maximum `bmax`) are not all equal. -/
theorem cell_split {E : Ctx} {lc : Nat} (h : E.Ok lc) (st st' : St) (cell1 cell2 bmin bmax : Nat)
    (cnt : Nat → Int) (hc : cell1 < cell2) (hc2 : cell2 < E.P.n) (hwf : Wf E.P st)
    (hmem : members E.P st.lab (cell2 + 1 - cell1) cell1 st.count (E.P.n + 1) 0 = (cnt, bmin, bmax))
    (hne : bmin ≠ bmax) (hcell : cell E.P cell1 cell2 st = some st')
    (d : MachineData) (Q : MachineState → Prop)
    (hrdi : d.regs.rdi.toBitVec = E.A) (hrcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 cell1)
    (hrbp : d.regs.rbp.toBitVec = BitVec.ofNat 64 bmin) (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 bmax)
    (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) (hr10 : d.regs.r10.toBitVec = E.lab)
    (hrbx : d.regs.rbx.toBitVec = E.count) (hr15 : d.regs.r15.toBitVec = BitVec.ofNat 64 st.longcode)
    (himg : E.Img { st with count := cnt } d.dmem)
    (cont : ∀ (d' : MachineData) (a b c e f g i j : UInt64),
      d'.regs = { d.regs with
        rax := a, rcx := b, rdx := c, rbp := e, rsi := f, r8 := g, r11 := i, r12 := j,
        r13 := .ofBitVec (BitVec.ofNat 64 st'.longcode), r14 := d.regs.rcx, r15 := .ofBitVec E.bucket } →
      d'.zmms = { d.zmms with
        zmm8 := vx d.regs.r11.toBitVec, zmm9 := vx d.regs.r12.toBitVec,
        zmm10 := vx d.regs.r13.toBitVec, zmm11 := vx d.regs.r14.toBitVec,
        zmm12 := vx d.regs.rbp.toBitVec } →
      d'.df = d.df → E.Img st' d'.dmem → At 487 d' Q) :
    At 366 d Q := by
  have hn31 := h.n_lt
  have := h.n_le
  have := h.m_lt
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ :=
    members_spec E.P st.lab (cell2 + 1 - cell1) cell1 st.count (E.P.n + 1) 0
  rw [hmem] at hm1 hm2 hm3 hm4 hm5
  simp only at hm1 hm2 hm3 hm4 hm5
  simp only [cell, hmem] at hcell
  rw [if_neg hne] at hcell
  by_cases hbx : bmax > E.P.n + 1
  · rw [if_pos hbx] at hcell; cases hcell
  rw [if_neg hbx] at hcell
  simp only [Option.some.injEq] at hcell
  subst hcell
  have hcnt : ∀ j, cell1 ≤ j → j ≤ cell2 → bmin ≤ (cnt j).toNat ∧ (cnt j).toNat ≤ bmax := by
    intro j h1 h2
    have e := hm2 j h1 (by omega)
    have := hm3 j h1 (by omega)
    rw [e, Int.toNat_natCast]; omega
  have hcnt0 : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ cnt j := by
    intro j h1 h2; rw [hm2 j h1 (by omega)]; omega
  have hcnt1 : ∀ j, cell1 ≤ j → j ≤ cell2 → 0 ≤ cnt j ∧ cnt j ≤ E.P.n + 1 := by
    intro j h1 h2; have := hcnt j h1 h2; have := hcnt0 j h1 h2; omega
  have hbm1 : bmin ≤ bmax := by have := hcnt cell1 (by omega) (by omega); omega
  have hbk : ∀ v, bmin ≤ v → v ≤ bmax →
      fill cnt (zero st.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1 v =
        N cnt cell1 cell2 v := by
    intro v h1 h2
    rw [fill_eq, zero_eq, if_pos ⟨h1, by omega⟩]
    simp [N]
  generalize hS0 : (⟨cell1, -1, fill cnt (zero st.bucket (bmax + 1 - bmin) bmin) (cell2 + 1 - cell1) cell1,
    st.ptn, st.active, st.numcells, st.hint, st.maxpos, st.longcode, st.posp⟩ : Scan) = S0 at cont
  have hinv := ScanInv.init (n := E.P.n) (level := E.P.level) (cnt := cnt) (cell1 := cell1) (cell2 := cell2)
    (bmin := bmin) (bmax := bmax) S0 (by rw [← hS0]) (by rw [← hS0]) (by rw [← hS0]; exact hbk)
    (fun j h1 h2 => (hcnt j h1 h2).1) (by rw [← hS0]; exact hwf.last) (by rw [← hS0]; exact hwf.code)
    (Nat.le_of_lt hc)
  have hsc := scan_inv (bmax + 1 - bmin) bmin S0 hinv (Nat.le_refl _) (by omega)
  have hfin := ScanInv.final hsc (Nat.le_of_lt hc) (fun j h1 h2 => (hcnt j h1 h2).2)
  generalize hR : scan E.P.level cell1 cell2 (bmax + 1 - bmin) bmin S0 = R at cont hsc hfin
  generalize hP : place cnt st.lab (cell2 + 1 - cell1) cell1 R.bucket st.workperm = PR at cont
  have e14' : (d.regs.rcx).toBitVec = BitVec.ofNat 64 cell1 := hrcx
  have e14 : d.regs.rcx = .ofBitVec (BitVec.ofNat 64 cell1) := uint64_ext e14'
  -- from `.Lpcopy` (417) to `.Lfixed`: the copy back and `active`
  have from417 : ∀ (d8 : MachineData) (a b c e f g j : UInt64),
      d8.regs = { d.regs with
        rax := a, rcx := b, rdx := c, rbp := e, rsi := f, r8 := g, r11 := .ofBitVec E.wp, r12 := j,
        r13 := .ofBitVec (BitVec.ofNat 64 R.longcode), r14 := d.regs.rcx, r15 := .ofBitVec E.bucket } →
      d8.zmms = { d.zmms with
        zmm8 := vx d.regs.r11.toBitVec, zmm9 := vx d.regs.r12.toBitVec,
        zmm10 := vx d.regs.r13.toBitVec, zmm11 := vx d.regs.r14.toBitVec,
        zmm12 := vx d.regs.rbp.toBitVec } →
      d8.df = d.df →
      E.Img { scanSt { st with count := cnt } R with bucket := PR.1, workperm := PR.2 } d8.dmem →
      At 459 d8 Q := by
    intro d8 a8 b8 c8 e8 f8 g8 j8 hd8 hz8 hdf8 himg8
    -- 417
    refine at_seq (blk_cset d8) ?_
    intro d9 hr9' hz9 hmm9 hdf9
    have e9ax : d9.regs.rax = .ofBitVec (BitVec.ofNat 64 cell1) := by
      rw [hr9', hd8]; exact e14
    -- 419-424
    refine loop_copy h { scanSt { st with count := cnt } R with bucket := PR.1, workperm := PR.2 }
      d9.regs d9.zmms d9.df Q cell2 hc2 (by rw [hr9', hd8]; exact hr10)
      (by rw [hr9', hd8]) (by rw [hr9', hd8]; exact hr9) _ ?_ (cell2 + 1 - cell1) cell1
      st.lab d9 d9.regs.rcx (by omega) (by omega) rfl (by rw [← e9ax]) rfl rfl (by rw [hmm9]; exact himg8)
    intro d10 c10 hd10 hz10 hdf10 himg10
    -- 425-444
    refine grp_active h { scanSt { st with count := cnt } R with
      bucket := PR.1, workperm := PR.2, lab := copy PR.2 (cell2 + 1 - cell1) cell1 st.lab }
      Q cell1 (by omega) (by simp only [scanSt]; omega) d10
      (by rw [hd10, hr9', hd8]; exact hrdi)
      (by rw [hd10, hr9', hd8]; exact e14') himg10 ?_
    intro d11 a11 b11 c11 e11 hd11 hz11 hdf11 himg11
    refine cont d11 d11.regs.rax d11.regs.rcx d11.regs.rdx d11.regs.rbp d11.regs.rsi d11.regs.r8 d11.regs.r11
      d11.regs.r12 ?_ ?_ ?_ ?_
    · rw [hd11, hd10, hr9', hd8]
    · rw [hz11, hz10, hz9, hz8]
    · rw [hdf11, hdf10, hdf9, hdf8]
    · exact Ctx.img_congr rfl himg11
  -- 324-334
  refine at_seq (blk_split d E.A E.bucket bmin bmax (by omega) (by omega) hrbp hrsi hrdi
    ((h.load_struct himg 56 8 (by omega)).trans h.p_bucket)) ?_
  intro d1 hr1 hz1 hmm1 hdf1
  have e14'' : d1.regs.r14.toBitVec = BitVec.ofNat 64 cell1 := by rw [hr1]; exact hrcx
  -- from `.Lgpre` (348) to `.Lpcopy`: the group scan and the placement
  have from348 : ∀ (d4 : MachineData) (a4 b4 c4 : UInt64),
      d4.regs = { d1.regs with rax := a4, rcx := b4, rdx := c4 } → d4.zmms = d1.zmms → d4.df = d1.df →
      E.Img { st with count := cnt, bucket := S0.bucket } d4.dmem → At 390 d4 Q := by
    intro d4 a4 b4 c4 hd4 hz4 hdf4 himg4
    -- 348-350
    refine at_seq (blk_gset d4 cell1 (by omega) (by rw [hd4]; exact e14'')) ?_
    intro d5 hr5 hz5 hmm5 hdf5
    have e5bp : d5.regs.rbp = .ofBitVec (BitVec.ofNat 64 bmin) :=
      uint64_ext (by rw [hr5, hd4, hr1]; exact hrbp)
    have e58 : d5.regs.r8 = .ofBitVec (BitVec.ofNat 64 S0.c1.toNat) := by
      rw [hr5, ← hS0]; rfl
    have e512 : d5.regs.r12 = .ofBitVec ((BitVec.ofInt 32 S0.maxcell).setWidth 64) := by
      rw [hr5, ← hS0]; apply uint64_ext; exact m1_32
    have e513 : d5.regs.r13 = .ofBitVec (BitVec.ofNat 64 S0.longcode) := by
      apply uint64_ext; rw [hr5, hd4, hr1, ← hS0]; exact hr15
    -- 351-400
    refine loop_grp h { st with count := cnt } d5.regs d1.zmms d1.df Q cnt cell1 cell2 bmin bmax hc2 (by omega)
      (by rw [hr5, hd4, hr1]; exact hrsi) (by rw [hr5, hd4, hr1])
      (by rw [hr5, hd4, hr1]; exact hrdi) (by rw [hr5, hd4]; exact e14'') (by rw [hr5, hd4, hr1]; exact hr9)
      R ?_ (bmax + 1 - bmin) bmin S0 d5 d5.regs.rax d5.regs.rcx d5.regs.rdx d5.regs.r11 (by omega) (by omega)
      (Nat.le_refl _) hR hinv (by rw [← e5bp, ← e58, ← e512, ← e513]) (by rw [hz5, hz4]) (by rw [hdf5, hdf4])
      (by rw [hmm5]; rw [← hS0] at himg4 ⊢; exact himg4)
    intro d6 a6 b6 c6 e6 f6 g6 k6 hd6 hz6 hdf6 himg6
    -- 401-406
    refine at_seq (blk_gtail d6 E.A E.wp bmin bmax (by omega) (by omega)
      (by rw [hd6, hr5, hd4, hr1]; exact hrdi) ((h.load_struct himg6 64 8 (by omega)).trans h.p_wp)
      (by rw [hz6, hz1]; simp only; rw [show d.regs.rbp.toBitVec = BitVec.ofNat 64 bmin from hrbp])
      (by rw [hd6, hr5, hd4, hr1]; exact hrsi)) ?_
    intro d7 hr7 hz7 hmm7 hdf7
    have e7ax : d7.regs.rax = .ofBitVec (BitVec.ofNat 64 cell1) := by
      rw [hr7, hd6, hr5, hd4, hr1]; exact e14
    by_cases htwo : bmin + 1 = bmax
    · rw [if_pos htwo]
      subst htwo
      have hcnt2 : ∀ j, cell1 ≤ j → j ≤ cell2 → cnt j = bmin ∨ cnt j = bmin + 1 := by
        intro j h1 h2; have := hcnt j h1 h2; have := hcnt0 j h1 h2; omega
      -- 552-554
      have hl0 := h.load_int himg6 5 (by simp [Ctx.regions]) R.bucket rfl bmin (by simp [Ctx.regions]; omega)
      have hl1 := h.load_int himg6 5 (by simp [Ctx.regions]) R.bucket rfl (bmin + 1)
        (by simp [Ctx.regions]; omega)
      refine at_seq (blk_tpinit d7 E.bucket bmin (BitVec.ofInt 32 (R.bucket bmin))
        (BitVec.ofInt 32 (R.bucket (bmin + 1))) (by rw [hr7, hd6, hr5, hd4, hr1]) (by rw [hr7])
        (by rw [hmm7, toNat_ofInt32']; exact hl0) (by rw [hmm7, toNat_ofInt32']; exact hl1)) ?_
      intro d7' hr7' hz7' hmm7' hdf7'
      have e7'ax : d7'.regs.rax = .ofBitVec (BitVec.ofNat 64 cell1) := by rw [hr7']; exact e7ax
      -- 555-568
      refine loop_tp h (scanSt { st with count := cnt } R) d7'.regs d7'.zmms d7'.df Q R.bucket bmin cell1 cell2
        hc2 (by omega) hcnt2 (fun v h1 h2 h3 => hsc.start v h1 (by omega) h3)
        (fun j _ h2 => hwf.lab j (by omega)) (by rw [hr7', hr7, hd6, hr5, hd4, hr1]; exact hrbx)
        (by rw [hr7', hr7]) (by rw [hr7', hr7, hd6, hr5, hd4, hr1]; exact hr10)
        (by rw [hr7', hr7]) (by rw [hr7', hr7, hd6, hr5, hd4, hr1]; exact hr9) PR ?_ (cell2 + 1 - cell1) cell1
        R.bucket st.workperm d7' d7'.regs.rdx d7'.regs.rbp d7'.regs.rsi d7'.regs.r8 d7'.regs.r12
        (by omega) (by omega) (Nat.le_refl _) hP (PlaceInv.init _ _) (by rw [← e7'ax])
        (by rw [hr7']; exact sx_low _) (by rw [hr7']; exact sx_low _) rfl rfl
        (by rw [hmm7', hmm7]; exact Ctx.img_congr rfl himg6)
      intro d8 a8 b8 c8 e8 g8 hd8 he8 hg8 hz8 hdf8 himg8
      -- 569-571
      have hs0 := h.store_int himg8 5 (by simp [Ctx.regions]) R.bucket rfl bmin (by simp [Ctx.regions]; omega)
        (PR.1 bmin) { scanSt { st with count := cnt } R with
          workperm := PR.2, bucket := upd R.bucket bmin (PR.1 bmin) } rfl
      have hs1 := h.store_int hs0 5 (by simp [Ctx.regions]) (upd R.bucket bmin (PR.1 bmin)) rfl (bmin + 1)
        (by simp [Ctx.regions]; omega) (PR.1 (bmin + 1)) { scanSt { st with count := cnt } R with
          workperm := PR.2, bucket := upd (upd R.bucket bmin (PR.1 bmin)) (bmin + 1) (PR.1 (bmin + 1)) } rfl
      refine at_seq (blk_tstore d8 E.bucket e8.toBitVec g8.toBitVec bmin
        (by rw [hd8, hr7', hr7, hd6, hr5, hd4, hr1]) (by rw [hd8, hr7', hr7]) (by rw [hd8]) (by rw [hd8])
        ?_ ?_) ?_
      · have := h.load_int himg8 5 (by simp [Ctx.regions]) R.bucket rfl bmin (by simp [Ctx.regions]; omega)
        simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this; rw [this]; rfl
      · have := h.load_int hs0 5 (by simp [Ctx.regions]) _ rfl (bmin + 1) (by simp [Ctx.regions]; omega)
        rw [he8]; simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this; rw [this]; rfl
      intro d9 hr9' hz9 hmm9 hdf9
      have ebk : upd (upd R.bucket bmin (PR.1 bmin)) (bmin + 1) (PR.1 (bmin + 1)) = PR.1 := by
        funext v
        simp only [upd]
        by_cases e1 : v = bmin + 1
        · subst e1; simp
        · by_cases e0 : v = bmin
          · subst e0; simp
          · simp only [e1, e0, ↓reduceIte]
            rw [← hP]
            exact (place_other cnt st.lab bmin v e0 e1 _ _ _ _ fun j h1 h2 => by
              have := hcnt2 j h1 (by omega); omega).symm
      refine from417 d9 d9.regs.rax d9.regs.rcx d9.regs.rdx d9.regs.rbp d9.regs.rsi d9.regs.r8 d9.regs.r12
        ?_ ?_ ?_ ?_
      · rw [hr9', hd8, hr7', hr7, hd6, hr5, hd4, hr1]
      · rw [hz9, hz8, hz7', hz7, hz6, hz1]
      · rw [hdf9, hdf8, hdf7', hdf7, hdf6, hdf1]
      · rw [hmm9, he8, hg8]
        refine Ctx.img_congr ?_ hs1
        simp only [Ctx.regions, scanSt, ebk]
    · rw [if_neg htwo]
      -- 407-416
      refine loop_place h (scanSt { st with count := cnt } R) d7.regs d7.zmms d7.df Q R.bucket cell1 cell2
        bmin bmax hc2 (by omega) hcnt hcnt0 (fun v h1 h2 h3 => hsc.start v h1 (by omega) h3)
        (fun j _ h2 => hwf.lab j (by omega)) (by rw [hr7, hd6, hr5, hd4, hr1]; exact hrbx)
        (by rw [hr7, hd6, hr5, hd4, hr1]) (by rw [hr7, hd6, hr5, hd4, hr1]; exact hr10)
        (by rw [hr7]) (by rw [hr7, hd6, hr5, hd4, hr1]; exact hr9) _ ?_ (cell2 + 1 - cell1) cell1 R.bucket
        st.workperm d7 d7.regs.rdx d7.regs.rcx d7.regs.r8 (by omega) (by omega) (Nat.le_refl _) rfl
        (PlaceInv.init _ _) (by rw [← e7ax]) rfl rfl (by rw [hmm7]; exact himg6)
      intro d8 a8 c8 g8 hd8 hz8 hdf8 himg8
      refine from417 d8 d8.regs.rax d8.regs.rcx d8.regs.rdx d8.regs.rbp d8.regs.rsi d8.regs.r8 d8.regs.r12
        ?_ ?_ ?_ ?_
      · rw [hd8, hr7, hd6, hr5, hd4, hr1]
      · rw [hz8, hz7, hz6, hz1]
      · rw [hdf8, hdf7, hdf6, hdf1]
      · rw [← hP]; exact himg8
  by_cases htwo : bmin + 1 = bmax
  · rw [if_pos htwo]
    subst htwo
    have hcnt2 : ∀ j, cell1 ≤ j → j ≤ cell2 → cnt j = bmin ∨ cnt j = bmin + 1 := by
      intro j h1 h2; have := hcnt j h1 h2; have := hcnt0 j h1 h2; omega
    -- 535-537
    refine at_seq (blk_tset d1) ?_
    intro d2 hr2 hz2 hmm2 hdf2
    have e1r14 : d1.regs.r14 = .ofBitVec (BitVec.ofNat 64 cell1) := uint64_ext e14''
    -- 538-544
    refine loop_tsum h { st with count := cnt } d1.regs d1.zmms d1.df Q d1.dmem (by rw [hmm1]; exact himg)
      bmin cell1 cell2 hc2 (by omega) hcnt2 (by rw [hr1]; exact hrbx) (by rw [hr1]; exact hrbp)
      (by rw [hr1]; exact hr9) ?_ (cell2 + 1 - cell1) cell1 d2 d1.regs.rcx (by omega) (by omega)
      (Nat.le_refl _)
      (by rw [hr2, Nat.sub_self, ← e1r14]; rfl) (by rw [hz2]) (by rw [hdf2]) hmm2
    intro d3 c3 hd3 hz3 hdf3 hmm3
    -- 545-551
    have hv0 : BitVec.ofNat 32 (cell2 + 1 - cell1 - N cnt cell1 cell2 (bmin + 1)) =
        BitVec.ofInt 32 ((cell2 + 1 - cell1 - N cnt cell1 cell2 (bmin + 1) : Nat) : Int) :=
      (BitVec.ofInt_natCast _ _).symm
    have hv1 : BitVec.ofNat 32 (N cnt cell1 cell2 (bmin + 1)) = BitVec.ofInt 32 (N cnt cell1 cell2 (bmin + 1) : Int) :=
      (BitVec.ofInt_natCast _ _).symm
    have hb0 := h.load_int himg 5 (by simp [Ctx.regions]) st.bucket rfl bmin (by simp [Ctx.regions]; omega)
    have hN := occ_le cnt (bmin + 1) cell1 (cell2 + 1 - cell1)
    have hs0 := h.store_int himg 5 (by simp [Ctx.regions]) st.bucket rfl bmin (by simp [Ctx.regions]; omega)
      ((cell2 + 1 - cell1 - N cnt cell1 cell2 (bmin + 1) : Nat) : Int)
      { st with count := cnt, bucket := upd st.bucket bmin ((cell2 + 1 - cell1 - N cnt cell1 cell2 (bmin + 1) : Nat) : Int) } rfl
    have hs1 := h.store_int hs0 5 (by simp [Ctx.regions]) _ rfl (bmin + 1) (by simp [Ctx.regions]; omega)
      (N cnt cell1 cell2 (bmin + 1) : Int)
      { st with
        count := cnt,
        bucket := upd (upd st.bucket bmin ((cell2 + 1 - cell1 - N cnt cell1 cell2 (bmin + 1) : Nat) : Int))
          (bmin + 1) (N cnt cell1 cell2 (bmin + 1) : Int) } rfl
    refine at_seq (blk_twrite d3 E.bucket cell1 cell2 bmin (N cnt cell1 cell2 (bmin + 1)) (by omega) (by omega)
      (by unfold N; omega) (by rw [hd3, hr1]; exact hr9) (by rw [hd3]; exact e14'') (by rw [hd3]; rfl)
      (by rw [hd3, hr1]) (by rw [hd3, hr1]; exact hrbp) ?_ ?_) ?_
    · rw [hmm3, hmm1]
      simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at hb0; rw [hb0]; rfl
    · have := h.load_int hs0 5 (by simp [Ctx.regions]) _ rfl (bmin + 1) (by simp [Ctx.regions]; omega)
      rw [hmm3, hmm1, hv0]
      simp only [Ctx.regions, List.getElem_cons_succ, List.getElem_cons_zero] at this; rw [this]; rfl
    intro d4 hr4 hz4 hmm4 hdf4
    refine from348 d4 d4.regs.rax d4.regs.rcx d4.regs.rdx (by rw [hr4, hd3]) (by rw [hz4, hz3])
      (by rw [hdf4, hdf3]) ?_
    rw [hmm4, hmm3, hmm1, hv0, hv1]
    refine Ctx.img_congr ?_ hs1
    rw [← hS0]
    simp only [Ctx.regions, fill_two cnt st.bucket cell1 cell2 bmin (by omega)
      (fun j h1 h2 => by have := hcnt2 j h1 h2; omega)]
  · rw [if_neg htwo]
    -- 335
    refine at_seq (blk_split0 d1 bmin (by omega) (by rw [hr1]; exact hrbp)) ?_
    intro d1' hr1' hz1' hmm1' hdf1'
    -- 336-340
    refine loop_zero h { st with count := cnt } d1.regs d1.zmms d1.df Q bmax (by omega)
      (by rw [hr1]; exact hrsi) (by rw [hr1]) _ ?_ (bmax + 1 - bmin) bmin st.bucket d1' (by omega)
      (by omega) rfl (by rw [hr1']) (by rw [hz1']) (by rw [hdf1']) (by rw [hmm1', hmm1]; exact himg)
    intro d2 hd2 hz2 hdf2 himg2
    -- 341
    refine at_seq (blk_fset d2) ?_
    intro d3 hr3 hz3 hmm3 hdf3
    -- 342-347
    refine loop_fill h { st with count := cnt } d1.regs d1.zmms d1.df Q cell1 cell2 hc2 hcnt1
      (by rw [hr1]; exact hrbx) (by rw [hr1]) (by rw [hr1]; exact hr9) _ ?_ (cell2 + 1 - cell1) cell1
      _ d3 d1.regs.rdx (by omega) (by omega) (Nat.le_refl _) rfl (by rw [hr3, hd2, hr1, ← e14])
      (by rw [hz3, hz2]) (by rw [hdf3, hdf2]) (by rw [hmm3]; exact himg2)
    intro d4 a4 hd4 hz4 hdf4 himg4
    refine from348 d4 d4.regs.rax d4.regs.rcx d4.regs.rdx (by rw [hd4]) (by rw [hz4]) (by rw [hdf4]) ?_
    rw [← hS0]; exact himg4

end NautyVerified.Hybrid.CellsAsm
