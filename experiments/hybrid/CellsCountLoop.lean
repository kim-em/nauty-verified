import CellsBlocksD

/-!
# The four count loops, once

Each mode of the member loop (one word, pair, two end words, general) runs the same
three phases over the cell `[cell1, cell2]`:

* the first member: its count is stored and becomes `bmin`;
* the equality loop: each count is stored and compared with `bmin`; if every count equals
  it, the loop falls through to the mode's no-split tail (at `pcJ`, `CellsOuter`'s `blk_tf_*`);
* at the first count unlike `bmin`, the mode parks its `next` (and `cell1`) in `xmm14`
  (`xmm7`) for the split path, `bmax = bmin`, and the old min/max loop takes over from its
  min/max update (`cmovl`/`cmovg`), and leaves to the split path (`.Lsplit0`). The vector
  registers are `z` up to that point and `z'` after it.

`loop_first` proves this once, for instruction indices and blocks given as hypotheses
(the modes instantiate them with their own blocks). The count computation of a member is
abstracted as `CountBlk`: from `pcS`, every execution reaches `pcE` with `rax` holding the
member's `rowCount`. `K` says what the computation keeps of `rcx` and `rdi`.

The model's fold `members` starts from `(n + 1, 0)`; the native one starts from the first
count. They agree when the result's `bmax ≤ n + 1`, which `cell` guarantees whenever it
succeeds. Along the equality loop the fold stays at `(b, b)`; after the first difference it
is the old cmov fold.
-/

namespace NautyVerified.Hybrid.CellsAsm

open NautyVerified.RefineCells

set_option linter.deprecated false

variable [Kraken.WellFormedLayout cells]

/-- Sequencing a block with what follows it. -/
theorem At.seq {pc K : Nat} {s : MachineData} {r : Reg64s} {z : RegZmms} {m : DataMem} {df : Bool}
    {P : MachineState → Prop} (h1 : At pc s (Post K r z m df))
    (h2 : ∀ d : MachineData, d.regs = r → d.zmms = z → d.dmem = m → d.df = df → At K d P) :
    At pc s P := by
  unfold At at *
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d, pc'⟩ ⟨hpc, hr, hz, hm, hdf⟩
  simp only at hpc hr hz hm hdf
  subst hpc
  exact h2 d hr hz hm hdf

/-- No step: the state at `pc` itself. -/
theorem At.here (pc : Nat) (s : MachineData) : At pc s (Post pc s.regs s.zmms s.dmem s.df) :=
  Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A count computation from `pcS` to `pcE` for the members `i ≤ cell2`: `rdx` and `rax` are
    scratch, `rcx` and `rdi` change as `K` allows, the rest of `r1`, `rbp`, `rsi`, `r8`, the
    vector registers, the flag `df` and memory are kept, and `rax` ends as the count. -/
def CountBlk (E : Ctx) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms) (df : Bool)
    (K : UInt64 → UInt64 → Prop) (pcS pcE : Nat) : Prop :=
  ∀ (i : Nat) (cnt : Nat → Int) (d : MachineData) (Q : MachineState → Prop) (a1 a2 a3 a4 X Y : UInt64),
    i ≤ cell2 → K a2 a4 →
    d.regs = { r1 with
      rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := X, rsi := Y,
      r8 := .ofBitVec (BitVec.ofNat 64 i) } →
    d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem →
    (∀ (d' : MachineData) (b1 b2 b4 : UInt64), K b2 b4 →
      d'.regs = { r1 with
        rdx := b1, rcx := b2, rax := .ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat)), rdi := b4, rbp := X, rsi := Y,
        r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d'.zmms = z → d'.df = df → d'.dmem = d.dmem → At pcE d' Q) →
    At pcS d Q

omit [Kraken.WellFormedLayout cells] in
theorem members_two (P : Par) (lab : Nat → Int) (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) :
    (members P lab k i cnt mn mx).2.1 ≤ mn ∧ mx ≤ (members P lab k i cnt mn mx).2.2 := by
  obtain ⟨-, -, -, h4, h5⟩ := members_spec P lab k i cnt mn mx
  exact ⟨h4, h5⟩

/-- The state the split path starts from. -/
def SplitCont (E : Ctx) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (K : UInt64 → UInt64 → Prop) (res : (Nat → Int) × Nat × Nat) : Prop :=
  ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64), K b2 b4 →
    d.regs = { r1 with
      rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
      rsi := .ofBitVec (BitVec.ofNat 64 res.2.2), r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
    d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At 363 d Q

/-- The state the no-split path starts from: `rbp = bmin = bmax`, `rsi` as on entry. -/
def SameCont (E : Ctx) (st : St) (cell2 : Nat) (r1 : Reg64s) (z : RegZmms) (df : Bool)
    (Q : MachineState → Prop) (K : UInt64 → UInt64 → Prop) (pcSame : Nat) (res : (Nat → Int) × Nat × Nat)
    (Y : UInt64) : Prop :=
  ∀ (d : MachineData) (b1 b2 b3 b4 : UInt64), K b2 b4 → res.2.1 = res.2.2 →
    d.regs = { r1 with
      rdx := b1, rcx := b2, rax := b3, rdi := b4, rbp := .ofBitVec (BitVec.ofNat 64 res.2.1),
      rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 (cell2 + 1)) } →
    d.zmms = z → d.df = df → E.Img { st with count := res.1 } d.dmem → At pcSame d Q

section
variable {E : Ctx} {lc : Nat} (h : E.Ok lc) (st : St) (cell2 : Nat) (r1 : Reg64s) (z z' : RegZmms)
  (df : Bool) (Q : MachineState → Prop) (K : UInt64 → UInt64 → Prop) (Y : UInt64)
  (hrbx : r1.rbx.toBitVec = E.count)
  (hr9 : r1.r9.toBitVec = BitVec.ofNat 64 cell2) (hcell2 : cell2 < E.P.n)
  (pcF pcFt pcE pcEt pcI pcJ pcSame pcD pcM pcC pcCt pcX : Nat)
  (hcF : CountBlk E st cell2 r1 z df K pcF pcFt)
  (hcE : CountBlk E st cell2 r1 z df K pcE pcEt)
  (hcC : CountBlk E st cell2 r1 z' df K pcC pcCt)
  (hft : ∀ (s : MachineData) (C : BitVec 64) (cn i : Nat), cn < 2 ^ 31 → i + 1 < 2 ^ 63 →
    s.regs.rax.toBitVec = BitVec.ofNat 64 cn → s.regs.rbx.toBitVec = C →
    s.regs.r8.toBitVec = BitVec.ofNat 64 i →
    (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome →
    At pcFt s (Post pcE
      { s.regs with rbp := .ofBitVec (BitVec.ofNat 64 cn), r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df))
  (het : ∀ (s : MachineData) (C : BitVec 64) (cn i lo : Nat), cn < 2 ^ 31 → lo < 2 ^ 31 →
    s.regs.rax.toBitVec = BitVec.ofNat 64 cn → s.regs.rbx.toBitVec = C →
    s.regs.r8.toBitVec = BitVec.ofNat 64 i → s.regs.rbp.toBitVec = BitVec.ofNat 64 lo →
    (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome →
    At pcEt s (Post (if cn = lo then pcI else pcD) s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df))
  (hei : ∀ (s : MachineData) (i j : Nat), i + 1 < 2 ^ 63 → j < 2 ^ 63 →
    s.regs.r8.toBitVec = BitVec.ofNat 64 i → s.regs.r9.toBitVec = BitVec.ofNat 64 j →
    At pcI s (Post (if i + 1 ≤ j then pcE else pcJ) { s.regs with r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df))
  (hjs : ∀ (s : MachineData), At pcJ s (Post pcSame s.regs s.zmms s.dmem s.df))
  (hd : ∀ (s : MachineData) (lo i : Nat) (a1 a2 a3 a4 : UInt64), lo < 2 ^ 31 → K a2 a4 →
    s.regs = { r1 with
      rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 lo), rsi := Y,
      r8 := .ofBitVec (BitVec.ofNat 64 i) } → s.zmms = z →
    At pcD s (Post pcM { s.regs with rsi := .ofBitVec (BitVec.ofNat 64 lo) } z' s.dmem s.df))
  (hcs : ∀ (s : MachineData) (C : BitVec 64) (cn i : Nat), cn < 2 ^ 31 →
    s.regs.rax.toBitVec = BitVec.ofNat 64 cn → s.regs.rbx.toBitVec = C →
    s.regs.r8.toBitVec = BitVec.ofNat 64 i →
    (Mem.loadInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4).isSome →
    At pcCt s (Post pcM s.regs s.zmms
      (Mem.storeInt s.dmem (C + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofNat 32 cn).toInt) s.df))
  (hm : ∀ (s : MachineData) (cn i lo hi j : Nat), cn < 2 ^ 31 → lo < 2 ^ 31 → hi < 2 ^ 31 →
    i + 1 < 2 ^ 63 → j < 2 ^ 63 →
    s.regs.rax.toBitVec = BitVec.ofNat 64 cn → s.regs.r8.toBitVec = BitVec.ofNat 64 i →
    s.regs.rbp.toBitVec = BitVec.ofNat 64 lo → s.regs.rsi.toBitVec = BitVec.ofNat 64 hi →
    s.regs.r9.toBitVec = BitVec.ofNat 64 j →
    At pcM s (Post (if i + 1 ≤ j then pcC else pcX)
      { s.regs with
          rbp := .ofBitVec (BitVec.ofNat 64 (min lo cn)), rsi := .ofBitVec (BitVec.ofNat 64 (max hi cn)),
          r8 := .ofBitVec (BitVec.ofNat 64 (i + 1)) }
      s.zmms s.dmem s.df))
  (hjx : ∀ (s : MachineData), At pcX s (Post 363 s.regs s.zmms s.dmem s.df))

include h hrbx hr9 hcell2 hm hjx in
/-- The min/max update at `pcM` for member `i` (its count in `rax` and in memory), then the rest
    of the min/max loop, given that loop from `pcC` for the same `k`. -/
theorem cm_step (res : (Nat → Int) × Nat × Nat) (cont : SplitCont E st cell2 r1 z' df Q K res) (k : Nat)
    (hC : ∀ (i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ 64 * E.P.wn → mx ≤ 64 * E.P.wn → K a2 a4 →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z' → d.df = df → E.Img { st with count := cnt } d.dmem → At pcC d Q) :
    ∀ (i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a4 : UInt64),
      i + 1 + k = cell2 + 1 → mn ≤ 64 * E.P.wn → mx ≤ 64 * E.P.wn → K a2 a4 →
      members E.P st.lab k (i + 1) cnt (min mn (rowCount E.P (st.lab i).toNat))
        (max mx (rowCount E.P (st.lab i).toNat)) = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := .ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat)), rdi := a4,
        rbp := .ofBitVec (BitVec.ofNat 64 mn), rsi := .ofBitVec (BitVec.ofNat 64 mx),
        r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z' → d.df = df → E.Img { st with count := cnt } d.dmem → At pcM d Q := by
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  have hn31 := h.n_lt
  intro i cnt mn mx d a1 a2 a4 hk hmn hmx hK hres hd' hz hdf himg
  have hrc := rowCount_le E.P (st.lab i).toNat
  refine At.seq (hm d (rowCount E.P (st.lab i).toNat) i mn mx cell2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rw [hd']) (by rw [hd']) (by rw [hd']) (by rw [hd']) (by rw [hd']; exact hr9)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  by_cases hc : i + 1 ≤ cell2
  · rw [if_pos hc]
    exact hC (i + 1) cnt _ _ d1 a1 a2 _ a4 (by omega) (by omega) (by omega) (by omega) hK hres
      (by rw [hr1, hd']) (by rw [hz1, hz]) (by rw [hdf1, hdf]) (by rw [hm1]; exact himg)
  · rw [if_neg hc]
    have hk0 : k = 0 := by omega
    subst hk0
    have hi2 : i + 1 = cell2 + 1 := by omega
    simp only [members] at hres
    subst hres
    refine At.seq (hjx d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine cont d2 a1 a2 (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) a4 hK ?_ (by rw [hz2, hz1, hz]) (by rw [hdf2, hdf1, hdf])
      (by rw [hm2, hm1]; exact himg)
    rw [hr2, hr1, hd', hi2]

include h hrbx hr9 hcell2 hcC hcs hm hjx in
/-- The min/max loop from `pcC`, with `k` members left. -/
theorem loop_cm (res : (Nat → Int) × Nat × Nat) (cont : SplitCont E st cell2 r1 z' df Q K res) :
    ∀ (k i : Nat) (cnt : Nat → Int) (mn mx : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → mn ≤ 64 * E.P.wn → mx ≤ 64 * E.P.wn → K a2 a4 →
      members E.P st.lab k i cnt mn mx = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 mn),
        rsi := .ofBitVec (BitVec.ofNat 64 mx), r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z' → d.df = df → E.Img { st with count := cnt } d.dmem → At pcC d Q := by
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  have hn31 := h.n_lt
  intro k
  induction k with
  | zero => intro i cnt mn mx d a1 a2 a3 a4 _ hk; omega
  | succ k ih =>
    intro i cnt mn mx d a1 a2 a3 a4 hk _ hmn hmx hK hres hd' hz hdf himg
    refine hcC i cnt d Q a1 a2 a3 a4 _ _ (by omega) hK hd' hz hdf himg ?_
    intro d1 b1 b2 b4 hK1 hr1 hz1 hdf1 hm1
    have hrc := rowCount_le E.P (st.lab i).toNat
    have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
    refine At.seq (hcs d1 E.count (rowCount E.P (st.lab i).toNat) i (by omega) (by rw [hr1])
      (by rw [hr1]; exact hrbx) (by rw [hr1]) (by rw [hm1, hl3]; rfl)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 : E.Img { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } d2.dmem := by
      have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
        (rowCount E.P (st.lab i).toNat : Int) { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } rfl
      rw [BitVec.ofInt_natCast] at this
      rw [hm2, hm1]
      exact this
    exact cm_step h st cell2 r1 z' df Q K hrbx hr9 hcell2 pcM pcC pcX hm hjx res cont k
      (fun i' cnt' mn' mx' d' a1' a2' a3' a4' hk' hk0 => ih i' cnt' mn' mx' d' a1' a2' a3' a4' hk' hk0)
      i _ mn mx d2 b1 b2 b4 (by omega) hmn hmx hK1 hres (by rw [hr2, hr1]) (by rw [hz2, hz1])
      (by rw [hdf2, hdf1]) himg2

include h hrbx hr9 hcell2 hcE het hei hjs hd hcC hcs hm hjx in
/-- The equality loop from `pcE`: every count so far is `b`, `k` members left. -/
theorem loop_eq (res : (Nat → Int) × Nat × Nat)
    (contS : SameCont E st cell2 r1 z df Q K pcSame res Y) (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1 z' df Q K res) :
    ∀ (k i : Nat) (cnt : Nat → Int) (b : Nat) (d : MachineData) (a1 a2 a3 a4 : UInt64),
      i + k = cell2 + 1 → 0 < k → b ≤ 64 * E.P.wn → K a2 a4 →
      members E.P st.lab k i cnt b b = res →
      d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := .ofBitVec (BitVec.ofNat 64 b),
        rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 i) } →
      d.zmms = z → d.df = df → E.Img { st with count := cnt } d.dmem → At pcE d Q := by
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  have hn31 := h.n_lt
  intro k
  induction k with
  | zero => intro i cnt b d a1 a2 a3 a4 _ hk; omega
  | succ k ih =>
    intro i cnt b d a1 a2 a3 a4 hk _ hb hK hres hd' hz hdf himg
    refine hcE i cnt d Q a1 a2 a3 a4 _ _ (by omega) hK hd' hz hdf himg ?_
    intro d1 b1 b2 b4 hK1 hr1 hz1 hdf1 hm1
    have hrc := rowCount_le E.P (st.lab i).toNat
    have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * i)) 4 = some (cnt i % 2 ^ 32) :=
      h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
    refine At.seq (het d1 E.count (rowCount E.P (st.lab i).toNat) i b (by omega) (by omega) (by rw [hr1])
      (by rw [hr1]; exact hrbx) (by rw [hr1]) (by rw [hr1]) (by rw [hm1, hl3]; rfl)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have himg2 : E.Img { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } d2.dmem := by
      have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl i (by simp [Ctx.regions]; omega)
        (rowCount E.P (st.lab i).toNat : Int) { st with count := upd cnt i (rowCount E.P (st.lab i).toNat) } rfl
      rw [BitVec.ofInt_natCast] at this
      rw [hm2, hm1]
      exact this
    have hres' : members E.P st.lab k (i + 1) (upd cnt i (rowCount E.P (st.lab i).toNat))
        (min b (rowCount E.P (st.lab i).toNat)) (max b (rowCount E.P (st.lab i).toNat)) = res := hres
    by_cases he : rowCount E.P (st.lab i).toNat = b
    · rw [if_pos he]
      rw [show min b (rowCount E.P (st.lab i).toNat) = b by omega,
        show max b (rowCount E.P (st.lab i).toNat) = b by omega] at hres'
      refine At.seq (hei d2 i cell2 (by omega) (by omega) (by rw [hr2, hr1]) (by rw [hr2, hr1]; exact hr9)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      by_cases hc : i + 1 ≤ cell2
      · rw [if_pos hc]
        exact ih (i + 1) _ b d3 b1 b2 _ b4 (by omega) (by omega) hb hK1 hres'
          (by rw [hr3, hr2, hr1]) (by rw [hz3, hz2, hz1]) (by rw [hdf3, hdf2, hdf1])
          (by rw [hm3]; exact himg2)
      · rw [if_neg hc]
        have hk0 : k = 0 := by omega
        subst hk0
        have hi2 : i + 1 = cell2 + 1 := by omega
        simp only [members] at hres'
        subst hres'
        refine At.seq (hjs d3) ?_
        intro d4 hr4 hz4 hm4 hdf4
        refine contS d4 b1 b2 (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) b4 hK1 rfl ?_ (by rw [hz4, hz3, hz2, hz1])
          (by rw [hdf4, hdf3, hdf2, hdf1]) (by rw [hm4, hm3]; exact himg2)
        rw [hr4, hr3, hr2, hr1, hi2]
    · rw [if_neg he]
      have hne : res.2.1 ≠ res.2.2 := by
        have := members_two E.P st.lab k (i + 1) (upd cnt i (rowCount E.P (st.lab i).toNat))
          (min b (rowCount E.P (st.lab i).toNat)) (max b (rowCount E.P (st.lab i).toNat))
        rw [hres'] at this
        omega
      refine At.seq (hd d2 b i b1 b2 (.ofBitVec (BitVec.ofNat 64 (rowCount E.P (st.lab i).toNat))) b4 (by omega) hK1
        (by rw [hr2, hr1]) (by rw [hz2, hz1])) ?_
      intro d3 hr3 hz3 hm3 hdf3
      exact cm_step h st cell2 r1 z' df Q K hrbx hr9 hcell2 pcM pcC pcX hm hjx res (contX hne) k
        (fun i' cnt' mn' mx' d' a1' a2' a3' a4' hk' hk0 hmn' hmx' hK' hres'' hd'' hz'' hdf'' himg'' =>
          loop_cm h st cell2 r1 z' df Q K hrbx hr9 hcell2 pcM pcC pcCt pcX hcC hcs hm hjx res (contX hne) k
            i' cnt' mn' mx' d' a1' a2' a3' a4' hk' hk0 hmn' hmx' hK' hres'' hd'' hz'' hdf'' himg'')
        i _ b b d3 b1 b2 b4 (by omega) hb hb hK1 hres' (by rw [hr3, hr2, hr1]) hz3
        (by rw [hdf3, hdf2, hdf1]) (by rw [hm3]; exact himg2)

include h hrbx hr9 hcell2 hcF hft hcE het hei hjs hd hcC hcs hm hjx in
/-- The count loop of a mode from its first member `cell1 < cell2`, the model's fold from
    `(n + 1, 0)` ending at `res` with `bmax ≤ n + 1`. -/
theorem loop_first (cell1 : Nat) (res : (Nat → Int) × Nat × Nat)
    (contS : SameCont E st cell2 r1 z df Q K pcSame res Y) (contX : res.2.1 ≠ res.2.2 → SplitCont E st cell2 r1 z' df Q K res)
    (cnt : Nat → Int) (d : MachineData) (a1 a2 a3 a4 X : UInt64)
    (hc : cell1 < cell2) (hK : K a2 a4)
    (hres : members E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0 = res) (hmax : res.2.2 ≤ E.P.n + 1)
    (hd' : d.regs = { r1 with
        rdx := a1, rcx := a2, rax := a3, rdi := a4, rbp := X, rsi := Y, r8 := .ofBitVec (BitVec.ofNat 64 cell1) })
    (hz : d.zmms = z) (hdf : d.df = df) (himg : E.Img { st with count := cnt } d.dmem) : At pcF d Q := by
  have hwn : 64 * E.P.wn < 2 ^ 31 := by have := h.window; have := h.m_lt; omega
  have hn31 := h.n_lt
  have hlen : cell2 + 1 - cell1 = (cell2 - cell1) + 1 := by omega
  have hin := members_spec E.P st.lab (cell2 + 1 - cell1) cell1 cnt (E.P.n + 1) 0
  rw [hres] at hin
  obtain ⟨-, -, hin3, -, -⟩ := hin
  have hc0 := (hin3 cell1 (Nat.le_refl _) (by omega)).2
  rw [hlen] at hres
  refine hcF cell1 cnt d Q a1 a2 a3 a4 _ _ (by omega) hK hd' hz hdf himg ?_
  intro d1 b1 b2 b4 hK1 hr1 hz1 hdf1 hm1
  have hrc := rowCount_le E.P (st.lab cell1).toNat
  have hl3 : Mem.loadInt d.dmem (E.count + BitVec.ofNat 64 (4 * cell1)) 4 = some (cnt cell1 % 2 ^ 32) :=
    h.load_int himg 3 (by simp [Ctx.regions]) cnt rfl cell1 (by simp [Ctx.regions]; omega)
  refine At.seq (hft d1 E.count (rowCount E.P (st.lab cell1).toNat) cell1 (by omega) (by omega) (by rw [hr1])
    (by rw [hr1]; exact hrbx) (by rw [hr1]) (by rw [hm1, hl3]; rfl)) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have himg2 : E.Img { st with count := upd cnt cell1 (rowCount E.P (st.lab cell1).toNat) } d2.dmem := by
    have := h.store_int himg 3 (by simp [Ctx.regions]) cnt rfl cell1 (by simp [Ctx.regions]; omega)
      (rowCount E.P (st.lab cell1).toNat : Int)
      { st with count := upd cnt cell1 (rowCount E.P (st.lab cell1).toNat) } rfl
    rw [BitVec.ofInt_natCast] at this
    rw [hm2, hm1]
    exact this
  have hres' : members E.P st.lab (cell2 - cell1) (cell1 + 1) (upd cnt cell1 (rowCount E.P (st.lab cell1).toNat))
      (rowCount E.P (st.lab cell1).toNat) (rowCount E.P (st.lab cell1).toNat) = res := by
    simp only [members] at hres
    rw [Nat.min_eq_right (by omega), Nat.max_eq_right (by omega)] at hres
    exact hres
  exact loop_eq h st cell2 r1 z z' df Q K Y hrbx hr9 hcell2 pcE pcEt pcI pcJ pcSame pcD pcM pcC pcCt pcX hcE hcC het
    hei hjs hd hcs hm hjx res contS contX (cell2 - cell1) (cell1 + 1) _ _ d2 b1 b2 _ b4 (by omega) (by omega)
    (by omega) hK1 hres' (by rw [hr2, hr1]) (by rw [hz2, hz1]) (by rw [hdf2, hdf1]) himg2

end

end NautyVerified.Hybrid.CellsAsm
