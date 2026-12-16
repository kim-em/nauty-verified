import IaBlocks
import IaState

/-!
# The loops of `isautom_core`

Phase 1 (check41's row loop with the skip test): `loop_bits` from `.Lbits` (63) with a nonzero word
`x` of row `i`, word `w`, the asm's greatest-first `bitsG`; `loop_next` from `.Lnextw` (76), the
remaining words of the row; `row_body` from 40 (after the skip test), one row; `loop_rows` from
`.Lrow` (34), the rows `i .. n-1` of `IaBits.rowsS`, a row skipped iff `perm[i] - i` is the skip
offset in `r15`, to 89 (after the rows) or `.Lfalse` (192).

The count loop: `loop_cnt` from `.Lcnt` (16) with the budget `n / 4 - cnt i`, to `.Lstart` (29)
with `r15 = IaBits.skipOff`.

Phase 2: `loop_m` (`.Lm`, the mask `IaBits.mloop`), `loop_bits2`/`loop_hit` (`.LhA`/`.LbA` and
`.LhB`/`.LbB`, `bitsG` again, so `allElt`), `loop_rowsA` (`.LiA`, `IaBits.rowsA`), `loop_rowsB`
(`.LiB`, `IaBits.rowsB`), `loop_word` (one word, `IaBits.word2`) and `loop_words2` (`.Lw`,
`IaBits.words2`), to `.Ltrue` (189) or `.Lfalse` (192). Every loop exit is the asm's index compare
(`blk_c1`, `blk_m1`, `blk_iA`) or a bit test; the pointers are only advanced and dereferenced.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore
open NautyVerified.RefineCells (isElt)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)
open NautyVerified.Hybrid.IaBits

set_option linter.deprecated false

/-- The registers the bits loop leaves alone (it writes `rax`, `rcx`, `rdx`, `r14`). -/
structure Keep (d d' : MachineData) : Prop where
  rbx : d'.regs.rbx = d.regs.rbx
  rsi : d'.regs.rsi = d.regs.rsi
  rdi : d'.regs.rdi = d.regs.rdi
  rsp : d'.regs.rsp = d.regs.rsp
  rbp : d'.regs.rbp = d.regs.rbp
  r8 : d'.regs.r8 = d.regs.r8
  r9 : d'.regs.r9 = d.regs.r9
  r10 : d'.regs.r10 = d.regs.r10
  r11 : d'.regs.r11 = d.regs.r11
  r12 : d'.regs.r12 = d.regs.r12
  r13 : d'.regs.r13 = d.regs.r13
  r15 : d'.regs.r15 = d.regs.r15
  zmms : d'.zmms = d.zmms
  dmem : d'.dmem = d.dmem
  df : d'.df = d.df

theorem Keep.trans {d d' d'' : MachineData} (a : Keep d d') (b : Keep d' d'') : Keep d d'' :=
  ⟨b.rbx.trans a.rbx, b.rsi.trans a.rsi, b.rdi.trans a.rdi, b.rsp.trans a.rsp, b.rbp.trans a.rbp,
    b.r8.trans a.r8, b.r9.trans a.r9, b.r10.trans a.r10, b.r11.trans a.r11, b.r12.trans a.r12,
    b.r13.trans a.r13, b.r15.trans a.r15, b.zmms.trans a.zmms, b.dmem.trans a.dmem,
    b.df.trans a.df⟩

theorem Keep.fr {E : Ctx} {sk i : Nat} {d d' : MachineData} (k : Keep d d') (h : Fr E sk i d) : Fr E sk i d' :=
  ⟨by rw [k.rdi]; exact h.rdi, by rw [k.rsi]; exact h.rsi, by rw [k.r8]; exact h.r8, by rw [k.r9]; exact h.r9,
    by rw [k.r12]; exact h.r12, by rw [k.r13]; exact h.r13, by rw [k.rbp]; exact h.rbp, by rw [k.rsp]; exact h.rsp,
    by rw [k.r15]; exact h.r15, by rw [k.zmms]; exact h.zmm,
    by rw [k.dmem]; exact h.mem, by rw [k.df]; exact h.df⟩

theorem Keep.wd {E : Ctx} {sk i w : Nat} {d d' : MachineData} (k : Keep d d') (h : Wd E sk i w d) : Wd E sk i w d' :=
  ⟨k.fr h.fr, by rw [k.r10]; exact h.r10, by rw [k.r11]; exact h.r11, by rw [k.rbx]; exact h.rbx⟩

/-- A block's `Post` writing only `rax`, `rcx`, `rdx`, `r14`. -/
theorem keep_of {d d' : MachineData} {a c x q : UInt64}
    (hr : d'.regs = { d.regs with rax := a, rcx := c, rdx := x, r14 := q }) (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : Keep d d' := by
  constructor <;> first | (rw [hr]) | exact hz | exact hm | exact hdf

variable [Kraken.WellFormedLayout ia]

theorem loop_bits {E : Ctx} (h : E.Ok) (sk i w : Nat) (hi : i < E.P.n) (hw : w < E.P.m)
    (Q : MachineState → Prop) :
    ∀ (f : Nat) (x : BitVec 64) (r : Bool) (d : MachineData),
      x ≠ 0 →
      (∀ j < 64, f ≤ j → x.getMsbD j = false) →
      (∀ j < 64, x.getMsbD j = true → (row E.P i w).getMsbD j = true) →
      bitsG E.P (row E.P (E.P.perm i).toNat) w f x = some r →
      Wd E sk i w d → d.regs.rax.toBitVec = x →
      (r = true → ∀ d', Wd E sk i w d' → At 76 d' Q) →
      (r = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 63 d Q := by
  intro f
  induction f with
  | zero =>
    intro x r d hx hz _ _ _ _ _ _
    exact absurd (eq_zero_of_msb (fun j hj => hz j hj (Nat.zero_le _))) hx
  | succ f ih =>
    intro x r d hx hz hsub hbits hW hrax hT hF
    have hx0 : ¬ x = 0#64 := hx
    unfold bitsG at hbits
    rw [if_neg hx0] at hbits
    dsimp only at hbits
    obtain ⟨hc, hbset, -, -⟩ := topElt_spec hx
    have hblt : 63 - x.ctz.toNat < 64 := by omega
    have hq := h.elt_lt i w (63 - x.ctz.toNat) hi hw hblt (hsub _ hblt hbset)
    have hpp := h.perm_lt i hi
    generalize hpdef : (E.P.perm (64 * w + (63 - x.ctz.toNat))).toNat = p at hbits
    have hpn : p < E.P.n := hpdef ▸ h.perm_lt _ hq
    have hnl := h.n_lt
    have hnm := h.n_le
    generalize hpp' : (E.P.perm i).toNat = pp at hbits hpp
    have hW10 : d.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * pp)) := by rw [hW.r10, hpp']
    refine At.seq (blk_bA d x hx hrax) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_bB d1 (E.perm + BitVec.ofNat 64 (256 * w))
      (E.g + BitVec.ofNat 64 (8 * (E.P.m * pp))) (row E.P pp (p / 64)) (63 - x.ctz.toNat) p hblt (by omega)
      (by rw [hr1]) (by rw [hr1]; exact hW.r11) (by rw [hr1]; exact hW10)
      ?lp ?ly) ?_
    case lp => rw [hm1, hW.fr.mem, addr_perm, h.load_perm _ hq, hpdef]
    case ly => rw [hm1, hW.fr.mem, addr_row, h.load_row pp (p / 64) hpp (by omega)]
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_bC 71 72 (.inl ⟨rfl, rfl⟩) d2 (row E.P pp (p / 64)) p (by rw [hr2]) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have k3 : Keep d d3 := by
      refine (keep_of (a := d.regs.rax) (x := d.regs.rdx) hr1 hz1 hm1 hdf1).trans
        ((keep_of (a := d1.regs.rax) (q := d1.regs.r14) hr2 hz2 hm2 hdf2).trans ?_)
      exact keep_of (a := d2.regs.rax) (c := d2.regs.rcx) (q := d2.regs.r14) hr3 hz3 hm3 hdf3
    have hrax3 : d3.regs.rax.toBitVec = x := by rw [hr3, hr2, hr1]; exact hrax
    have hr143 : d3.regs.r14.toBitVec = x - 1 := by rw [hr3, hr2, hr1]
    have bD := blk_bD 72 74 (.inl ⟨rfl, rfl⟩) d3 _ (by rw [hr3])
    rw [← isElt_msb (row E.P pp) p] at bD
    by_cases he : isElt (row E.P pp) p
    · rw [if_pos he] at hbits
      rw [if_pos he] at bD
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      have k4 : Keep d d4 := k3.trans (keep_of (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
        (q := d3.regs.r14) (by rw [hr4]) hz4 hm4 hdf4)
      refine At.seq (blk_bE d4 x (x - 1) (by rw [hr4]; exact hrax3) (by rw [hr4]; exact hr143)) ?_
      intro d5 hr5 hz5 hm5 hdf5
      have k5 : Keep d d5 := k4.trans (keep_of (c := d4.regs.rcx) (x := d4.regs.rdx) (q := d4.regs.r14)
        hr5 hz5 hm5 hdf5)
      have hrax5 : d5.regs.rax.toBitVec = x &&& (x - 1) := by rw [hr5]
      by_cases hx' : x &&& (x - 1) = 0
      · rw [if_pos hx']
        rw [hx'] at hbits
        cases (bitsG_zero E.P (row E.P pp) w f).symm.trans hbits
        exact hT rfl d5 (k5.wd hW)
      · rw [if_neg hx']
        rw [← hpp'] at hbits
        exact ih _ r d5 hx' (bitsG_step hx hz) (fun j hj hb => hsub j hj (and_sub hb)) hbits (k5.wd hW)
          hrax5 hT hF
    · rw [if_neg he] at hbits
      rw [if_neg he] at bD
      cases hbits
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      have k4 : Keep d d4 := k3.trans (keep_of (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
        (q := d3.regs.r14) (by rw [hr4]) hz4 hm4 hdf4)
      exact hF rfl d4 (k4.fr hW.fr).fin

/-- A block's `Post` writing only registers outside `Fr`. -/
theorem Fr.of_regs {E : Ctx} {sk i : Nat} {d d' : MachineData} {a b c x t u : UInt64} (h : Fr E sk i d)
    (hr : d'.regs = { d.regs with rax := a, rbx := b, rcx := c, rdx := x, r10 := t, r11 := u })
    (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Fr E sk i d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  constructor <;> simp only [hr, hz, hm, hdf] <;> assumption

theorem words_eq (P : Par) (i : Nat) (gp : Nat → BitVec 64) (k w : Nat) (x : BitVec 64) :
    words P i gp k w x = match bits P gp w 64 x with
      | some true => (match k with | 0 => some true | k + 1 => words P i gp k (w + 1) (row P i (w + 1)))
      | r => r := by
  rw [words.eq_def]; rfl

theorem k_zero' (v1 v2 : Nat) (h1 : v1 < 2 ^ 63) (h2 : v2 < 2 ^ 63) :
    (BitVec.ofNat 64 v1 - BitVec.ofNat 64 v2 = 0) ↔ v1 = v2 := k_zero v1 v2 h1 h2

/-- From `.Lnextw` (76) after word `w` of row `i`: the remaining words. -/
theorem loop_next {E : Ctx} (h : E.Ok) (sk i : Nat) (hi : i < E.P.n) (Q : MachineState → Prop) :
    ∀ (k w : Nat) (r : Bool) (d : MachineData), w + k + 1 = E.P.m →
      (match k with
        | 0 => some true
        | k + 1 => words E.P i (row E.P (E.P.perm i).toNat) k (w + 1) (row E.P i (w + 1))) = some r →
      Wd E sk i w d →
      (r = true → ∀ d', Fr E sk i d' → At 84 d' Q) →
      (r = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 76 d Q := by
  have hm := h.m_lt
  intro k
  induction k with
  | zero =>
    intro w r d hw hr hW hT _
    cases hr
    refine At.seq (blk_inc d _ hW.rbx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [k_succ, if_pos ((k_zero' (w + 1) E.P.m (by omega) (by omega)).mpr (by omega))]
    exact hT rfl d1 (hW.fr.of_regs (a := d.regs.rax) (c := d.regs.rcx) (x := d.regs.rdx) (t := d.regs.r10)
      (u := d.regs.r11) hr1 hz1 hm1 hdf1)
  | succ k ih =>
    intro w r d hw hr hW hT hF
    refine At.seq (blk_inc d _ hW.rbx) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [k_succ] at hr1
    rw [k_succ, if_neg (fun e => by have := (k_zero' (w + 1) E.P.m (by omega) (by omega)).mp e; omega)]
    have hld : Mem.loadInt d1.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.m * (i + 1))) +
        (BitVec.ofNat 64 (w + 1) - BitVec.ofNat 64 E.P.m) * 8#64) 8 = some ((row E.P i (w + 1)).toNat : Int) := by
      rw [hm1, hW.fr.mem, addr_word]; exact h.load_row i (w + 1) hi (by omega)
    refine At.seq (blk_nw d1 _ _ _ _ (by rw [hr1]; exact hW.fr.rbp) (by rw [hr1]) (by rw [hr1]) hld) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hW2 : Wd E sk i (w + 1) d2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (hW.fr.of_regs (a := d.regs.rax) (c := d.regs.rcx) (x := d.regs.rdx) (t := d.regs.r10)
          (u := d.regs.r11) hr1 hz1 hm1 hdf1).of_regs (b := d1.regs.rbx) (c := d1.regs.rcx) (x := d1.regs.rdx)
          (t := d1.regs.r10) hr2 hz2 hm2 hdf2
      · rw [hr2, hr1]; exact hW.r10
      · rw [hr2, hr1]; show _ + 256#64 = _; rw [hW.r11, addr_pw]
      · rw [hr2, hr1]
    have hrax2 : d2.regs.rax.toBitVec = row E.P i (w + 1) := by rw [hr2]
    dsimp only at hr
    rw [words_eq] at hr
    by_cases hy : row E.P i (w + 1) = 0
    · rw [if_pos hy]
      rw [hy, show bits E.P (row E.P (E.P.perm i).toNat) (w + 1) 64 0 = some true from
        bits_zero _ _ _ _] at hr
      exact ih (w + 1) r d2 (by omega) hr hW2 hT hF
    · rw [if_neg hy]
      generalize hb : bits E.P (row E.P (E.P.perm i).toNat) (w + 1) 64 (row E.P i (w + 1)) = o at hr
      rcases o with _ | _ | _
      · cases hr
      · cases hr
        exact loop_bits h sk i (w + 1) hi (by omega) Q 64 _ false d2 hy (fun j hj hj' => by omega) (fun _ _ b => b)
          ((bitsG_eq_bits ..).trans hb) hW2 hrax2 (fun e => by cases e) hF
      · exact loop_bits h sk i (w + 1) hi (by omega) Q 64 _ true d2 hy (fun j hj hj' => by omega) (fun _ _ b => b)
          ((bitsG_eq_bits ..).trans hb) hW2 hrax2 (fun _ d' hd' => ih (w + 1) r d' (by omega) hr hd' hT hF)
          (fun e => by cases e)

/-- From `.Lword` (60) with the first word `x` of row `i` (word `w`): the row's words. -/
theorem loop_word0 {E : Ctx} (h : E.Ok) (sk i : Nat) (hi : i < E.P.n) (Q : MachineState → Prop)
    (k w : Nat) (x : BitVec 64) (r : Bool) (d : MachineData) (hw : w + k + 1 = E.P.m)
    (hsub : ∀ j < 64, x.getMsbD j = true → (row E.P i w).getMsbD j = true)
    (hr : words E.P i (row E.P (E.P.perm i).toNat) k w x = some r) (hW : Wd E sk i w d)
    (hrax : d.regs.rax.toBitVec = x)
    (hT : r = true → ∀ d', Fr E sk i d' → At 84 d' Q)
    (hF : r = false → ∀ d', Fin0 E d' → At 192 d' Q) :
    At 60 d Q := by
  refine At.seq (blk_test d x hrax) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have k1 : Keep d d1 := keep_of (a := d.regs.rax) (c := d.regs.rcx) (x := d.regs.rdx) (q := d.regs.r14)
    (by rw [hr1]) hz1 hm1 hdf1
  rw [words_eq] at hr
  by_cases hx : x = 0
  · rw [if_pos hx]
    rw [hx, show bits E.P (row E.P (E.P.perm i).toNat) w 64 0 = some true from bits_zero _ _ _ _] at hr
    exact loop_next h sk i hi Q k w r d1 hw hr (k1.wd hW) hT hF
  · rw [if_neg hx]
    have hm := h.m_lt
    generalize hb : bits E.P (row E.P (E.P.perm i).toNat) w 64 x = o at hr
    rcases o with _ | _ | _
    · cases hr
    · cases hr
      exact loop_bits h sk i w hi (by omega) Q 64 x false d1 hx (fun j hj hj' => by omega) hsub
        ((bitsG_eq_bits ..).trans hb) (k1.wd hW) (by rw [hr1]; exact hrax) (fun e => by cases e) hF
    · exact loop_bits h sk i w hi (by omega) Q 64 x true d1 hx (fun j hj hj' => by omega) hsub
        ((bitsG_eq_bits ..).trans hb) (k1.wd hW) (by rw [hr1]; exact hrax)
        (fun _ d' hd' => loop_next h sk i hi Q k w r d' hw hr hd' hT hF) (fun e => by cases e)

/-- One row from instruction 40 (after the skip test, `rax = perm[i]`): the start word
    (`digraph`: word `0`; else `SETWD(i)` masked), then the words. -/
theorem row_body {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) (sk i : Nat) (hi : i < E.P.n) (r : Bool)
    (d : MachineData)
    (hr : words E.P i (row E.P (E.P.perm i).toNat) (E.P.m - 1 - (rowStart E.P i).1) (rowStart E.P i).1
      (rowStart E.P i).2 = some r)
    (hF0 : Fr E sk i d) (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 (E.P.perm i).toNat)
    (hT : r = true → ∀ d', Fr E sk i d' → At 84 d' Q)
    (hF : r = false → ∀ d', Fin0 E d' → At 192 d' Q) :
    At 40 d Q := by
  have hpp := h.perm_lt i hi
  have hnl := h.n_lt
  have hnm := h.n_le
  have hm := h.m_lt
  refine At.seq (blk_row d E.g E.dg E.P.m _ (by omega) (by omega) hF0.rdi hrax hF0.r9 hF0.r13) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hFr1 : Fr E sk i d1 := hF0.of_regs (b := d.regs.rbx) (c := d.regs.rcx) (x := d.regs.rdx)
    (u := d.regs.r11) hr1 hz1 hm1 hdf1
  have h10 : d1.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * (E.P.perm i).toNat)) := by rw [hr1]
  unfold rowStart at hr
  by_cases hdg : E.dg = 0
  · rw [if_pos hdg]
    have hd : ¬ (E.P.digraph ≠ 0) := by rw [h.dig, hdg]; simp
    rw [if_neg hd] at hr
    dsimp only at hr
    refine At.seq (blk_nd1 d1 E.perm i E.P.m (by omega) hFr1.rsi hFr1.r12 hFr1.r9) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_shr 52 53 (.inl ⟨rfl, rfl⟩) d2 i _ (by rw [hr2]) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hld3 : Mem.loadInt d3.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.m * (i + 1))) +
        (BitVec.ofNat 64 (i / 64) - BitVec.ofNat 64 E.P.m) * 8#64) 8 = some ((row E.P i (i / 64)).toNat : Int) := by
      rw [hm3, hm2, hm1, hF0.mem, addr_word]; exact h.load_row i (i / 64) hi (by omega)
    refine At.seq (blk_nd3 d3 _ _ _ (by rw [hr3, hr2]; exact hFr1.rbp) (by rw [hr3, hr2]) hld3) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hW : Wd E sk i (i / 64) d4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ((hFr1.of_regs (x := d1.regs.rdx)
          (t := d1.regs.r10) hr2 hz2 hm2 hdf2).of_regs (b := d2.regs.rbx) (c := d2.regs.rcx)
          (x := d2.regs.rdx) (t := d2.regs.r10) (u := d2.regs.r11) hr3 hz3 hm3 hdf3).of_regs (b := d3.regs.rbx)
          (c := d3.regs.rcx) (x := d3.regs.rdx) (t := d3.regs.r10) (u := d3.regs.r11) hr4 hz4 hm4 hdf4
      · rw [hr4, hr3, hr2]; exact h10
      · rw [hr4, hr3, hr2]
      · rw [hr4, hr3, hr2]
    have hrax : d4.regs.rax.toBitVec = row E.P i (i / 64) &&& bitmask (i % 64) := by
      rw [hr4, hr3, BitVec.and_comm]; rfl
    exact loop_word0 h sk i hi Q (E.P.m - 1 - i / 64) (i / 64) _ r d4 (by omega)
      (fun j _ hb => and_sub hb) hr hW hrax hT hF
  · rw [if_neg hdg]
    have hd : E.P.digraph ≠ 0 := by
      rw [h.dig]; intro e; apply hdg
      apply BitVec.eq_of_toInt_eq; rw [e]; rfl
    rw [if_pos hd] at hr
    dsimp only at hr
    have hld1 : Mem.loadInt d1.dmem (E.g + BitVec.ofNat 64 (8 * (E.P.m * (i + 1))) +
        (-BitVec.ofNat 64 E.P.m) * 8#64) 8 = some ((row E.P i 0).toNat : Int) := by
      rw [hm1, hF0.mem, addr_dig]; exact h.load_row i 0 hi (by omega)
    refine At.seq (blk_dig d1 _ E.perm E.P.m _ hFr1.rbp hFr1.r9 hFr1.rsi hld1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hW : Wd E sk i 0 d2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hFr1.of_regs (c := d1.regs.rcx) (x := d1.regs.rdx) (t := d1.regs.r10)
          hr2 hz2 hm2 hdf2
      · rw [hr2]; exact h10
      · rw [hr2]; simp
      · rw [hr2]; simp
    exact loop_word0 h sk i hi Q (E.P.m - 1 - 0) 0 _ r d2 (by omega) (fun j _ hb => hb) hr hW (by rw [hr2]) hT hF

/-- After `blk_nr`: the next row's registers. -/
theorem fr_next {E : Ctx} {sk i : Nat} {d d1 : MachineData} (hd : Fr E sk i d)
    (hr1 : d1.regs = { d.regs with
      r12 := .ofBitVec (BitVec.ofNat 64 (i + 1)), rbp := .ofBitVec (E.g + BitVec.ofNat 64 (8 * (E.P.m * (i + 1))) +
        BitVec.ofNat 64 (8 * E.P.m)) })
    (hz1 : d1.zmms = d.zmms) (hm1 : d1.dmem = d.dmem) (hdf1 : d1.df = d.df) : Fr E sk (i + 1) d1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hr1, hz1, hm1, hdf1] <;>
    try assumption
  · show _ + _ = _; exact addr_pgend ..

theorem perm_cast {E : Ctx} (h : E.Ok) {i : Nat} (hi : i < E.P.n) :
    (((E.P.perm i).toNat : Nat) : Int) = E.P.perm i := Int.toNat_of_nonneg (h.dom.perm i hi).1

/-- From `.Lrow` (34): the rows `i .. i + k`, row `i` skipped iff `perm[i] - i = sk`. -/
theorem loop_rows {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) (sk : Nat) (hsk : sk < 2 ^ 31) :
    ∀ (k i : Nat) (r : Bool) (d : MachineData), i + k + 1 = E.P.n →
      rowsS E.P sk (k + 1) i = some r → Fr E sk i d →
      (r = true → ∀ i' d', Fr E sk i' d' → At 89 d' Q) →
      (r = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 34 d Q := by
  have hnl := h.n_lt
  intro k
  induction k with
  | zero =>
    intro i r d hk hr hF0 hT hF
    have next : rowsS E.P sk 0 (i + 1) = some r → ∀ d', Fr E sk i d' → At 84 d' Q := by
      intro hr' d' hd'
      simp only [rowsS, Option.some.injEq] at hr'
      subst hr'
      refine At.seq (blk_nr d' _ i E.P.m E.P.n (by omega) (by omega) hd'.rbp hd'.r12 hd'.r9 hd'.r8) ?_
      intro d1 hr1 hz1 hm1 hdf1
      rw [if_neg (by omega)]
      exact hT rfl (i + 1) d1 (fr_next hd' hr1 hz1 hm1 hdf1)
    have hi : i < E.P.n := by omega
    have hpp := h.perm_lt i hi
    refine At.seq (blk_skip d E.perm i (E.P.perm i).toNat sk (by omega) (by omega) hsk hF0.rsi hF0.r12 hF0.r15
      (by rw [hF0.mem]; exact h.load_perm i hi)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have hF1 : Fr E sk i d1 := hF0.of_regs (b := d.regs.rbx) (c := d.regs.rcx) (t := d.regs.r10)
      (u := d.regs.r11) hr1 hz1 hm1 hdf1
    rw [perm_cast h hi]
    unfold rowsS at hr
    by_cases hs : E.P.perm i - (i : Int) = (sk : Int)
    · rw [if_pos hs]; rw [if_pos hs] at hr
      exact next hr d1 hF1
    · rw [if_neg hs]; rw [if_neg hs] at hr
      dsimp only at hr
      generalize hw : words _ _ _ _ _ _ = o at hr
      rcases o with _ | _ | _
      · cases hr
      · cases hr
        exact row_body h Q sk i hi false d1 hw hF1 (by rw [hr1]) (fun e => by cases e) hF
      · exact row_body h Q sk i hi true d1 hw hF1 (by rw [hr1]) (fun _ d' hd' => next hr d' hd')
          (fun e => by cases e)
  | succ k ih =>
    intro i r d hk hr hF0 hT hF
    have next : rowsS E.P sk (k + 1) (i + 1) = some r → ∀ d', Fr E sk i d' → At 84 d' Q := by
      intro hr' d' hd'
      refine At.seq (blk_nr d' _ i E.P.m E.P.n (by omega) (by omega) hd'.rbp hd'.r12 hd'.r9 hd'.r8) ?_
      intro d1 hr1 hz1 hm1 hdf1
      rw [if_pos (by omega)]
      exact ih (i + 1) r d1 (by omega) hr' (fr_next hd' hr1 hz1 hm1 hdf1) hT hF
    have hi : i < E.P.n := by omega
    have hpp := h.perm_lt i hi
    refine At.seq (blk_skip d E.perm i (E.P.perm i).toNat sk (by omega) (by omega) hsk hF0.rsi hF0.r12 hF0.r15
      (by rw [hF0.mem]; exact h.load_perm i hi)) ?_
    intro d1 hr1 hz1 hm1 hdf1
    have hF1 : Fr E sk i d1 := hF0.of_regs (b := d.regs.rbx) (c := d.regs.rcx) (t := d.regs.r10)
      (u := d.regs.r11) hr1 hz1 hm1 hdf1
    rw [perm_cast h hi]
    unfold rowsS at hr
    by_cases hs : E.P.perm i - (i : Int) = (sk : Int)
    · rw [if_pos hs]; rw [if_pos hs] at hr
      exact next hr d1 hF1
    · rw [if_neg hs]; rw [if_neg hs] at hr
      dsimp only at hr
      generalize hw : words _ _ _ _ _ _ = o at hr
      rcases o with _ | _ | _
      · cases hr
      · cases hr
        exact row_body h Q sk i hi false d1 hw hF1 (by rw [hr1]) (fun e => by cases e) hF
      · exact row_body h Q sk i hi true d1 hw hF1 (by rw [hr1]) (fun _ d' hd' => next hr d' hd')
          (fun e => by cases e)

/-! ## The count loop -/

/-- The moved points below `i`. -/
def cnt (P : Par) (i : Nat) : Nat := (List.range i).countP (moved P)

theorem cnt_succ (P : Par) (i : Nat) : cnt P (i + 1) = cnt P i + if moved P i then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.countP_append]
  by_cases h : moved P i <;> simp [h]

theorem cnt_mono (P : Par) (i : Nat) : ∀ k, cnt P i ≤ cnt P (i + k)
  | 0 => Nat.le_refl _
  | k + 1 => by
    have := cnt_mono P i k
    rw [← Nat.add_assoc, cnt_succ]
    omega

theorem moved_iff {E : Ctx} (h : E.Ok) {i : Nat} (hi : i < E.P.n) :
    moved E.P i = true ↔ (E.P.perm i).toNat ≠ i := by
  unfold moved
  have := (h.dom.perm i hi).1
  simp only [bne_iff_ne, ne_eq]
  omega

theorem St.of_regs {E : Ctx} {sk : Nat} {d d' : MachineData} {a b c x t u v q : UInt64} (h : St E sk d)
    (hr : d'.regs = { d.regs with rax := a, rbx := b, rcx := c, rdx := x, r10 := t, r11 := u, r12 := v, rbp := q })
    (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : St E sk d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  constructor <;> simp only [hr, hz, hm, hdf] <;> assumption

/-- Skip offset for the dense path (`digraph` or `4 k > n`). -/
theorem skipOff_dense {P : Par} (h : sparse P = false) : skipOff P = P.n := by
  unfold skipOff; rw [h]; rfl

/-- From `.Lcnt` (16) at `i` with the budget `b = n / 4 - cnt i`: to `.Lstart` (29) with the skip
    offset `skipOff` (`digraph = 0` on this path). -/
theorem loop_cnt {E : Ctx} (h : E.Ok) (hdg : E.P.digraph = 0) (Q : MachineState → Prop) :
    ∀ (k i b : Nat) (d : MachineData), i + k = E.P.n → b + cnt E.P i = E.P.n / 4 → Cn E i b d →
      (∀ d', St E (skipOff E.P) d' → At 29 d' Q) →
      At 16 d Q := by
  have hnl := h.n_lt
  have hsp : sparse E.P = decide (cnt E.P E.P.n ≤ E.P.n / 4) := by
    unfold sparse nMoved
    rw [hdg]
    simp only [decide_true, Bool.true_and]
    apply decide_eq_decide.mpr
    unfold cnt; omega
  intro k
  induction k with
  | zero =>
    intro i b d hk hb hC hQ
    refine At.seq (blk_c1 16 19 27 (.inl ⟨rfl, rfl, rfl⟩) d i E.P.n (by omega) (by omega) hC.r12 hC.st.r8) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    refine At.seq (blk_sp d1) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hs : skipOff E.P = 0 := by
      have : cnt E.P E.P.n ≤ E.P.n / 4 := by rw [← show i = E.P.n by omega]; omega
      unfold skipOff
      rw [hsp, decide_eq_true this]
      rfl
    apply hQ
    have hS := hC.st
    rw [hs]
    exact ⟨by rw [hr2, hr1]; exact hS.rdi, by rw [hr2, hr1]; exact hS.rsi, by rw [hr2, hr1]; exact hS.r8,
      by rw [hr2, hr1]; exact hS.r9, by rw [hr2, hr1]; exact hS.r13, by rw [hr2]; rfl,
      by rw [hr2, hr1]; exact hS.rsp, by rw [hz2, hz1]; exact hS.zmm, by rw [hm2, hm1]; exact hS.mem,
      by rw [hdf2, hdf1]; exact hS.df⟩
  | succ k ih =>
    intro i b d hk hb hC hQ
    have hi : i < E.P.n := by omega
    refine At.seq (blk_c1 16 19 27 (.inl ⟨rfl, rfl, rfl⟩) d i E.P.n (by omega) (by omega) hC.r12 hC.st.r8) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos hi]
    have hpp := h.perm_lt i hi
    refine At.seq (blk_c2 d1 E.perm i (E.P.perm i).toNat (by omega) (by omega) (by rw [hr1]; exact hC.st.rsi)
      (by rw [hr1]; exact hC.r12) (by rw [hm1, hC.st.mem]; exact h.load_perm i hi)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hc := cnt_succ E.P i
    by_cases hmv : (E.P.perm i).toNat = i
    · rw [if_pos hmv]
      have : moved E.P i = false := by
        cases e : moved E.P i
        · rfl
        · exact absurd hmv ((moved_iff h hi).mp e)
      have hc' : cnt E.P (i + 1) = cnt E.P i := by simp [cnt_succ, this]
      refine At.seq (blk_c4 d2 i (by rw [hr2, hr1]; exact hC.r12)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      refine ih (i + 1) b d3 (by omega) (by omega) ⟨?_, by rw [hr3], by rw [hr3, hr2, hr1]; exact hC.rdx⟩ hQ
      exact ((hC.st.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2).of_regs hr3 hz3 hm3 hdf3
    · rw [if_neg hmv]
      have : moved E.P i = true := (moved_iff h hi).mpr hmv
      have hc' : cnt E.P (i + 1) = cnt E.P i + 1 := by simp [cnt_succ, this]
      have hS2 : St E E.P.n d2 := (hC.st.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2
      have hrdx2 : d2.regs.rdx.toBitVec = BitVec.ofNat 64 b := by rw [hr2, hr1]; exact hC.rdx
      by_cases hb0 : b = 0
      · subst hb0
        refine At.seq (blk_c3z d2 hrdx2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        have hm' := cnt_mono E.P (i + 1) k
        have hs : skipOff E.P = E.P.n := by
          apply skipOff_dense
          rw [hsp]; simp only [decide_eq_false_iff_not]
          rw [show i + 1 + k = E.P.n by omega] at hm'; omega
        apply hQ
        rw [hs]
        exact hS2.of_regs hr3 hz3 hm3 hdf3
      · refine At.seq (blk_c3 d2 b (by omega) (by omega) hrdx2) ?_
        intro d3 hr3 hz3 hm3 hdf3
        refine At.seq (blk_c4 d3 i (by rw [hr3, hr2, hr1]; exact hC.r12)) ?_
        intro d4 hr4 hz4 hm4 hdf4
        refine ih (i + 1) (b - 1) d4 (by omega) (by omega) ⟨?_, by rw [hr4], by rw [hr4, hr3]⟩ hQ
        exact (hS2.of_regs hr3 hz3 hm3 hdf3).of_regs hr4 hz4 hm4 hdf4

/-! ## Phase 2 -/

theorem W2.of_regs {E : Ctx} {w : Nat} {d d' : MachineData} {a b c x t u v q : UInt64} (h : W2 E w d)
    (hr : d'.regs = { d.regs with rax := a, rbx := b, rcx := c, rdx := x, r10 := t, r13 := u, r15 := v, rbp := q })
    (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : W2 E w d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  constructor <;> simp only [hr, hz, hm, hdf] <;> assumption

theorem Bt.of_regs {E : Ctx} {w l : Nat} {M : BitVec 64} {i : Nat} {d d' : MachineData} {a c x : UInt64}
    (h : Bt E w l M i d)
    (hr : d'.regs = { d.regs with rax := a, rcx := c, rdx := x })
    (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : Bt E w l M i d' := by
  obtain ⟨⟨hw, h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨hw.of_regs (b := d.regs.rbx) (t := d.regs.r10) (u := d.regs.r13) (v := d.regs.r15) (q := d.regs.rbp)
    hr hz hm hdf, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [hr] <;> assumption

/-- The asm's instruction for phase A (`true`) or B (`false`). -/
abbrev pA (ab : Bool) (a b : Nat) : Nat := if ab then a else b

/-- The bits loops `.LbA` (`ab`) / `.LbB`: as `loop_bits`, with `r14` the `perm` base and `rdx`
    the scratch `x - 1`. -/
theorem loop_bits2 {E : Ctx} (h : E.Ok) (w l : Nat) (M : BitVec 64) (i : Nat) (hi : i < E.P.n)
    (hw : w < E.P.m) (ab : Bool) (Q : MachineState → Prop) :
    ∀ (f : Nat) (x : BitVec 64) (r : Bool) (d : MachineData),
      x ≠ 0 →
      (∀ j < 64, f ≤ j → x.getMsbD j = false) →
      (∀ j < 64, x.getMsbD j = true → (row E.P i w).getMsbD j = true) →
      bitsG E.P (row E.P (E.P.perm i).toNat) w f x = some r →
      Bt E w l M i d → d.regs.rax.toBitVec = x →
      (r = true → ∀ d', Bt E w l M i d' → At (pA ab 132 145) d' Q) →
      (r = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At (pA ab 157 175) d Q := by
  intro f
  induction f with
  | zero =>
    intro x r d hx hz _ _ _ _ _ _
    exact absurd (eq_zero_of_msb (fun j hj => hz j hj (Nat.zero_le _))) hx
  | succ f ih =>
    intro x r d hx hz hsub hbits hB hrax hT hF
    have hx0 : ¬ x = 0#64 := hx
    unfold bitsG at hbits
    rw [if_neg hx0] at hbits
    dsimp only at hbits
    obtain ⟨hc, hbset, -, -⟩ := topElt_spec hx
    have hblt : 63 - x.ctz.toNat < 64 := by omega
    have hq := h.elt_lt i w (63 - x.ctz.toNat) hi hw hblt (hsub _ hblt hbset)
    have hpp := h.perm_lt i hi
    generalize hpdef : (E.P.perm (64 * w + (63 - x.ctz.toNat))).toNat = p at hbits
    have hpn : p < E.P.n := hpdef ▸ h.perm_lt _ hq
    have hnl := h.n_lt
    have hnm := h.n_le
    generalize hpp' : (E.P.perm i).toNat = pp at hbits hpp
    have hB10 : d.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * pp)) := by rw [hB.r10, hpp']
    refine At.seq (blk_t (pA ab 157 175) (pA ab 160 178) (by cases ab <;> decide) d x hx hrax) ?_
    intro d1 hr1 hz1 hm1 hdf1
    refine At.seq (blk_ld (pA ab 160 178) (pA ab 164 182) (by cases ab <;> decide) d1
      (E.perm + BitVec.ofNat 64 (256 * w))
      (E.g + BitVec.ofNat 64 (8 * (E.P.m * pp))) (row E.P pp (p / 64)) (63 - x.ctz.toNat) p hblt (by omega)
      (by rw [hr1]) (by rw [hr1]; exact hB.rw.w2.r14) (by rw [hr1]; exact hB10)
      ?lp ?ly) ?_
    case lp => rw [hm1, hB.rw.w2.mem, addr_perm, h.load_perm _ hq, hpdef]
    case ly => rw [hm1, hB.rw.w2.mem, addr_row, h.load_row pp (p / 64) hpp (by omega)]
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_bC (pA ab 164 182) (pA ab 165 183) (by cases ab <;> decide) d2 (row E.P pp (p / 64)) p
      (by rw [hr2]) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have hB3 : Bt E w l M i d3 := ((hB.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2).of_regs hr3 hz3 hm3 hdf3
    have hrax3 : d3.regs.rax.toBitVec = x := by rw [hr3, hr2, hr1]; exact hrax
    have bD := blk_bD (pA ab 165 183) (pA ab 167 185) (by cases ab <;> decide) d3 _ (by rw [hr3])
    rw [← isElt_msb (row E.P pp) p] at bD
    by_cases he : isElt (row E.P pp) p
    · rw [if_pos he] at hbits
      rw [if_pos he] at bD
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      have hB4 : Bt E w l M i d4 := hB3.of_regs (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
        (by rw [hr4]) hz4 hm4 hdf4
      refine At.seq (blk_dec1 (pA ab 167 185) (pA ab 168 186) (by cases ab <;> decide) d4 x
        (by rw [hr4]; exact hrax3)) ?_
      intro d5 hr5 hz5 hm5 hdf5
      refine At.seq (blk_clr (pA ab 168 186) (pA ab 132 145) (pA ab 157 175) (by cases ab <;> decide) d5 x (x - 1)
        (by rw [hr5, hr4]; exact hrax3) (by rw [hr5])) ?_
      intro d6 hr6 hz6 hm6 hdf6
      have hB6 : Bt E w l M i d6 := (hB4.of_regs hr5 hz5 hm5 hdf5).of_regs hr6 hz6 hm6 hdf6
      have hrax6 : d6.regs.rax.toBitVec = x &&& (x - 1) := by rw [hr6]
      by_cases hx' : x &&& (x - 1) = 0
      · rw [if_pos hx']
        rw [hx'] at hbits
        cases (bitsG_zero E.P (row E.P pp) w f).symm.trans hbits
        exact hT rfl d6 hB6
      · rw [if_neg hx']
        rw [← hpp'] at hbits
        exact ih _ r d6 hx' (bitsG_step hx hz) (fun j hj hb => hsub j hj (and_sub hb)) hbits hB6
          hrax6 hT hF
    · rw [if_neg he] at hbits
      rw [if_neg he] at bD
      cases hbits
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      exact hF rfl d4 ⟨by rw [hr4]; exact hB3.rw.w2.rsp, by rw [hz4]; exact hB3.rw.w2.zmm,
        by rw [hm4]; exact hB3.rw.w2.mem, by rw [hdf4]; exact hB3.rw.w2.df⟩

/-- A hit (`.LhA`/`.LhB`) of row `i` with the word `x ≠ 0` (inside row `i`'s word `w`): the result is
    `allElt` of `x`. -/
theorem loop_hit {E : Ctx} (h : E.Ok) (w l : Nat) (M : BitVec 64) (i : Nat) (hi : i < E.P.n)
    (hw : w < E.P.m) (ab : Bool) (Q : MachineState → Prop) (x : BitVec 64) (d : MachineData) (hx : x ≠ 0)
    (hsub : ∀ j < 64, x.getMsbD j = true → (row E.P i w).getMsbD j = true)
    (hR : Rw E w l M i d) (hrax : d.regs.rax.toBitVec = x)
    (hT : allElt E.P (row E.P (E.P.perm i).toNat) w x = true → ∀ d', Rw E w l M i d' → At (pA ab 132 145) d' Q)
    (hF : allElt E.P (row E.P (E.P.perm i).toNat) w x = false → ∀ d', Fin0 E d' → At 192 d' Q) :
    At (pA ab 153 171) d Q := by
  have hpp := h.perm_lt i hi
  have hnl := h.n_lt
  have hm := h.m_lt
  refine At.seq (blk_h (pA ab 153 171) (pA ab 157 175) (by cases ab <;> decide) d E.g E.perm i E.P.m
    (E.P.perm i).toNat (by omega) (by omega) hR.w2.rdi hR.w2.rsi hR.rbx hR.w2.r9
    (by rw [hR.w2.mem]; exact h.load_perm i hi)) ?_
  intro d1 hr1 hz1 hm1 hdf1
  have hB : Bt E w l M i d1 := by
    obtain ⟨hw2, h1, h2, h3, h4⟩ := hR
    refine ⟨⟨hw2.of_regs (a := d.regs.rax) (b := d.regs.rbx) (c := d.regs.rcx) (u := d.regs.r13)
      (v := d.regs.r15) (q := d.regs.rbp) hr1 hz1 hm1 hdf1, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [hr1] <;>
      first | assumption | rfl
  exact loop_bits2 h w l M i hi hw ab Q 64 x _ d1 hx (fun j hj hj' => by omega) hsub
    (bitsG_allElt _ _ _ 64 x (fun j hj hj' => by omega)) hB (by rw [hr1]; exact hrax)
    (fun e d' hd' => hT e d' hd'.rw) hF

theorem rowHit_A (P : Par) (w i : Nat) (M : BitVec 64) :
    rowHit P w i (-1#64) M = allElt P (row P (P.perm i).toNat) w (row P i w &&& M) := by
  unfold rowHit
  rw [show (-1#64 : BitVec 64) &&& row P i w = row P i w from BitVec.allOnes_and]

/-- `.LiA` (126) from row `i` to `64 w`: the rows before word `w`, unmasked. -/
theorem loop_rowsA {E : Ctx} (h : E.Ok) (w l : Nat) (M : BitVec 64) (hw : 64 * w < E.P.n)
    (Q : MachineState → Prop) :
    ∀ (k i : Nat) (d : MachineData), i + k = 64 * w → Rw E w l M i d →
      (rowsA E.P w M i = true → ∀ d', Rw E w l M (64 * w) d' → At 136 d' Q) →
      (rowsA E.P w M i = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 126 d Q := by
  have hnl := h.n_lt
  have hnm := h.n_le
  have hwm : w < E.P.m := by omega
  intro k
  induction k with
  | zero =>
    intro i d hk hR hT _
    refine At.seq (blk_iA d i (64 * w) (by omega) (by omega) hR.rbx hR.w2.r12) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    rw [rowsA_eq, if_pos (by omega)] at hT
    rw [show i = 64 * w by omega] at hR
    exact hT rfl d1 ⟨hR.w2.of_regs hr1 hz1 hm1 hdf1, by rw [hr1]; exact hR.r15, by rw [hr1]; exact hR.rbx,
      by rw [hr1]; exact hR.r13, by rw [hr1]; exact hR.rbp⟩
  | succ k ih =>
    intro i d hk hR hT hF
    have hi : i < E.P.n := by omega
    refine At.seq (blk_iA d i (64 * w) (by omega) (by omega) hR.rbx hR.w2.r12) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    rw [rowsA_eq, if_neg (by omega), rowHit_A] at hT hF
    refine At.seq (blk_iA2 d1 (E.g + BitVec.ofNat 64 (8 * (i * E.P.m + w))) M (row E.P i w) (by rw [hr1]; exact hR.rbp) (by rw [hr1]; exact hR.r13)
      (by rw [hm1, hR.w2.mem]; exact h.load_row i w hi hwm)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    have hR2 : Rw E w l M i d2 :=
      ⟨(hR.w2.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2, by rw [hr2, hr1]; exact hR.r15,
        by rw [hr2, hr1]; exact hR.rbx, by rw [hr2, hr1]; exact hR.r13, by rw [hr2, hr1]; exact hR.rbp⟩
    -- the next row (`.LnA`, 132)
    have next : allElt E.P (row E.P (E.P.perm i).toNat) w (row E.P i w &&& M) = true →
        ∀ d', Rw E w l M i d' → At 132 d' Q := by
      intro ha d' hd'
      refine At.seq (blk_nA 132 126 (.inl ⟨rfl, rfl⟩) d' _ _ i hd'.rbx hd'.rbp hd'.w2.r11) ?_
      intro d3 hr3 hz3 hm3 hdf3
      refine ih (i + 1) d3 (by omega) ⟨hd'.w2.of_regs hr3 hz3 hm3 hdf3, by rw [hr3]; exact hd'.r15,
        by rw [hr3], by rw [hr3]; exact hd'.r13, ?_⟩ ?_ ?_
      · rw [hr3]; exact addr_p2row ..
      · intro e'; exact hT (by rw [ha, e']; rfl)
      · intro e'; exact hF (by rw [ha, e']; rfl)
    by_cases hy : row E.P i w &&& M = 0
    · rw [if_pos hy]
      have hy' : row E.P i w &&& M = 0#64 := hy
      exact next (by rw [hy', allElt_zero]) d2 hR2
    · rw [if_neg hy]
      exact loop_hit h w l M i hi hwm true Q _ d2 hy (fun j _ hb => and_sub hb) hR2 (by rw [hr2])
        (fun e d' hd' => next e d' hd') (fun e => hF (by rw [e, Bool.false_and]))

theorem rowHit_B (P : Par) (w i : Nat) (M : BitVec 64) :
    rowHit P w i (bitmask (i % 64)) M = allElt P (row P (P.perm i).toNat) w (bitmask (i % 64) &&& row P i w &&& M) :=
  rfl

/-- `.LiB` (136) from row `i` to the limit `l`: the bits after `i`. -/
theorem loop_rowsB {E : Ctx} (h : E.Ok) (w l : Nat) (M : BitVec 64) (hw : 64 * w < E.P.n) (hl : l ≤ E.P.n)
    (Q : MachineState → Prop) :
    ∀ (k i : Nat) (d : MachineData), i + k = l → Rw E w l M i d →
      (rowsB E.P w M l i = true → ∀ d', W2 E w d' → At 149 d' Q) →
      (rowsB E.P w M l i = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 136 d Q := by
  have hnl := h.n_lt
  have hnm := h.n_le
  have hwm : w < E.P.m := by omega
  intro k
  induction k with
  | zero =>
    intro i d hk hR hT _
    refine At.seq (blk_m1 136 139 149 (.inr ⟨rfl, rfl, rfl⟩) d i l (by omega) (by omega) hR.rbx hR.r15) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    rw [rowsB_eq, if_pos (by omega)] at hT
    exact hT rfl d1 (hR.w2.of_regs hr1 hz1 hm1 hdf1)
  | succ k ih =>
    intro i d hk hR hT hF
    have hi : i < E.P.n := by omega
    refine At.seq (blk_m1 136 139 149 (.inr ⟨rfl, rfl, rfl⟩) d i l (by omega) (by omega) hR.rbx hR.r15) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    rw [rowsB_eq, if_neg (by omega), rowHit_B] at hT hF
    refine At.seq (blk_mov 139 141 _ (.inr ⟨rfl, rfl, rfl⟩) d1 i (by omega) (by rw [hr1]; exact hR.rbx)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_shr 141 142 (.inr (.inr ⟨rfl, rfl⟩)) d2 i _ (by rw [hr2]) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    refine At.seq (blk_iB2 d3 (bitmask (i % 64)) (E.g + BitVec.ofNat 64 (8 * (i * E.P.m + w))) M (row E.P i w)
      (by rw [hr3]; rfl)
      (by rw [hr3, hr2, hr1]; exact hR.rbp)
      (by rw [hr3, hr2, hr1]; exact hR.r13) (by rw [hm3, hm2, hm1, hR.w2.mem]; exact h.load_row i w hi hwm)) ?_
    intro d4 hr4 hz4 hm4 hdf4
    have hR4 : Rw E w l M i d4 :=
      ⟨(((hR.w2.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2).of_regs hr3 hz3 hm3 hdf3).of_regs
          hr4 hz4 hm4 hdf4,
        by rw [hr4, hr3, hr2, hr1]; exact hR.r15, by rw [hr4, hr3, hr2, hr1]; exact hR.rbx,
        by rw [hr4, hr3, hr2, hr1]; exact hR.r13, by rw [hr4, hr3, hr2, hr1]; exact hR.rbp⟩
    have next : allElt E.P (row E.P (E.P.perm i).toNat) w (bitmask (i % 64) &&& row E.P i w &&& M) = true →
        ∀ d', Rw E w l M i d' → At 145 d' Q := by
      intro ha d' hd'
      refine At.seq (blk_nA 145 136 (.inr ⟨rfl, rfl⟩) d' _ _ i hd'.rbx hd'.rbp hd'.w2.r11) ?_
      intro d5 hr5 hz5 hm5 hdf5
      refine ih (i + 1) d5 (by omega) ⟨hd'.w2.of_regs hr5 hz5 hm5 hdf5, by rw [hr5]; exact hd'.r15,
        by rw [hr5], by rw [hr5]; exact hd'.r13, ?_⟩ ?_ ?_
      · rw [hr5]; exact addr_p2row ..
      · intro e'; exact hT (by rw [ha, e']; rfl)
      · intro e'; exact hF (by rw [ha, e']; rfl)
    by_cases hy : bitmask (i % 64) &&& row E.P i w &&& M = 0
    · rw [if_pos hy]
      have hy' : bitmask (i % 64) &&& row E.P i w &&& M = 0#64 := hy
      exact next (by rw [hy', allElt_zero]) d4 hR4
    · rw [if_neg hy]
      exact loop_hit h w l M i hi hwm false Q _ d4 hy
        (fun j _ hb => by simp only [BitVec.getMsbD_and, Bool.and_eq_true] at hb; exact hb.1.2)
        hR4 (by rw [hr4])
        (fun e d' hd' => next e d' hd') (fun e => hF (by rw [e, Bool.false_and]))

/-- `.Lm` (106) from `jj` to the limit `l`: the moved points of word `w`. -/
theorem loop_m {E : Ctx} (h : E.Ok) (w l : Nat) (hl : l ≤ E.P.n) (Q : MachineState → Prop) :
    ∀ (k j : Nat) (acc : BitVec 64) (d : MachineData), j + k = l → Mk E w l j acc d →
      (∀ d', Mk E w l l (mloop E.P l j acc) d' → At 119 d' Q) →
      At 106 d Q := by
  have hnl := h.n_lt
  intro k
  induction k with
  | zero =>
    intro j acc d hk hM hT
    refine At.seq (blk_m1 106 109 119 (.inl ⟨rfl, rfl, rfl⟩) d j l (by omega) (by omega) hM.rbx hM.r15) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    rw [mloop_eq, if_pos (by omega)] at hT
    rw [show j = l by omega] at hM
    exact hT d1 ⟨hM.w2.of_regs hr1 hz1 hm1 hdf1, by rw [hr1]; exact hM.r15, by rw [hr1]; exact hM.rbx,
      by rw [hr1]; exact hM.r13⟩
  | succ k ih =>
    intro j acc d hk hM hT
    have hj : j < E.P.n := by omega
    have hpp := h.perm_lt j hj
    refine At.seq (blk_m1 106 109 119 (.inl ⟨rfl, rfl, rfl⟩) d j l (by omega) (by omega) hM.rbx hM.r15) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_pos (by omega)]
    rw [mloop_eq, if_neg (by omega)] at hT
    refine At.seq (blk_m2 d1 E.perm j (E.P.perm j).toNat (by omega) (by omega) (by rw [hr1]; exact hM.w2.rsi)
      (by rw [hr1]; exact hM.rbx) (by rw [hm1, hM.w2.mem]; exact h.load_perm j hj)) ?_
    intro d2 hr2 hz2 hm2 hdf2
    by_cases hmv : (E.P.perm j).toNat = j
    · rw [if_pos hmv]
      have e : moved E.P j = false := by
        cases e : moved E.P j
        · rfl
        · exact absurd hmv ((moved_iff h hj).mp e)
      rw [e, if_neg (by simp)] at hT
      refine At.seq (blk_m4 d2 j (by rw [hr2, hr1]; exact hM.rbx)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      exact ih (j + 1) acc d3 (by omega)
        ⟨((hM.w2.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2).of_regs hr3 hz3 hm3 hdf3,
          by rw [hr3, hr2, hr1]; exact hM.r15, by rw [hr3], by rw [hr3, hr2, hr1]; exact hM.r13⟩ hT
    · rw [if_neg hmv]
      have e : moved E.P j = true := (moved_iff h hj).mpr hmv
      rw [e, if_pos rfl] at hT
      refine At.seq (blk_mov 112 114 _ (.inl ⟨rfl, rfl, rfl⟩) d2 j (by omega) (by rw [hr2, hr1]; exact hM.rbx)) ?_
      intro d3 hr3 hz3 hm3 hdf3
      refine At.seq (blk_shr 114 115 (.inr (.inl ⟨rfl, rfl⟩)) d3 j _ (by rw [hr3]) (by rw [hr3])) ?_
      intro d4 hr4 hz4 hm4 hdf4
      refine At.seq (blk_or d4 acc _ (by rw [hr4, hr3, hr2, hr1]; exact hM.r13) (by rw [hr4])) ?_
      intro d5 hr5 hz5 hm5 hdf5
      refine At.seq (blk_m4 d5 j (by rw [hr5, hr4, hr3, hr2, hr1]; exact hM.rbx)) ?_
      intro d6 hr6 hz6 hm6 hdf6
      exact ih (j + 1) _ d6 (by omega)
        ⟨(((((hM.w2.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2).of_regs hr3 hz3 hm3 hdf3).of_regs
            hr4 hz4 hm4 hdf4).of_regs hr5 hz5 hm5 hdf5).of_regs hr6 hz6 hm6 hdf6,
          by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hM.r15, by rw [hr6], by rw [hr6, hr5]⟩ hT

theorem lim_le (P : Par) (w : Nat) : lim P w ≤ P.n := Nat.min_le_left _ _

/-- One word of phase 2, from 98 (after `64 w < n`): to `.Lwnext` (149), or `FALSE`. -/
theorem loop_word {E : Ctx} (h : E.Ok) (w : Nat) (hw : 64 * w < E.P.n) (Q : MachineState → Prop)
    (d : MachineData) (hW : W2 E w d)
    (hT : word2 E.P w = true → ∀ d', W2 E w d' → At 149 d' Q)
    (hF : word2 E.P w = false → ∀ d', Fin0 E d' → At 192 d' Q) :
    At 98 d Q := by
  have hnl := h.n_lt
  refine At.seq (blk_lim d (64 * w) E.P.n (by omega) (by omega) hW.r12 hW.r8) ?_
  intro d1 hr1 hz1 hm1 hdf1
  refine At.seq (blk_lim2 d1) ?_
  intro d2 hr2 hz2 hm2 hdf2
  have hlim : min E.P.n (64 * w + 64) = lim E.P w := rfl
  rw [hlim] at hr1
  have hl := lim_le E.P w
  have hl' : 64 * w ≤ lim E.P w := by unfold lim; omega
  refine loop_m h w (lim E.P w) hl Q (lim E.P w - 64 * w) (64 * w) 0 d2 (by omega)
    ⟨(hW.of_regs hr1 hz1 hm1 hdf1).of_regs hr2 hz2 hm2 hdf2, by rw [hr2, hr1], by rw [hr2, hr1]; exact hW.r12,
      by rw [hr2]⟩ ?_
  intro d3 hM3
  have hmask : mloop E.P (lim E.P w) (64 * w) 0 = mask E.P w := rfl
  rw [hmask] at hM3
  refine At.seq (blk_md d3 _ hM3.r13) ?_
  intro d4 hr4 hz4 hm4 hdf4
  have hW4 : W2 E w d4 := hM3.w2.of_regs hr4 hz4 hm4 hdf4
  unfold word2 at hT hF
  by_cases hM0 : mask E.P w = 0#64
  · rw [if_pos (show mask E.P w = 0 from hM0)]
    rw [if_pos hM0] at hT
    exact hT rfl d4 hW4
  · rw [if_neg (show ¬ mask E.P w = 0 from hM0)]
    rw [if_neg hM0] at hT hF
    refine At.seq (blk_md2 d4 E.g (64 * w) (by omega) hW4.rdi hW4.r12) ?_
    intro d5 hr5 hz5 hm5 hdf5
    refine loop_rowsA h w (lim E.P w) (mask E.P w) hw Q (64 * w) 0 d5 (by omega)
      ⟨hW4.of_regs hr5 hz5 hm5 hdf5, by rw [hr5, hr4]; exact hM3.r15, by rw [hr5]; rfl,
        by rw [hr5, hr4]; exact hM3.r13, by rw [hr5]; exact addr_p2start ..⟩ ?_ ?_
    · intro hA d6 hR6
      refine loop_rowsB h w (lim E.P w) (mask E.P w) hw hl Q (lim E.P w - 64 * w) (64 * w) d6 (by omega) hR6 ?_ ?_
      · intro hB d7 hW7; exact hT (by rw [hA, hB]; rfl) d7 hW7
      · intro hB; exact hF (by rw [hA, hB]; rfl)
    · intro hA; exact hF (by rw [hA]; rfl)

/-- `.Lw` (95) from word `w`: the words of phase 2, to `.Ltrue` (189) or `.Lfalse` (192). -/
theorem loop_words2 {E : Ctx} (h : E.Ok) (Q : MachineState → Prop) :
    ∀ (k w : Nat) (d : MachineData), E.P.n ≤ 64 * (w + k) → 64 * w < E.P.n + 64 → W2 E w d →
      (words2 E.P w = true → ∀ d', Fin0 E d' → At 189 d' Q) →
      (words2 E.P w = false → ∀ d', Fin0 E d' → At 192 d' Q) →
      At 95 d Q := by
  have hnl := h.n_lt
  intro k
  induction k with
  | zero =>
    intro w d hk hw0 hW hT _
    refine At.seq (blk_c1 95 98 189 (.inr ⟨rfl, rfl, rfl⟩) d (64 * w) E.P.n (by omega) (by omega) hW.r12 hW.r8) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [if_neg (by omega)]
    rw [words2_eq, if_pos (by omega)] at hT
    exact hT rfl d1 (hW.of_regs hr1 hz1 hm1 hdf1).fin
  | succ k ih =>
    intro w d hk hw0 hW hT hF
    refine At.seq (blk_c1 95 98 189 (.inr ⟨rfl, rfl, rfl⟩) d (64 * w) E.P.n (by omega) (by omega) hW.r12 hW.r8) ?_
    intro d1 hr1 hz1 hm1 hdf1
    by_cases hw : 64 * w < E.P.n
    · rw [if_pos hw]
      rw [words2_eq, if_neg (by omega)] at hT hF
      refine loop_word h w hw Q d1 (hW.of_regs hr1 hz1 hm1 hdf1) ?_ ?_
      · intro hw2 d2 hW2
        refine At.seq (blk_wn d2 (64 * w) _ hW2.r12 hW2.r14) ?_
        intro d3 hr3 hz3 hm3 hdf3
        refine ih (w + 1) d3 (by omega) (by omega) ⟨by rw [hr3]; exact hW2.rdi, by rw [hr3]; exact hW2.rsi,
          by rw [hr3]; exact hW2.r8, by rw [hr3]; exact hW2.r9, by rw [hr3]; exact hW2.r11, ?_, ?_,
          by rw [hr3]; exact hW2.rsp, by rw [hz3]; exact hW2.zmm, by rw [hm3]; exact hW2.mem,
          by rw [hdf3]; exact hW2.df⟩ ?_ ?_
        · rw [hr3]; show BitVec.ofNat 64 (64 * w + 64) = _; congr 1
        · rw [hr3]; show _ + 256#64 = _; rw [addr_pw]
        · intro e; exact hT (by rw [hw2, e]; rfl)
        · intro e; exact hF (by rw [hw2, e]; rfl)
      · intro e; exact hF (by rw [e]; rfl)
    · rw [if_neg hw]
      rw [words2_eq, if_pos (by omega)] at hT
      exact hT rfl d1 (hW.of_regs hr1 hz1 hm1 hdf1).fin

end NautyVerified.Hybrid.IaAsm
