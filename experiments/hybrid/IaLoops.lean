import IaBlocks
import IaState

/-!
# The loops of `isautom_core`

`loop_bits`: from `.L12` (37) with a nonzero word `x` of row `i`, word `w`, the model's `bits`
(at most `f` rounds, the bits before `64 - f` clear): on `TRUE` the routine reaches `.L10` (52)
with the word registers, on `FALSE` it reaches `.L11` (68). `loop_next`: from `.L10` after word
`w`, the remaining words of the row (`wordsAfter`), to `.L13` (60) or `.L11`. `loop_rows`: from
`.L14` (12), the rows `i .. n-1`, to `.L7` (65) or `.L11`.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.Hybrid.CellsAsm NautyVerified.IsautomCore
open NautyVerified.RefineCells (isElt)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

set_option linter.deprecated false

/-- The registers the bits loop leaves alone (it writes `rax`, `rcx`, `rdx`). -/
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
  r14 : d'.regs.r14 = d.regs.r14
  r15 : d'.regs.r15 = d.regs.r15
  zmms : d'.zmms = d.zmms
  dmem : d'.dmem = d.dmem
  df : d'.df = d.df

theorem Keep.trans {d d' d'' : MachineData} (a : Keep d d') (b : Keep d' d'') : Keep d d'' :=
  ⟨b.rbx.trans a.rbx, b.rsi.trans a.rsi, b.rdi.trans a.rdi, b.rsp.trans a.rsp, b.rbp.trans a.rbp,
    b.r8.trans a.r8, b.r9.trans a.r9, b.r10.trans a.r10, b.r11.trans a.r11, b.r12.trans a.r12,
    b.r13.trans a.r13, b.r14.trans a.r14, b.r15.trans a.r15, b.zmms.trans a.zmms, b.dmem.trans a.dmem,
    b.df.trans a.df⟩

theorem Keep.fr {E : Ctx} {i : Nat} {d d' : MachineData} (k : Keep d d') (h : Fr E i d) : Fr E i d' :=
  ⟨by rw [k.rdi]; exact h.rdi, by rw [k.rsi]; exact h.rsi, by rw [k.r8]; exact h.r8, by rw [k.r9]; exact h.r9,
    by rw [k.r12]; exact h.r12, by rw [k.r13]; exact h.r13, by rw [k.rbp]; exact h.rbp, by rw [k.rsp]; exact h.rsp,
    by rw [k.r14]; exact h.r14, by rw [k.r15]; exact h.r15, by rw [k.zmms]; exact h.zmm,
    by rw [k.dmem]; exact h.mem, by rw [k.df]; exact h.df⟩

theorem Keep.wd {E : Ctx} {i w : Nat} {d d' : MachineData} (k : Keep d d') (h : Wd E i w d) : Wd E i w d' :=
  ⟨k.fr h.fr, by rw [k.r10]; exact h.r10, by rw [k.r11]; exact h.r11, by rw [k.rbx]; exact h.rbx⟩

/-- A block's `Post` writing only `rax`, `rcx`, `rdx`. -/
theorem keep_of {d d' : MachineData} {a c x : UInt64}
    (hr : d'.regs = { d.regs with rax := a, rcx := c, rdx := x }) (hz : d'.zmms = d.zmms) (hm : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : Keep d d' := by
  constructor <;> first | (rw [hr]) | exact hz | exact hm | exact hdf

variable [Kraken.WellFormedLayout ia]

theorem loop_bits {E : Ctx} (h : E.Ok) (i w : Nat) (hi : i < E.P.n) (hw : w < E.P.m)
    (Q : MachineState → Prop) :
    ∀ (f : Nat) (x : BitVec 64) (r : Bool) (d : MachineData),
      x ≠ 0 →
      (∀ j < 64 - f, x.getMsbD j = false) →
      (∀ j < 64, x.getMsbD j = true → (row E.P i w).getMsbD j = true) →
      bits E.P (row E.P (E.P.perm i).toNat) w f x = some r →
      Wd E i w d → d.regs.rax.toBitVec = x →
      (r = true → ∀ d', Wd E i w d' → At 52 d' Q) →
      (r = false → ∀ i' d', Fr E i' d' → At 68 d' Q) →
      At 37 d Q := by
  intro f
  induction f with
  | zero =>
    intro x r d hx hz _ _ _ _ _ _
    exact absurd (bits_fuel hz) hx
  | succ f ih =>
    intro x r d hx hz hsub hbits hW hrax hT hF
    have hx0 : ¬ x = 0#64 := hx
    unfold bits at hbits
    rw [if_neg hx0] at hbits
    dsimp only at hbits
    obtain ⟨hblt, hbset, -⟩ := clzOf_spec hx
    have hcl := clz_eq_clzOf hx
    have hq := h.elt_lt i w (clzOf x) hi hw hblt (hsub _ hblt hbset)
    have hpp := h.perm_lt i hi
    generalize hpdef : (E.P.perm (64 * w + clzOf x)).toNat = p at hbits
    have hpn : p < E.P.n := hpdef ▸ h.perm_lt _ hq
    have hnl := h.n_lt
    have hnm := h.n_le
    generalize hpp' : (E.P.perm i).toNat = pp at hbits hpp
    have hW10 : d.regs.r10.toBitVec = E.g + BitVec.ofNat 64 (8 * (E.P.m * pp)) := by rw [hW.r10, hpp']
    refine At.seq (blk_bA d x hx hrax) ?_
    intro d1 hr1 hz1 hm1 hdf1
    rw [hcl] at hr1
    refine At.seq (blk_bB d1 x (1#64 <<< (63 - clzOf x)) (E.perm + BitVec.ofNat 64 (256 * w))
      (E.g + BitVec.ofNat 64 (8 * (E.P.m * pp))) (row E.P pp (p / 64)) (clzOf x) p hblt (by omega)
      (by rw [hr1]; exact hrax) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]; exact hW.r11) (by rw [hr1]; exact hW10)
      ?lp ?ly) ?_
    case lp => rw [hm1, hW.fr.mem, addr_perm, h.load_perm _ hq, hpdef]
    case ly => rw [hm1, hW.fr.mem, addr_row, h.load_row pp (p / 64) hpp (by omega)]
    intro d2 hr2 hz2 hm2 hdf2
    refine At.seq (blk_bC d2 (row E.P pp (p / 64)) p (by rw [hr2]) (by rw [hr2])) ?_
    intro d3 hr3 hz3 hm3 hdf3
    have k3 : Keep d d3 := by
      refine (keep_of hr1 hz1 hm1 hdf1).trans ((keep_of hr2 hz2 hm2 hdf2).trans ?_)
      exact keep_of (a := d2.regs.rax) (c := d2.regs.rcx) hr3 hz3 hm3 hdf3
    have bD := blk_bD d3 _ (by rw [hr3])
    rw [← isElt_msb (row E.P pp) p] at bD
    by_cases he : isElt (row E.P pp) p
    · rw [if_pos he] at hbits
      rw [if_pos he] at bD
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      have hrax4 : d4.regs.rax.toBitVec = x &&& bitmask (clzOf x) := by
        rw [hr4, hr3, hr2, ← clear_eq hx]
      have k4 : Keep d d4 := k3.trans (keep_of (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
        (by rw [hr4]) hz4 hm4 hdf4)
      refine At.seq (blk_bE d4 _ hrax4) ?_
      intro d5 hr5 hz5 hm5 hdf5
      have k5 : Keep d d5 := k4.trans (keep_of (a := d4.regs.rax) (c := d4.regs.rcx) (x := d4.regs.rdx)
        (by rw [hr5]) hz5 hm5 hdf5)
      by_cases hx' : x &&& bitmask (clzOf x) = 0
      · rw [if_pos hx']
        rw [hx'] at hbits
        cases (bits_zero E.P (row E.P pp) w f).symm.trans hbits
        exact hT rfl d5 (k5.wd hW)
      · rw [if_neg hx']
        rw [← hpp'] at hbits
        exact ih _ r d5 hx' (bits_step hx hz) (fun j hj hb => hsub j hj (and_sub hb)) hbits (k5.wd hW)
          (by rw [hr5, hrax4]) hT hF
    · rw [if_neg he] at hbits
      rw [if_neg he] at bD
      cases hbits
      refine At.seq bD ?_
      intro d4 hr4 hz4 hm4 hdf4
      have k4 : Keep d d4 := k3.trans (keep_of (a := d3.regs.rax) (c := d3.regs.rcx) (x := d3.regs.rdx)
        (by rw [hr4]) hz4 hm4 hdf4)
      exact hF rfl i d4 (k4.fr hW.fr)

end NautyVerified.Hybrid.IaAsm
