import Track4.Sp.Fn.RefineSg.NtLTH
import Track4.Sp.Fn.RefineSg.NtLTD

/-!
# `NtTailSeg`, part I: a fragment's end (1088-1099, 1136-1139)

`lt_1088`: from the run's end at `r`: a one-vertex fragment (`r = l`) to 1136, else
`CELLSTART[lab[l]] = l` and `bigpos`/`bigsize` updated, to 1100 (`ltPost`).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

section Post
variable {n : Nat}

theorem lt_post_one (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) :
    ltPost l bp bs (s, l) =
      ({ { s with cellend := s.cellend.set! l l } with
        cellstart := s.cellstart.set! s.lab[l]! n }, bp, bs, l) := by
  simp [ltPost]

theorem lt_post_big (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) (k : Nat)
    (h1 : l < k) (h2 : bs < k - l + 1) :
    ltPost l bp bs (s, k) =
      ({ { s with cellend := s.cellend.set! l k } with
        cellstart := s.cellstart.set! s.lab[l]! l }, some (s.queue.size - 1), k - l + 1, k) := by
  have e : (k - l + 1 == 1) = false := by simp; omega
  simp only [ltPost, e, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, h2]

theorem lt_post_small (l : Nat) (bp : Option Nat) (bs : Nat) (s : RefineSt n) (k : Nat)
    (h1 : l < k) (h2 : ¬ bs < k - l + 1) :
    ltPost l bp bs (s, k) =
      ({ { s with cellend := s.cellend.set! l k } with
        cellstart := s.cellstart.set! s.lab[l]! l }, bp, bs, k) := by
  have e : (k - l + 1 == 1) = false := by simp; omega
  simp only [ltPost, e, Bool.false_eq_true, ↓reduceIte, h2, gt_iff_lt]

end Post

/-- `RepQ` does not see `cellend`. -/
theorem RepQ.ce {P : RP} {V : BV} {s : RefineSt P.n} (h : RepQ P V s) (ce : Array Nat) :
    RepQ P V { s with cellend := ce } :=
  ⟨h.lab, h.ptn, h.nc, h.act, h.starts, h.queue, h.marks, h.ptnSmall⟩

/-- A fragment's end: `TI` with `CELLSTART[lab[l]] = v`, `cellend[l] = r` gives `FE`. -/
theorem TI.fe {t : MachineData} {P : RP} {T : Array Nat} {i first last : Nat}
    {s : RefineSt P.n} {bp : Option Nat} {bs l : Nat} {V : BV} {m m' : MachineData}
    (h : TI t P T i first last s bp bs l V m) (r v : Nat) (hx : s.lab[l]! < P.n)
    (hcs : s.cellstart.size = P.n)
    (hmem : m'.dmem =⋆ Body P { V with w1 := upd V.w1 s.lab[l]! (v : Int) })
    (hab : Absent sparseBit 512 m'.dmem) (hrom : m'.rom = m.rom)
    (hrsp : m'.regs.rsp = m.regs.rsp) (hdf : m'.df = m.df) (h15 : m'.regs.r15 = m.regs.r15)
    (hbx : m'.regs.rbx = m.regs.rbx) (h11 : m'.regs.r11 = m.regs.r11)
    (h13 : m'.regs.r13 = m.regs.r13) (hdi : m'.regs.rdi = m.regs.rdi)
    (h8 : m'.regs.r8 = m.regs.r8) (h12 : m'.regs.r12 = m.regs.r12) (h10 : m'.regs.r10 = m.regs.r10)
    (hbp : m'.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 r) :
    FE t P T i first last { { s with cellend := s.cellend.set! l r } with
        cellstart := s.cellstart.set! s.lab[l]! v } bp bs r
      { V with w1 := upd V.w1 s.lab[l]! (v : Int) } m' where
  tc := TC.mvq h.tc (lt_starts_rep (h.tc.rq.ce (s.cellend.set! l r)) hx hcs) rfl rfl rfl rfl hmem
    hab hrom hrsp hdf h15 hbx h11 h13
  s24 := h.s24
  rdi := by rw [hdi]; exact h.rdi
  r8 := by rw [h8]; exact h.r8
  rbp := hbp
  s48 := h.s48
  s28 := h.s28
  s38 := h.s38
  r12 := by rw [h12]; exact h.r12
  r10 := by rw [h10]; exact h.r10

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 12000000 in
/-- **1088-1099**: the run `[l, r]` ended; a singleton to 1136, else `CELLSTART[lab[l]] = l`,
`bigsize`/`bigpos`, to 1100. -/
theorem lt_1088 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (bp : Option Nat) (bs l r : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hE : RE t P T i first last s bp bs l r V m) (hlr : l ≤ r) (hr : r + 1 ≤ last)
    (hln : last ≤ P.n) (hlab : s.lab[l]! < P.n) (hcs : s.cellstart.size = P.n) (hbs : bs ≤ P.n) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => ∃ V',
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1136 1555) ∧ r = l ∧
          FE t P T i first last s bp bs l V' m'.data ∧
          m'.data.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!)) ∨
        (m'.pc = refineSgProg.toExecutable.addrOf (min 1100 1555) ∧ r ≠ l ∧
          FE t P T i first last (ltPost l bp bs (s, r)).1 (ltPost l bp bs (s, r)).2.1
            (ltPost l bp bs (s, r)).2.2.1 r V' m'.data))
      ⟨m, refineSgProg.toExecutable.addrOf 1088⟩ := by
  have hT := hE.ti
  have hC := hT.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hl1 : l < P.n := by omega
  obtain ⟨Fl, hFl⟩ := lab_load hm hl1
  have elb : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.lab l))) = BitVec.ofNat 32 s.lab[l]! := by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, hC.rq.lab _ hl1, BitVec.ofInt_natCast]
  have hlabn : s.lab[l]! < 2147483648 := by omega
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; rw [hT.r9, pk_ca, lt_mul4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, elb]
  sym =>
  kstep 4
  tactic =>
  refine gen_status _ _ fun sf hsf => ?_
  simp only at hsf ⊢
  have hcnd : sf.zf = decide (r = l) := by
    rw [← hsf]
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
      hE.rbp, hT.rcx]
    rw [cond_z32, lt_eq32 (by omega) (by omega)]
  refine pk_ckpt fun s1 hs1 => ?_
  have hr9 : s1.regs.r9.toBitVec = BitVec.ofNat 64 s.lab[l]! := by
    subst hs1; exact pk_sext hlabn
  have hrdx : s1.regs.rdx.toBitVec = BitVec.ofNat 64 (4 * s.lab[l]!) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sext hlabn]
    exact lt_lea0 (by omega)
  have hrsi : s1.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (r - l + 1) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, pk_sw32,
      Track4.Fn.RefineP.pk_sw3264, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      hE.rbp, hT.rcx, lt_sub32 hlr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    have hz : (BitVec.setWidth 64 (BitVec.ofNat 32 (r - l))).toInt = ((r - l : Nat) : Int) := by
      rw [show BitVec.setWidth 64 (BitVec.ofNat 32 (r - l)) = BitVec.ofNat 64 (r - l) from
        BitVec.eq_of_toNat_eq (by simp; omega), toInt_ofNat64 (by omega)]
    rw [hz, show Int64.toInt 1 = 1 from rfl]
    omega
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = m.dmem ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.r8 = m.regs.r8 ∧ s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbp = m.regs.rbp ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r14 = m.regs.r14 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧ s1.status = sf := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  sym =>
  kstep 1
  tactic =>
  simp only [e16]
  by_cases hc : r = l
  · simp only [hcnd, decide_eq_true hc, ↓reduceIte]
    subst hc
    exact .done _ ⟨V, Or.inl ⟨rfl, rfl,
      ⟨TC.mvq hC hC.rq rfl rfl rfl rfl (by rw [e4]; exact hm) (by rw [e4]; exact hab) e3 e1 e2
        e5 e7 e13 e11, hT.s24, by rw [e14]; exact hT.rdi, by rw [e8]; exact hT.r8,
        by rw [e10]; exact hE.rbp, hT.s48, hT.s28, hT.s38,
        by rw [e6]; exact hT.r12, by rw [e15]; exact hT.r10⟩, hrdx⟩⟩
  · simp only [hcnd, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hlr' : l < r := by omega
    rw [← e4] at hm hab
    have hc1 : s.lab[l]! < P.c1 := Nat.lt_of_lt_of_le hlab hF.c1
    have hca : cellAddr 4 P.p1 s.lab[l]! =
        s1.regs.r11.toBitVec + BitVec.ofNat 64 s.lab[l]! * BitVec.ofInt 64 ((4 : Nat) : Int) := by
      rw [e13, hC.r11, lt_mul4]; rfl
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (w1_load hm hc1).choose_spec ?_
      kaddr; rw [hr9]; first | exact hca | exact hca.symm | (rw [hca])
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    generalize hX : Mem.storeInt _ _ 4 _ = dm1
    have hX' : dm1 = Mem.storeInt s1.dmem (cellAddr 4 P.p1 s.lab[l]!) 4 (l : Int) := by
      rw [← hX]; congr 1
      · kaddr; rw [hr9]; first | exact hca | exact hca.symm | (rw [hca])
      · rw [e9]; exact lt_st32 (by omega) _ hT.rcx
    clear hX
    obtain ⟨hm1, hab1⟩ := bw1_st hm hab hc1 hX'.symm rfl
    have h28 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (V.fr .s28))) = BitVec.ofNat 32 bs := by
      rw [ofInt_ofBytes_toBytes 32 4 rfl]; exact hT.s28
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq (fr_load4 hm1 .s28 rfl).choose_spec ?_
      kaddr; rw [e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    simp only [h28]
    refine gen_status _ _ fun sf2 hsf2 => ?_
    simp only at hsf2 ⊢
    have hcnd2 : ((sf2.sf != sf2.of) || sf2.zf) = decide (r - l + 1 ≤ bs) := by
      rw [← hsf2]
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_sw32, Track4.Fn.RefineP.pk_sw3264, pk_lo32,
        hrsi]
      rw [cond_le32, toInt_ofNat32 (by omega), toInt_ofNat32 (by omega)]
      simp only [Int.ofNat_le]
    refine pk_ckpt fun s2 hs2 => ?_
    have f1 : s2.regs = s1.regs ∧ s2.dmem = dm1 ∧ s2.rom = s1.rom ∧ s2.df = s1.df ∧
        s2.status = sf2 := by
      subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    clear hs2
    obtain ⟨f1, f2, f3, f4, f5⟩ := f1
    rw [← f2] at hm1 hab1
    have hFE := hT.fe r l hlab hcs hm1 hab1 (by rw [f3, e3]) (by rw [f1, e1]) (by rw [f4, e2])
      (by rw [f1, e5]) (by rw [f1, e7]) (by rw [f1, e13]) (by rw [f1, e11]) (by rw [f1, e14])
      (by rw [f1, e8]) (by rw [f1, e6]) (by rw [f1, e15]) (by rw [f1, e10]; exact hE.rbp)
    sym =>
    kstep 1
    tactic =>
    simp only [f5]
    by_cases hc2 : r - l + 1 ≤ bs
    · simp only [hcnd2, decide_eq_true hc2, ↓reduceIte]
      rw [lt_post_small l bp bs s r hlr' (by omega)]
      exact .done _ ⟨_, Or.inr ⟨rfl, hc, hFE⟩⟩
    · simp only [hcnd2, decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      rw [lt_post_big l bp bs s r hlr' (by omega)]
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq (fr_load4 hm1 .s48 rfl).choose_spec ?_
        kaddr; rw [f1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 4 _ = dm2
      obtain ⟨hm2, hab2⟩ := bfr_st4 hm1 hab1 .s48 rfl hX
        (by kaddr; rw [f1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 72) = 72#64 from rfl]; rfl)
      clear hX
      sym =>
      kstep 1
      case h_mem => tactic =>
        refine at_eq (fr_load4 hm2 .s28 rfl).choose_spec ?_
        kaddr; rw [f1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl
      case h_len => exact Int.toBytes_length _ _
      tactic =>
      simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      generalize hX : Mem.storeInt _ _ 4 _ = dm3
      obtain ⟨hm3, hab3⟩ := bfr_st4 hm2 hab2 .s28 rfl hX
        (by kaddr; rw [f1, e1, hrsp, show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from rfl]; rfl)
      clear hX
      obtain ⟨V3, hV3, hm3'⟩ : ∃ V3, V3 = _ ∧ Body P V3 dm3 := ⟨_, rfl, hm3⟩
      have hfr : ∀ g ∈ tcSlots, V3.fr g = V.fr g := by
        intro g hg; simp only [tcSlots, List.mem_cons, List.mem_nil_iff, or_false] at hg
        subst hV3
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      refine .done _ ⟨V3, Or.inr ⟨rfl, hc, ?_⟩⟩
      exact
        { tc := TC.mv hFE.tc (by subst hV3; rfl) hfr hm3' hab3 rfl rfl rfl rfl rfl rfl rfl
          s24 := by subst hV3; lt_fs; exact hFE.s24
          rdi := hFE.rdi
          r8 := hFE.r8
          rbp := hFE.rbp
          s48 := by
            subst hV3; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32]
            show _ = BitVec.ofInt 32 ((s.queue.size - 1 : Nat) : Int)
            rw [pk_ofInt32_nat, f1, e12]; exact hT.r14
          s28 := by
            subst hV3; lt_fs; rw [ofInt32_lo32, BitVec.ofInt_toInt, pk_lo32, f1]; exact hrsi
          s38 := by subst hV3; lt_fs; exact hFE.s38
          r12 := hFE.r12
          r10 := hFE.r10 }

end
end Track4.Sp.Fn.RefineSg
