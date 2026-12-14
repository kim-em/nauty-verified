import Track4.Sp.Fn.TargetcellSg.Alloc3
import Track4.Sp.Fn.TargetcellSg.Alloc4
import Track4.Sp.Fn.TargetcellSg.Alloc5

/-!
# `targetcell_sg`: the four allocations at the process level (indices 53–109)

From `L4096a0` (index 53) to `L409791` (index 109): the spills and the four `DYNALLOC1`s, with the
`free` and `nauty_zalloc` calls through their contracts. Continuation-passing: `K109` is what
follows. The `alloc_error` sites (indices 74, 89, 104 and the fall-through of 291) are not
reached: `nauty_zalloc` returns `p > 0` (`call_zallocS`), so `p71`, `p86`, `p101`, `p288` take
the non-error branch.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TargetcellSg

open Track4.Sparse Track4.NautyState
open Track4.SparseDispatch (TArgsS SgAt SgLoc SgBounds NausparseAt HeapS targetcellSgD NausparseF
  nausparseR MarksAt HitsAt vmark1ValA vmark2ValA)

section
attribute [local instance] chunk052_layout

/-- A chunk-052 segment, lifted to the process. -/
theorem seg52 {Q : MachineState → Prop} {P : Proc → Prop} {s : MachineData} {k : Nat} {os : OS}
    (h : Eventually (step1 chunk052.toExecutable) Q ⟨s, A k⟩)
    (hQ : ∀ m', Q m' → Eventually (Proc.step sparseImage) P ⟨m', os, none⟩) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A k⟩, os, none⟩ :=
  lift (by rw [sparseImage_exe]; exact chunk052_eventually' h) hQ

/-- What follows the allocations: from `L409791` with the four arrays large enough. -/
def K109 {n : Nat} (t : MachineData) (ra : Int64) (G : Hex.SparseGraph n) (sg : BitVec 64)
    (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level : Nat) (hint : Int)
    (M : Nat) (R : Mem 64 → Prop) (vs : Nat → Int) (snSz sn : Int) (os : OS)
    (P : Proc → Prop) : Prop :=
  ∀ b bs s, XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s →
    (n : Int) ≤ b .work1Sz → (n : Int) ≤ b .work2Sz → (n : Int) ≤ b .work3Sz →
    (n : Int) ≤ b .work4Sz → b .snworkSz = snSz → b .snwork = sn →
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 109⟩, os, none⟩

variable {n : Nat} {t : MachineData} {ra : Int64} {G : Hex.SparseGraph n} {sg : BitVec 64}
    {L : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat} {level : Nat} {hint : Int}
    {M : Nat} {R : Mem 64 → Prop} {vs : Nat → Int} {snSz sn : Int} {os : OS}
    {P : Proc → Prop}

/-- Back from a call: the body's state without `edx`. -/
theorem ys_of {Gs0 Gs : Mem 64 → Prop} {bs : List UInt8} {ret : Int64} {d s' : MachineData}
    (hc : CallSt t ra G sg L lab ptn labv ptnv level hint M Gs0 R bs vs ret d)
    (hrsp : s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s'.df = false)
    (hm : s'.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M Gs (HeapS ⋆ R)))
    (e13 : s'.regs.r13 = d.regs.r13) (e12 : s'.regs.r12 = d.regs.r12)
    (ebx : s'.regs.rbx = d.regs.rbx) (ebp : s'.regs.rbp = d.regs.rbp) :
    YS t ra G sg L lab ptn labv ptnv level hint M Gs R bs vs s' :=
  ⟨hrsp, hdf, hc.bsLen, hc.saved, hm, hc.loc, hc.lev, e13 ▸ hc.r13, e12 ▸ hc.r12, ebx ▸ hc.rbx,
    ebp ▸ hc.rbp⟩

/-! ### `work4` -/

theorem ph4z (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn4T b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz) (h3 : (n : Int) ≤ b .work3Sz)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 283⟩, os, none⟩ := by
  refine seg52 (p283 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hlv hn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zallocS os d hal 4 n hc hrdi (by omega)
    fun s' p hrsp hdf hm e13 e12 ebx ebp hrax hp0 hpk hp16 => ?_
  refine seg52 (p288 t ra G sg L lab ptn labv ptnv level hint M R b _ vs s' p
    (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv hrax hp0 hpk hp16) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
  simp only at hpc2; subst hpc2
  exact hk _ _ d2 hx2 (by simp [setF, h1]) (by simp [setF, h2]) (by simp [setF, h3])
    (by simp [setF]) (by simp [setF, hs1]) (by simp [setF, hs2])

theorem ph4 (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz) (h3 : (n : Int) ≤ b .work3Sz)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 105⟩, os, none⟩ := by
  refine seg52 (p105 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hn) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', h4⟩ | ⟨hpc, hx'⟩ | ⟨hpc, hx'⟩) <;> simp only at hpc <;> subst hpc
  · exact hk b bs d hx' h1 h2 h3 h4 hs1 hs2
  · exact ph4z hal hn hlv hk b bs d hx' h1 h2 h3 hs1 hs2
  · refine seg52 (p299 t ra G sg L lab ptn labv ptnv level hint M R b bs vs d hx' hlv) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hc⟩
    simp only at hpc1; subst hpc1
    refine call_free os d1 hal hc fun s' hrsp hdf hm e13 e12 ebx ebp => ?_
    refine seg52 (p303 t ra G sg L lab ptn labv ptnv level hint M _ R _ vs s'
      (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
    simp only at hpc2; subst hpc2
    exact ph4z hal hn hlv hk b _ d2 hx2 h1 h2 h3 hs1 hs2

/-! ### `work3` -/

theorem ph3z (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn3T b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 96⟩, os, none⟩ := by
  refine seg52 (p96 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hlv hn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zallocS os d hal 4 n hc hrdi (by omega)
    fun s' p hrsp hdf hm e13 e12 ebx ebp hrax hp0 hpk hp16 => ?_
  refine seg52 (p101 t ra G sg L lab ptn labv ptnv level hint M R b _ vs s' p
    (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv hrax hp0 hpk) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
  simp only at hpc2; subst hpc2
  exact ph4 hal hn hlv hk _ _ d2 hx2 (by simp [setF, h1]) (by simp [setF, h2]) (by simp [setF])
    (by simp [setF, hs1]) (by simp [setF, hs2])

theorem ph3 (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (h2 : (n : Int) ≤ b .work2Sz)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 90⟩, os, none⟩ := by
  refine seg52 (p90 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hn) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', h3⟩ | ⟨hpc, hx'⟩ | ⟨hpc, hx'⟩) <;> simp only at hpc <;> subst hpc
  · exact ph4 hal hn hlv hk b bs d hx' h1 h2 h3 hs1 hs2
  · exact ph3z hal hn hlv hk b bs d hx' h1 h2 hs1 hs2
  · refine seg52 (p317 t ra G sg L lab ptn labv ptnv level hint M R b bs vs d hx' hlv) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hc⟩
    simp only at hpc1; subst hpc1
    refine call_free os d1 hal hc fun s' hrsp hdf hm e13 e12 ebx ebp => ?_
    refine seg52 (p321 t ra G sg L lab ptn labv ptnv level hint M _ R _ vs s'
      (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
    simp only at hpc2; subst hpc2
    exact ph3z hal hn hlv hk b _ d2 hx2 h1 h2 hs1 hs2

/-! ### `work2` -/

theorem ph2z (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (nausparseR.At b ⋆ Sn2T b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 81⟩, os, none⟩ := by
  refine seg52 (p81 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hlv hn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zallocS os d hal 4 n hc hrdi (by omega)
    fun s' p hrsp hdf hm e13 e12 ebx ebp hrax hp0 hpk hp16 => ?_
  refine seg52 (p86 t ra G sg L lab ptn labv ptnv level hint M R b _ vs s' p
    (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv hrax hp0 hpk) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
  simp only at hpc2; subst hpc2
  exact ph3 hal hn hlv hk _ _ d2 hx2 (by simp [setF, h1]) (by simp [setF])
    (by simp [setF, hs1]) (by simp [setF, hs2])

theorem ph2 (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (SnOpen b) R bs vs s)
    (h1 : (n : Int) ≤ b .work1Sz) (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 75⟩, os, none⟩ := by
  refine seg52 (p75 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hn) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hx', h2⟩ | ⟨hpc, hx'⟩ | ⟨hpc, hx'⟩) <;> simp only at hpc <;> subst hpc
  · exact ph3 hal hn hlv hk b bs d hx' h1 h2 hs1 hs2
  · exact ph2z hal hn hlv hk b bs d hx' h1 hs1 hs2
  · refine seg52 (p311 t ra G sg L lab ptn labv ptnv level hint M R b bs vs d hx' hlv) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hc⟩
    simp only at hpc1; subst hpc1
    refine call_free os d1 hal hc fun s' hrsp hdf hm e13 e12 ebx ebp => ?_
    refine seg52 (p315 t ra G sg L lab ptn labv ptnv level hint M _ R _ vs s'
      (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
    simp only at hpc2; subst hpc2
    exact ph2z hal hn hlv hk b _ d2 hx2 h1 hs1 hs2

/-! ### `work1` -/

theorem ph1z (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hx : XS t ra G sg L lab ptn labv ptnv level hint M (Sn1 b) R bs vs s)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 66⟩, os, none⟩ := by
  refine seg52 (p66 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hx hlv hn) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hc, hrdi⟩
  simp only at hpc; subst hpc
  refine call_zallocS os d hal 4 n hc hrdi (by omega)
    fun s' p hrsp hdf hm e13 e12 ebx ebp hrax hp0 hpk hp16 => ?_
  refine seg52 (p71 t ra G sg L lab ptn labv ptnv level hint M R b _ vs s' p
    (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv hrax hp0 hpk) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
  simp only at hpc2; subst hpc2
  exact ph2 hal hn hlv hk _ _ d2 hx2 (by simp [setF]) (by simp [setF, hs1]) (by simp [setF, hs2])

/-- **The allocations**: from `L4096a0` (index 53) to what follows them (`K109`). -/
theorem ph1 (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hn : n < 2 ^ 30) (hlv : level < 2 ^ 31)
    (hk : K109 t ra G sg L lab ptn labv ptnv level hint M R vs snSz sn os P)
    (b : NausparseF → Int) (bs : List UInt8) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120)
    (hdf : s.df = false) (hbl : bs.length = 72) (hsl : NautyState.SavedOk t vs)
    (hmem : s.dmem =⋆ TFr t.regs.rsp.toBitVec bs vs ra
      (XArgsS t.regs.rsp.toBitVec G sg L lab ptn labv ptnv level hint M (SnOpen b) (HeapS ⋆ R)))
    (hrdi : s.regs.rdi.toBitVec = sg) (hr13 : s.regs.r13.toBitVec = lab)
    (hr12 : s.regs.r12.toBitVec = ptn)
    (hrdx : s.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hs1 : b .snworkSz = snSz) (hs2 : b .snwork = sn) :
    Eventually (Proc.step sparseImage) P ⟨⟨s, A 53⟩, os, none⟩ := by
  refine seg52 (p53 t ra G sg L lab ptn labv ptnv level hint M R b bs vs s hrsp hdf hbl hsl hmem
    hrdi hr13 hr12 hrdx hrbx hn) ?_
  rintro ⟨d, pc⟩ ⟨bs1, (⟨hpc, hx', h1⟩ | ⟨hpc, hx'⟩ | ⟨hpc, hx'⟩)⟩ <;> simp only at hpc <;>
    subst hpc
  · exact ph2 hal hn hlv hk b bs1 d hx' h1 hs1 hs2
  · exact ph1z hal hn hlv hk b bs1 d hx' hs1 hs2
  · refine seg52 (p305 t ra G sg L lab ptn labv ptnv level hint M R b bs1 vs d hx' hlv) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hc⟩
    simp only at hpc1; subst hpc1
    refine call_free os d1 hal hc fun s' hrsp hdf hm e13 e12 ebx ebp => ?_
    refine seg52 (p309 t ra G sg L lab ptn labv ptnv level hint M _ R _ vs s'
      (ys_of hc hrsp hdf hm e13 e12 ebx ebp) hlv) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hx2⟩
    simp only at hpc2; subst hpc2
    exact ph1z hal hn hlv hk b _ d2 hx2 hs1 hs2

end

end Track4.Sp.Fn.TargetcellSg
