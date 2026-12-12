import Track4.Fn.Refine.NontrivLoop

/-!
# The nontrivial pass: one member of the member loop, in the dense program

`L4080c0` for member `i` to the next member or the loop's exit, through at most one of the two
`call memset`s (`memset_cells_dense` via `nt_memset`).
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)

/-- The count window's cells a member with count `c` zeroes (`[c, lo)` or `(hi, c]`). -/
def ntZ (bk : Nat → Int) (c lo hi : Nat) : Nat → Int :=
  fun v => if (c ≤ v ∧ v < lo) ∨ (hi < v ∧ v ≤ c) then 0 else bk v

/-- What one member's step does to the values: `count[i] = c`, the window widened and zeroed,
`bucket[c]++`, the frame but `0x10`, `0x1c`, `0x20`, `0x24` kept and `0x10 = &count[i + 1]`. -/
structure MV (P : RP) (V V' : BV) (c lo hi i : Nat) : Prop where
  lab : V'.lab = V.lab
  ptn : V'.ptn = V.ptn
  nc : V'.nc = V.nc
  aw : V'.aw = V.aw
  ws : V'.ws = V.ws
  wp : V'.wp = V.wp
  cnt : V'.cnt = upd V.cnt i c
  bk : V'.bk = upd (ntZ V.bk c lo hi) c (ntZ V.bk c lo hi c + 1)
  fr : ∀ r, r ≠ .s10 → r ≠ .s1c → r ≠ .s20 → r ≠ .s24 → V'.fr r = V.fr r
  s10 : BitVec.ofInt 64 (V'.fr .s10) = cellAddr 4 P.pcnt (i + 1)

theorem nt_mv_win (P : RP) (V : BV) {c lo hi : Nat} (i : Nat) (h1 : lo ≤ c) (h2 : c ≤ hi) :
    MV P V (ntV6 V P c i) c lo hi i := by
  have hz : ntZ V.bk c lo hi = V.bk := by
    funext v; simp only [ntZ]; rw [if_neg (by omega)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hz]; rfl, ?_, ?_⟩
  · intro r h _ _ _; simp [ntV6, setF, h]
  · simp [ntV6, setF]

theorem nt_mv_lo (P : RP) (V : BV) {c lo hi : Nat} (i : Nat) (h1 : c < lo) (h2 : lo ≤ hi) :
    MV P V (ntV6 { ntVc V c lo hi with bk := ntZero V.bk c (lo - c) } P c i) c lo hi i := by
  have hz : ntZero V.bk c (lo - c) = ntZ V.bk c lo hi := by
    funext v; simp only [ntZ, ntZero]
    by_cases h : c ≤ v ∧ v < c + (lo - c)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [ntV6]; rw [hz], ?_, ?_⟩
  · intro r h h' h'' h'''; simp [ntV6, ntVc, setF, h, h', h'', h''']
  · simp [ntV6, setF]

theorem nt_mv_hi (P : RP) (V : BV) {c lo hi : Nat} (i : Nat) (h1 : lo ≤ hi) (h2 : hi < c) :
    MV P V (ntV6 { V with bk := ntZero V.bk (hi + 1) (c - hi) } P c i) c lo hi i := by
  have hz : ntZero V.bk (hi + 1) (c - hi) = ntZ V.bk c lo hi := by
    funext v; simp only [ntZ, ntZero]
    by_cases h : hi + 1 ≤ v ∧ v < hi + 1 + (c - hi)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [ntV6]; rw [hz], ?_, ?_⟩
  · intro r h _ _ _; simp [ntV6, setF, h]
  · simp [ntV6, setF]

theorem NL.rebase {P : RP} {V : BV} {lo hi i : Nat} {s s1 s2 : MachineData}
    (h : NL P V lo hi i s1 s2) (hr : s1.rom = s.rom) (hd : s1.df = s.df) : NL P V lo hi i s s2 :=
  { h with rom := h.rom.trans hr, df := h.df.trans hd }

/-- Where one member's step ends, in the dense program. -/
def MEnd (P : RP) (V : BV) (c lo hi i e : Nat) (s : MachineData) (st' : MachineState) : Prop :=
  ∃ V', MV P V V' c lo hi i ∧ NL P V' (min lo c) (max hi c) i s st'.data ∧
    ((st'.pc = dA 217 ∧ i < e) ∨ (st'.pc = dA 295 ∧ e ≤ i))

/-- **One member, `L4080c0`**, in the dense program. -/
theorem nt_member (P : RP) (V : BV) (c lo hi i e v : Nat) (s : MachineData)
    (hal : P.r.toNat % 16 = 8) (hdf : s.df = false)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824)
    (hM0 : 0 < P.M) (hMlt : P.M < 33554432)
    (hie : i ≤ e) (hen : e < P.n) (hv : V.lab i = (v : Int)) (hvn : v < P.n)
    (h28 : BitVec.ofInt 64 (V.fr .s28) = BitVec.ofNat 64 (8 * P.M))
    (h30 : BitVec.ofInt 64 (V.fr .s30) = P.g)
    (h08 : BitVec.ofInt 64 (V.fr .s08) = P.pB)
    (h10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt i)
    (h38 : BitVec.ofInt 64 (V.fr .s38) = cellAddr 4 P.pl (e + 1))
    (hr14 : s.regs.r14.toBitVec = cellAddr 4 P.pl i)
    (hr13 : s.regs.r13.toBitVec = P.pS)
    (hr15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1))
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 lo)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 hi)
    (hlh : lo ≤ hi) (hhi : hi ≤ P.n)
    (hcnt : ntSum (fun u => P.gw (P.M * v + u)) V.ws P.M = c) (hcn : c ≤ P.n)
    (hb : lo ≤ c → c ≤ hi → ∃ b : Nat, V.bk c = b ∧ b + 1 < 2 ^ 31) :
    Eventually (step1 denseProg.toExecutable) (MEnd P V c lo hi i e s) ⟨s, dA 217⟩ := by
  refine eventually_trans _ _ _ _ (xfer (MPost P V c lo hi i e s) 217 (by omega) s
    fun {_} => nt_seg217 P V c lo hi i e v s hm habs hrsp hnlt hM0 hMlt hie hen hv hvn h28 h30 h08
      h10 h38 hr14 hr13 hr15 hr12 hrcx (by omega) hhi hcnt hcn hb) ?_
  rintro ⟨d1, pc1⟩ (⟨hpc, hi, hlc, hch, hnl⟩ | ⟨hpc, hi, hlc, hch, hnl⟩ |
    ⟨hpc, hcl, s0, hcr, hB⟩ | ⟨hpc, hlc, hhc, s0, hcr, hbp, hB⟩)
  · obtain rfl : pc1 = dA 217 := hpc
    rw [← Nat.min_eq_left hlc, ← Nat.max_eq_left hch] at hnl
    exact .done _ ⟨_, nt_mv_win P V i hlc hch, hnl, Or.inl ⟨rfl, hi⟩⟩
  · obtain rfl : pc1 = dA 295 := hpc
    rw [← Nat.min_eq_left hlc, ← Nat.max_eq_left hch] at hnl
    exact .done _ ⟨_, nt_mv_win P V i hlc hch, hnl, Or.inr ⟨rfl, hi⟩⟩
  · -- the first `memset`
    obtain rfl : pc1 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := hpc.trans nt_call263
    refine eventually_trans _ _ _ _ (nt_memset P (ntVc V c lo hi) c (lo - c) (dA 264) d1
      (by omega) hB.rsp hal (by rw [hB.df, hcr.df, hdf]) hB.abs hB.mem hB.rdi hB.rsi hB.rdx
      (by omega)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrom2, habs2, hsv, hm2⟩
    obtain rfl : pc2 = dA 264 := hpc2
    have hrg : ∀ r : Reg64, r ∉ [Reg64.rax, .rdx, .rsi, .rdi, .rsp, .rbp, .r9, .r11] →
        d1.regs.get64 r = s0.regs.get64 r := hB.regs
    refine eventually_trans _ _ _ _ (xfer (RPost P _ c hi i e d2) 264 (by omega) d2
      fun {_} => nt_seg264 P V c lo hi i e d2 hm2 habs2 hrsp2 hnlt hcl hlh hhi hie hen h10 h38
        (by rw [hsv.1]; rw [show d1.regs.rbx.toBitVec = s0.regs.rbx.toBitVec from hrg .rbx (by simp)]; exact hcr.rbx)
        (by rw [hsv.2.2.1]; rw [show d1.regs.r12.toBitVec = s0.regs.r12.toBitVec from hrg .r12 (by simp)]; exact hcr.r12)
        (by rw [hsv.2.1]; exact hB.rbp)
        (by rw [hsv.2.2.2.2.1]; rw [show d1.regs.r14.toBitVec = s0.regs.r14.toBitVec from hrg .r14 (by simp)]; exact hcr.r14)
        (by rw [hsv.2.2.2.1]; rw [show d1.regs.r13.toBitVec = s0.regs.r13.toBitVec from hrg .r13 (by simp)]; exact hcr.r13)
        (by rw [hsv.2.2.2.2.2]; rw [show d1.regs.r15.toBitVec = s0.regs.r15.toBitVec from hrg .r15 (by simp)]; exact hcr.r15)) ?_
    have hro : d2.rom = s.rom := by rw [hrom2, hB.rom, hcr.rom]
    have hdo : d2.df = s.df := by rw [hdf2, hdf]
    rintro ⟨d3, pc3⟩ (⟨hpc3, hi, hnl⟩ | ⟨hpc3, hi, hnl⟩)
    · obtain rfl : pc3 = dA 217 := hpc3
      exact .done _ ⟨_, nt_mv_lo P V i hcl hlh,
        by rw [Nat.min_eq_right (Nat.le_of_lt hcl), Nat.max_eq_left (by omega)]; exact hnl.rebase hro hdo, Or.inl ⟨rfl, hi⟩⟩
    · obtain rfl : pc3 = dA 295 := hpc3
      exact .done _ ⟨_, nt_mv_lo P V i hcl hlh,
        by rw [Nat.min_eq_right (Nat.le_of_lt hcl), Nat.max_eq_left (by omega)]; exact hnl.rebase hro hdo, Or.inr ⟨rfl, hi⟩⟩
  · -- the second `memset`
    obtain rfl : pc1 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := hpc.trans nt_call284
    refine eventually_trans _ _ _ _ (nt_memset P V (hi + 1) (c - hi) (dA 285) d1
      (by omega) hB.rsp hal (by rw [hB.df, hcr.df, hdf]) hB.abs hB.mem hB.rdi hB.rsi hB.rdx
      (by omega)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hrsp2, hdf2, hrom2, habs2, hsv, hm2⟩
    obtain rfl : pc2 = dA 285 := hpc2
    have hrg : ∀ r : Reg64, r ∉ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rsp] →
        d1.regs.get64 r = s0.regs.get64 r := hB.regs
    refine eventually_trans _ _ _ _ (xfer (RPost P _ lo c i e d2) 285 (by omega) d2
      fun {_} => nt_seg285 P V c lo hi i e d2 hm2 habs2 hrsp2 hnlt hhc hcn hie hen h10 h38
        (by rw [hsv.1]; rw [show d1.regs.rbx.toBitVec = s0.regs.rbx.toBitVec from hrg .rbx (by simp)]; exact hcr.rbx)
        (by rw [hsv.2.2.1]; rw [show d1.regs.r12.toBitVec = s0.regs.r12.toBitVec from hrg .r12 (by simp)]; exact hcr.r12)
        (by rw [hsv.2.1]; rw [show d1.regs.rbp.toBitVec = s0.regs.rbp.toBitVec from hrg .rbp (by simp)]; exact hbp)
        (by rw [hsv.2.2.2.2.1]; rw [show d1.regs.r14.toBitVec = s0.regs.r14.toBitVec from hrg .r14 (by simp)]; exact hcr.r14)
        (by rw [hsv.2.2.2.1]; rw [show d1.regs.r13.toBitVec = s0.regs.r13.toBitVec from hrg .r13 (by simp)]; exact hcr.r13)
        (by rw [hsv.2.2.2.2.2]; rw [show d1.regs.r15.toBitVec = s0.regs.r15.toBitVec from hrg .r15 (by simp)]; exact hcr.r15)) ?_
    have hro : d2.rom = s.rom := by rw [hrom2, hB.rom, hcr.rom]
    have hdo : d2.df = s.df := by rw [hdf2, hdf]
    rintro ⟨d3, pc3⟩ (⟨hpc3, hi, hnl⟩ | ⟨hpc3, hi, hnl⟩)
    · obtain rfl : pc3 = dA 217 := hpc3
      exact .done _ ⟨_, nt_mv_hi P V i hlh hhc,
        by rw [Nat.min_eq_left hlc, Nat.max_eq_right (Nat.le_of_lt hhc)]; exact hnl.rebase hro hdo, Or.inl ⟨rfl, hi⟩⟩
    · obtain rfl : pc3 = dA 295 := hpc3
      exact .done _ ⟨_, nt_mv_hi P V i hlh hhc,
        by rw [Nat.min_eq_left hlc, Nat.max_eq_right (Nat.le_of_lt hhc)]; exact hnl.rebase hro hdo, Or.inr ⟨rfl, hi⟩⟩

end Track4.Fn.RefineP
