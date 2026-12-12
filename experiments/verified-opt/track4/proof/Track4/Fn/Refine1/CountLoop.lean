import Track4.Fn.Refine1.Count
import Track4.Fn.Refine1.HeadBase

/-!
# The count phase's member loop, and `nt_count'`

From the loop head `L408aec` (index 185) at member `i`: the count `c` of `lab[i]` (`head_spec`),
the window `[bmin, bmax]` of `bucket` widened below (`low_dense`, `memset` at index 203) or above
(`hi_dense`, `memset` at index 178), `bucket[c]++` and `count[i] = c` (`mid_spec`, `blk179`), and
the next member or the end of the cell (`tail211`, `tail181`). `loop_dense` is the loop by
induction on `cell2 + 1 - i`; `nt_count'` is the whole phase from `NtCellIn` (index 134) to
`NtCounted` (index 220), with `memset` through its contract.
-/

set_option maxRecDepth 100000

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt pmin pmax pmult pmin_zero pmax_zero pmult_zero pmin_succ
  pmax_succ pmult_succ pmin_last pmax_last pmult_last pmult_out pmin_le le_pmax pmin_le_pmax pmax_le)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Count
open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

/-- Index 195: the count `c` of `lab[i]` below the window (`c < bmin`). -/
structure P195 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  base : Base E s
  mem : s.dmem =⋆ W E b st w cnt bk
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl i
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt i
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (CS E ws st cell1 cell2)[i - cell1]!
  c8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (CS E ws st cell1 cell2)[i - cell1]!
  rbx : s.regs.rbx.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1 - 1))
  r13 : s.regs.r13.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmin (CS E ws st cell1 cell2) (i - cell1 - 1))
  lt : (CS E ws st cell1 cell2)[i - cell1]! < pmin (CS E ws st cell1 cell2) (i - cell1 - 1)
  cnts : ∀ o < i - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, pmin (CS E ws st cell1 cell2) (i - cell1 - 1) ≤ v →
    v ≤ pmax (CS E ws st cell1 cell2) (i - cell1 - 1) →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1 - 1) v : Int)

theorem low_e1 {bmin c : Nat} (hlt : c < bmin) (hb : bmin < 2 ^ 31) :
    BitVec.ofNat 64 bmin - BitVec.setWidth 64 (BitVec.ofNat 32 (bmin - 1 - c)) =
      BitVec.ofNat 64 (c + 1) := by
  have : BitVec.setWidth 64 (BitVec.ofNat 32 (bmin - 1 - c)) = BitVec.ofNat 64 (bmin - 1 - c) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [this]; bv_omega
theorem low_e2 {c : Nat} (hb : c < 2 ^ 31) :
    BitVec.ofNat 64 (c + 1) * BitVec.ofInt 64 ((4 : Nat) : Int) + -4#64 =
      BitVec.ofNat 64 (4 * c) := by
  rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  bv_omega
theorem low_rdx {k : Nat} (h : k < 2 ^ 31) :
    (0#64 + BitVec.setWidth 64 (BitVec.ofNat 32 k) * BitVec.ofInt 64 ((4 : Nat) : Int) + 4#64).toNat =
      4 * (k + 1) := by
  have : BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [this, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  bv_omega

theorem low_rdi (r : BitVec 64) {bmin c : Nat} (hlt : c < bmin) (hb : bmin < 2 ^ 31) :
    r + (BitVec.ofNat 64 bmin - BitVec.setWidth 64 (BitVec.ofNat 32 (bmin - 1 - c))) *
      BitVec.ofInt 64 ((4 : Nat) : Int) + -4#64 = cellAddr 4 r c := by
  rw [low_e1 hlt hb, BitVec.add_assoc, low_e2 (by omega), cellAddr]

/-- The registers a `call` keeps (all but `rsp`) that the count phase reads. -/
structure RegsK (s d : MachineData) : Prop where
  rbx : d.regs.rbx = s.regs.rbx
  rbp : d.regs.rbp = s.regs.rbp
  r12 : d.regs.r12 = s.regs.r12
  r13 : d.regs.r13 = s.regs.r13
  r14 : d.regs.r14 = s.regs.r14
  r15 : d.regs.r15 = s.regs.r15
  rdi : d.regs.rdi = s.regs.rdi
  rsi : d.regs.rsi = s.regs.rsi
  rdx : d.regs.rdx = s.regs.rdx

/-- Index 220 before `NtCounted`'s packaging: the last member counted. -/
structure FinAt {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 : Nat)
    (s : MachineData) : Prop where
  ex : ∃ w b cnt bk, Fix E ws st cell1 cell2 w b ∧ Base E s ∧ (s.dmem =⋆ W E b st w cnt bk) ∧
    s.regs.r14.toBitVec = E.bkp ∧
    (∀ o < cell2 + 1 - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)) ∧
    (∀ v, pmin (CS E ws st cell1 cell2) (cell2 - cell1) ≤ v →
      v ≤ pmax (CS E ws st cell1 cell2) (cell2 - cell1) →
      bk v = (pmult (CS E ws st cell1 cell2) (cell2 - cell1) v : Int)) ∧
    s.regs.rcx.toBitVec = BitVec.ofNat 64 (pmin (CS E ws st cell1 cell2) (cell2 - cell1)) ∧
    s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (cell2 - cell1)) ∧
    s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 cell2

theorem lea_m1 (r : BitVec 64) {bmin : Nat} (h : r.setWidth 32 = BitVec.ofNat 32 bmin)
    (hb : 1 ≤ bmin) (hb' : bmin < 2 ^ 31) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (r + -1#64))).setWidth 32 =
      BitVec.ofNat 32 (bmin - 1) := by
  bv_omega

theorem s195' [WellFormedLayout refine1Prog] (s : MachineData) {bmin : Nat}
    (h : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 bmin)
    (hb : 1 ≤ bmin) (hb' : bmin < 2 ^ 31) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 196 ∧
        ∃ v : UInt64, st'.data = { s with regs := { s.regs with rax := v } } ∧
          v.toBitVec.setWidth 32 = BitVec.ofNat 32 (bmin - 1))
      ⟨s, refine1Prog.toExecutable.addrOf 195⟩ := by
  sym =>
  kstep 1
  tactic =>
  rsimp []
  exact .done _ ⟨rfl, _, rfl, lea_m1 _ h hb hb'⟩

theorem hi_rdi (r rb : BitVec 64) {bmax : Nat} (h : rb.setWidth 32 = BitVec.ofNat 32 bmax)
    (hb : bmax + 1 < 2 ^ 31) :
    r + BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (rb + BitVec.ofInt 64 (Int64.toInt 1))))) * BitVec.ofInt 64 ((4 : Nat) : Int) =
      cellAddr 4 r (bmax + 1) := by
  rw [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by decide, setWidth_setWidth32]
  have e : BitVec.setWidth 32 (rb + 1#64) = BitVec.ofNat 32 (bmax + 1) := by bv_omega
  rw [e, signExtend_ofNat32' hb, BitVec.ofInt_natCast, cellAddr]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : bmax + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64)]
  rw [Nat.mul_comm]
theorem hi_rdx {c bmax : Nat} (hlt : bmax < c) (hc : c < 2 ^ 31) :
    (0#64 + BitVec.setWidth 64 (BitVec.ofNat 32 (c - 1 - bmax)) * BitVec.ofInt 64 ((4 : Nat) : Int) + 4#64).toNat =
      4 * (c - bmax) := by
  have : BitVec.setWidth 64 (BitVec.ofNat 32 (c - 1 - bmax)) = BitVec.ofNat 64 (c - 1 - bmax) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [this, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
  bv_omega

section Blocks
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 4000000 in
/-- The loop head (index 185): the count `c` of `lab[i]`; `c ≥ bmin` goes to index 204, `c < bmin`
calls `memset(&bucket[c], 0, 4 (bmin - c))` (index 203). -/
theorem head_spec {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n)
    (cell1 cell2 i : Nat) (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int)
    (s : MachineData) (hok : E.Ok) (h : LoopI E ws st cell1 cell2 i w b cnt bk s) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => (st'.pc = refine1Prog.toExecutable.addrOf 204 ∧
          ∃ b', A204 E ws st cell1 cell2 i w b' cnt bk st'.data) ∨
        (st'.pc = refine1Prog.toExecutable.addrOf 195 ∧
          ∃ b', P195 E ws st cell1 cell2 i w b' cnt bk st'.data))
      ⟨s, refine1Prog.toExecutable.addrOf 185⟩ := by
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hrbx, hr13, hcnts, hbks⟩ := h
  have hin : i < n := by have := hf.cell.c2n; omega
  have hlabOk : ∀ j < n, st.lab[j]! < n := fun j hj =>
    hf.cell.inv.ok.labOk j (by rw [hf.cell.inv.ok.labSize]; exact hj)
  have hv0 := hlabOk i hin
  have hv31 : st.lab[i]! < 2 ^ 31 := by have := hok.n64; omega
  obtain ⟨Fl, hl⟩ := lab_ld hmem hin
  obtain ⟨Fg, hg⟩ := g_ld hmem hv0
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hl (by kaddr; rw [hr15])
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .g) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .ws0) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hg ?_
    kaddr
    simp only [ofInt32_bytes, arrInt, BitVec.ofInt_natCast, signExtend_ofNat32' hv31, FrameF.width,
      ofInt64_bytes, hf.slots.g]
    rw [cellAddr]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  clear hl hg Fl Fg
  rename_i _ _ vand _
  have hvand : vand = BitVec.ofInt 64 (b .ws0) &&& E.gw st.lab[i]! := by
    vsimp [hf.slots.g]
  clear_value vand; subst hvand
  have hpop := count_val E hok hf.ws0 hv0
  simp only [ofInt32_bytes, arrInt, BitVec.ofInt_natCast, signExtend_ofNat32' hv31]
  clear_lets
  sym =>
  kstep 2
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .c8) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i vp _
  have hvp : vp = BitVec.ofNat 64 (ws.cardInter E.ctx.g[st.lab[i]!]!) := by
    vsimp [hpop]
  clear_value vp; subst hvp
  have hce : (CS E ws st cell1 cell2)[i - cell1]! = ws.cardInter E.ctx.g[st.lab[i]!]! := by
    rw [countsOf_get _ _ _ (by omega), Nat.add_sub_cancel' (by omega)]
  generalize hc : ws.cardInter E.ctx.g[st.lab[i]!]! = c at *
  clear hpop
  have hcn : c ≤ n := hc ▸ cardInter_le _ _
  have hc31 : c < 2 ^ 31 := by have := hok.n64; omega
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := slot_st hd1 hmem .c8 rfl (by saddr)
  have habs1 := abs_st hd1 habs (frame_load hmem .c8) (Int.toBytes_length _ _) (by saddr)
  clear hd1 hmem habs
  rw [toInt_c hc31] at hm1
  clear_lets
  have hwin := win_le E ws st cell1 cell2 (i - cell1 - 1) (by omega)
  generalize hbm : pmin (CS E ws st cell1 cell2) (i - cell1 - 1) = bmin at *
  generalize hbM : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) = bmax at *
  have hb31 : bmin < 2 ^ 31 := by have := hok.n64; omega
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 c - BitVec.ofNat 32 bmin := by
    vsimp [o32, hr13, sw32_ofNat]
  clear_value vc; subst hvc
  simp only [u32 hr13]
  simp only [o32]
  simp only [cond_ge32]
  simp only [toInt_ofNat32 hc31, toInt_ofNat32 hb31]
  by_cases hcb : bmin ≤ c
  · simp only [show (bmin : Int) ≤ c by omega, decide_true, ↓reduceIte]
    clear_lets
    refine .done _ ?_
    simp only
    refine .inl ⟨trivial, _, ⟨hf.c8 _, ⟨hrsp, hdf, hrom, habs1⟩, hm1, hr14, hlo, hhi, hr15, hr12,
      ?_, ?_, ?_, ?_, hcnts, ?_⟩⟩
    · simp only [hce]
    · simp only [hce, setF_self, BitVec.ofInt_natCast]
    · rw [hbM]; exact hrbx
    · rw [hbm, hce, Nat.min_eq_left hcb]; exact hr13
    · intro v h1 h2
      rw [hbm, hce, Nat.min_eq_left hcb] at h1
      rw [hbM] at h2
      exact hbks v h1 h2
  · simp only [show ¬ (bmin : Int) ≤ c by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    clear_lets
    refine .done _ ?_
    simp only
    refine .inr ⟨trivial, _, ⟨hf.c8 _, ⟨hrsp, hdf, hrom, habs1⟩, hm1, hr14, hlo, hhi, hr15, hr12,
      ?_, ?_, ?_, ?_, ?_, hcnts, ?_⟩⟩
    · simp only [hce]
    · simp only [hce, setF_self, BitVec.ofInt_natCast]
    · rw [hbM]; exact hrbx
    · rw [hbm]; exact hr13
    · rw [hbm, hce]; omega
    · intro v h1 h2
      rw [hbm] at h1
      rw [hbM] at h2
      exact hbks v h1 h2

set_option maxHeartbeats 4000000 in
theorem s195 (s : MachineData) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 196 ∧
        st'.data = { s with regs := { s.regs with
          rax := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r13.toBitVec + -1#64))⟩ } })
      ⟨s, refine1Prog.toExecutable.addrOf 195⟩ := by
  sym =>
  kstep 1
  tactic =>
  rsimp []
  exact .done _ ⟨rfl, rfl⟩

/-- What indices 196 to 202 leave. -/
def Q196 (s : MachineData) (c : Nat) (bmin : Nat) (d : MachineData) : Prop :=
  d.dmem = s.dmem ∧
        d.regs.rsp = s.regs.rsp ∧ d.df = s.df ∧ d.rom = s.rom ∧
        d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧
        d.regs.r12 = s.regs.r12 ∧ d.regs.r14 = s.regs.r14 ∧
        d.regs.r15 = s.regs.r15 ∧
        d.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 c ∧
        d.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧
        d.regs.rdx.toBitVec.toNat = 4 * (bmin - c) ∧
        d.regs.rdi.toBitVec = cellAddr 4 s.regs.r14.toBitVec c

/-- What a `call` leaves, before the callee. -/
def QCall {n : Nat} (E : Env n) (s : MachineData) (ra : Int64) (d : MachineData) : Prop :=
  d.regs.rsp.toBitVec = E.a - 8#64 ∧ d.dmem = s.dmem.storeInt (E.a - 8#64) 8 ra.toBitVec.toInt ∧
  d.df = s.df ∧ d.rom = s.rom ∧ RegsK s d

set_option maxHeartbeats 4000000 in
theorem s196 (s : MachineData) (bmin c : Nat) (hlt : c < bmin) (hb : bmin < 2 ^ 31)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 bmin)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (bmin - 1))
    (hbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 203 ∧ Q196 s c bmin st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 196⟩ := by
  sym =>
  kstep 7
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64, BitVec.ofInt_toInt, d4, dm4,
      ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero]
  all_goals clear_lets
  · rw [setWidth_setWidth32, ofNat32_toNat, hbp, sw32_ofNat]
  · rw [BitVec.xor_self]; rfl
  · rw [hax]; (try rw [← UInt64.toNat_toBitVec]); rw [hbp, sw32_ofNat, ofNat32_sub (by omega) (by omega)]
    rw [low_rdx (by omega)]; omega
  · rw [ofNat32_toNat, hr13, signExtend_ofNat32' hb, hax, hbp, sw32_ofNat,
      ofNat32_sub (by omega) (by omega)]
    exact low_rdi _ hlt hb

set_option maxHeartbeats 4000000 in
theorem call203 {n : Nat} (E : Env n) {X : Mem 64 → Prop} (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hmem : s.dmem =⋆ W E b st w cnt bk) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 204 + -29232 ∧
        QCall E s (refine1Prog.toExecutable.addrOf 204) st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 203⟩ := by
  have hsp : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ WB E b st w cnt (CellsAt 4 E.bkp bk E.bkN) X := by
    rw [W_eq, hR] at hmem
    unfold WB BodyS Scr at *
    ecancel
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega
  clear_value r; subst hr
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp.toBitVec = E.a - 8#64 ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.dmem = Mem.storeInt s.dmem (E.a - 8#64) 8
        (refine1Prog.toExecutable.addrOf 204).toBitVec.toInt ∧ RegsK s s' := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, e.1, e.2.2.2.1, e.2.1, e.2.2.1, e.2.2.2.2⟩

/-- After the member `i`'s count (`k = i - cell1` counted, `bucket` and `count` updated). -/
structure Done1 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  base : Base E s
  mem : s.dmem =⋆ W E b st w cnt bk
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl (i + 1)
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt (i + 1)
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 (pmin (CS E ws st cell1 cell2) (i - cell1))
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (CS E ws st cell1 cell2)[i - cell1]!
  cnts : ∀ o < i + 1 - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, pmin (CS E ws st cell1 cell2) (i - cell1) ≤ v →
    v ≤ pmax (CS E ws st cell1 cell2) (i - cell1) →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1) v : Int)

set_option maxHeartbeats 4000000 in
/-- Indices 204 to 211: `c ≤ bmax`: `bucket[c]++`, `count[i] = c`; or `c > bmax` to index 168. -/
theorem mid_spec {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : A204 E ws st cell1 cell2 i w b cnt bk s) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => (st'.pc = refine1Prog.toExecutable.addrOf 168 ∧
          (∃ sf, st'.data = { s with status := sf }) ∧
          pmax (CS E ws st cell1 cell2) (i - cell1 - 1) < (CS E ws st cell1 cell2)[i - cell1]!) ∨
        (st'.pc = refine1Prog.toExecutable.addrOf 211 ∧ ∃ cnt' bk',
          Done1 E ws st cell1 cell2 i w b cnt' bk' st'.data ∧
          st'.data.regs.rbx.toBitVec.setWidth 32 =
            BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1))))
      ⟨s, refine1Prog.toExecutable.addrOf 204⟩ := by
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hrbp, hc8, hrbx, hr13,
    hcnts, hbks⟩ := h
  have hlen : i - cell1 < (CS E ws st cell1 cell2).length := by
    rw [countsOf_length]; have := hf.cell.c12; omega
  have hwin := win_le E ws st cell1 cell2 (i - cell1 - 1) (by have := hf.cell.c12; omega)
  have hbkN : n + 2 ≤ E.bkN := by
    have := hok.bcap; show n + 2 ≤ (E.nb .bucketSz).toNat; omega
  have hcn : (CS E ws st cell1 cell2)[i - cell1]! ≤ n := countsOf_le _ _ _ _ _ _
  have hps := pmin_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  have hPs := pmax_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  have hms := pmult_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  rw [show i - cell1 - 1 + 1 = i - cell1 by omega] at hps hPs hms
  generalize hbm : pmin (CS E ws st cell1 cell2) (i - cell1 - 1) = bmin at *
  generalize hbM : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) = bmax at *
  generalize hcc : (CS E ws st cell1 cell2)[i - cell1]! = c at *
  have hb31 : bmax < 2 ^ 31 := by have := hok.n64; omega
  have hc31 : c < 2 ^ 31 := by have := hok.n64; omega
  sym =>
  kstep 2
  tactic =>
  rename_i vc _
  have hvc : vc = BitVec.ofNat 32 c - BitVec.ofNat 32 bmax := by
    vsimp [hrbp, sw32_ofNat, hrbx]
  clear_value vc; subst hvc
  have hcond := cond_g32 (BitVec.ofNat 32 c) (BitVec.ofNat 32 bmax)
  try simp only [u32of64 hrbp, u32 hrbx]
  simp only [hcond]
  rw [toInt_ofNat32 hc31, toInt_ofNat32 hb31]
  clear hcond
  by_cases hgt : bmax < c
  · simp only [show (bmax : Int) < c by omega, decide_true, ↓reduceIte]
    exact .done _ (.inl ⟨rfl, ⟨_, rfl⟩, hgt⟩)
  simp only [show ¬ (bmax : Int) < c by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  clear_lets
  obtain ⟨Fb, hbk⟩ := bk_ld hmem (i := c) (Nat.lt_of_lt_of_le (by omega : c < n + 2) hbkN)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hbk (by kaddr; rw [hr14, hrbp, sib_nat])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic => exact sep_at_eq hbk (by kaddr; rw [hr14, hrbp, sib_nat])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := bk_st hd1 hmem rfl (by kaddr; rw [hr14, hrbp, sib_nat])
    (Nat.lt_of_lt_of_le (by omega : c < n + 2) hbkN)
  have habs1 := abs_st hd1 habs hbk (Int.toBytes_length _ _) (by kaddr; rw [hr14, hrbp, sib_nat])
  clear hd1 hbk Fb
  refine ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = s.regs ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = dm1 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨er, edf, erom, edm⟩ := e1
  rw [← edm] at hm1 habs1
  clear edm
  clear_lets
  sym =>
  kstep 2
  tactic =>
  rename_i v15 _ v12 _
  have hv15 : v15 = cellAddr 4 E.pl (i + 1) := by
    vsimp [er, hr15, d4, cellAddr]; bv_omega
  have hv12 : v12 = cellAddr 4 E.pcnt (i + 1) := by
    vsimp [er, hr12, d4, cellAddr]; bv_omega
  clear_value v15 v12; subst hv15 hv12
  clear_lets
  have hin : i < n := by have := hf.cell.c2n; omega
  obtain ⟨Fc, hcl⟩ := cnt_ld hm1 hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hcl ?_
    kaddr
    rw [dm4, cellAddr, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt s1.dmem _ 4 _ = dm2
  have hm2 := cnt_st hd2 hm1 rfl (by kaddr; rw [dm4, cellAddr, cellAddr]; bv_omega) hin
  have habs2 := abs_st hd2 habs1 hcl (Int.toBytes_length _ _)
    (by kaddr; rw [dm4, cellAddr, cellAddr]; bv_omega)
  clear hd2 hcl Fc
  clear_lets
  refine ckpt fun s2 hs2 => ?_
  have e2 : s2.regs.rsp = s.regs.rsp ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = dm2 ∧
      s2.regs.rbx = s.regs.rbx ∧ s2.regs.rbp = s.regs.rbp ∧ s2.regs.r13 = s.regs.r13 ∧
      s2.regs.r14 = s.regs.r14 ∧ s2.regs.r15.toBitVec = cellAddr 4 E.pl (i + 1) ∧
      s2.regs.r12.toBitVec = cellAddr 4 E.pcnt (i + 1) := by
    subst hs2
    exact ⟨by rw [er], edf, erom, rfl, by rw [er], by rw [er], by rw [er], by rw [er], rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := e2
  rw [← f4] at hm2 habs2
  have hmult : pmult (CS E ws st cell1 cell2) (i - cell1 - 1) c + 1 < 2 ^ 31 := by
    have := NautyVerified.Spec.pmult_le (cs := CS E ws st cell1 cell2) (i - cell1 - 1) c
    have := hok.n64; have := hf.cell.c2n; omega
  have hbkc := hbks c (by omega) (by omega)
  refine .done _ (.inr ⟨by first | trivial | rfl, _, _, ⟨hf, ⟨by rw [f1]; exact hrsp, by rw [f2]; exact hdf,
    by rw [f3]; exact hrom, habs2⟩, hm2, by rw [f8]; exact hr14, hlo, hhi, f9, f10, ?_, ?_, ?_, ?_⟩, ?_⟩)
  · rw [f7, hps]; exact hr13
  · rw [f6, hcc]; exact hrbp
  · intro o ho
    simp only [upd]
    split
    · rename_i heq
      rw [show o = i - cell1 by omega, hcc]
      simp only [er, u32of64 hrbp, ofNat32_toNat, hrbp, sw32_ofNat]
      exact toInt_ofNat32 hc31
    · exact hcnts o (by omega)
  · intro v h1 h2
    rw [hps] at h1
    rw [hPs, Nat.max_eq_left (by omega)] at h2
    rw [hms v]
    simp only [upd]
    split
    · rename_i hvc
      subst hvc
      rw [if_pos rfl, ofInt32_bytes, hbkc, BitVec.ofInt_natCast, one_add_ofNat32,
        toInt_ofNat32 hmult]
    · rename_i hvc
      rw [if_neg (by omega), Nat.add_zero]
      exact hbks v h1 h2
  · rw [f5, hPs, Nat.max_eq_left (by omega)]; exact hrbx

set_option maxHeartbeats 4000000 in
/-- Index 211, member `i` counted, `ebx = bmax`: the next member (index 185) or the end of the cell
(index 220). -/
theorem tail211 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : Done1 E ws st cell1 cell2 i w b cnt bk s)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 =
      BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1))) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => (i < cell2 ∧ st'.pc = refine1Prog.toExecutable.addrOf 185 ∧
          LoopAt E ws st cell1 cell2 (i + 1) st'.data) ∨
        (i = cell2 ∧ st'.pc = refine1Prog.toExecutable.addrOf 220 ∧
          FinAt E ws st cell1 cell2 st'.data))
      ⟨s, refine1Prog.toExecutable.addrOf 211⟩ := by
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hr13, hrbp, hcnts,
    hbks⟩ := h
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .endp) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  sym =>
  kstep 1
  tactic =>
  have hin : i < n := by have := hf.cell.c2n; omega
  have h2n := hf.cell.c2n
  have hn := hok.n64
  simp only [FrameF.width, ofInt64_bytes, hf.endp, hr15, cond_z64]
  by_cases hic : i = cell2
  · subst hic
    simp only [decide_true, ↓reduceIte]
    sym =>
    kstep 3
    case h_mem => tactic => exact sep_at_eq (frame_load hmem .sv13) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    tactic =>
    have hw := win_le E ws st cell1 i (i - cell1) (by omega)
    have hp31 : pmin (CS E ws st cell1 i) (i - cell1) < 2 ^ 31 := by omega
    exact .done _ (.inr ⟨trivial, rfl, ⟨w, b, cnt, bk, hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14,
      hcnts, hbks, by simp only [ofNat32_toNat, hr13, signExtend_ofNat32' hp31],
      by simp only [setWidth_setWidth32, ofNat32_toNat, hrbx],
      by simp only [setWidth_setWidth32, FrameF.width, ofInt32_bytes, hf.sv13]⟩⟩)
  · have hne : cellAddr 4 E.pl (cell2 + 1) ≠ cellAddr 4 E.pl (i + 1) := by
      intro he
      apply hic
      have := congrArg BitVec.toNat he
      simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    clear_lets
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq (frame_load hmem .c8) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
    have hm1 := slot_st hd1 hmem .c8 rfl (by saddr)
    have habs1 := abs_st hd1 habs (frame_load hmem .c8) (Int.toBytes_length _ _) (by saddr)
    clear hd1
    clear_lets
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at_eq (frame_load hm1 .c8) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have e1 : i - cell1 = i + 1 - cell1 - 1 := by omega
    exact .done _ (.inl ⟨by omega, rfl, w, _, cnt, bk, ⟨hf.c8 _, ⟨hrsp, hdf, hrom, habs1⟩, hm1, hr14,
      by omega, by omega, hr15, hr12, by
        simp only [setWidth_setWidth32, FrameF.width, ofInt32_bytes, setF_self, BitVec.ofInt_toInt,
          ofNat32_toNat, ← e1, hrbx], by rw [← e1]; exact hr13, hcnts,
      by rw [← e1]; exact hbks⟩⟩)

theorem s168 [WellFormedLayout refine1Prog] (s : MachineData) {c : Nat}
    (h : s.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hb : 1 ≤ c) (hb' : c < 2 ^ 31) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 170 ∧
        ∃ v : UInt64, st'.data = { s with regs := { s.regs with rax := v } } ∧
          v.toBitVec.setWidth 32 = BitVec.ofNat 32 (c - 1))
      ⟨s, refine1Prog.toExecutable.addrOf 168⟩ := by
  sym =>
  kstep 1
  tactic =>
  rsimp []
  exact .done _ ⟨rfl, _, rfl, lea_m1 _ h hb hb'⟩

/-- What indices 170 to 177 leave. -/
def Q170 (s : MachineData) (c bmax : Nat) (d : MachineData) : Prop :=
  d.dmem = s.dmem ∧ d.regs.rsp = s.regs.rsp ∧ d.df = s.df ∧ d.rom = s.rom ∧
    d.regs.rbx = s.regs.rbx ∧ d.regs.rbp = s.regs.rbp ∧ d.regs.r13 = s.regs.r13 ∧
    d.regs.r14 = s.regs.r14 ∧
    d.regs.r15.toBitVec = s.regs.r15.toBitVec + 4#64 ∧
    d.regs.r12.toBitVec = s.regs.r12.toBitVec + 4#64 ∧
    d.regs.rsi.toBitVec.setWidth 8 = 0#8 ∧
    d.regs.rdx.toBitVec.toNat = 4 * (c - bmax) ∧
    d.regs.rdi.toBitVec = cellAddr 4 s.regs.r14.toBitVec (bmax + 1)

set_option maxHeartbeats 4000000 in
theorem s170 (s : MachineData) (c bmax : Nat) (hlt : bmax < c) (hc : c < 2 ^ 31)
    (hax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (c - 1))
    (hbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 bmax) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 178 ∧ Q170 s c bmax st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 170⟩ := by
  sym =>
  kstep 8
  tactic =>
  refine .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := { zetaDelta := true }) only [address_size, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat_toNat_u64, BitVec.ofInt_toInt, d4, dm4,
      ofInt_toInt_mul, ofInt_zero64, ofInt_disp_zero, BitVec.add_zero]
  all_goals clear_lets
  · exact BitVec.add_comm _ _
  · exact BitVec.add_comm _ _
  · rw [BitVec.xor_self]; rfl
  · rw [hax, hbx, ofNat32_sub (by omega) (by omega)]
    exact hi_rdx hlt hc
  · exact hi_rdi _ _ hbx (by omega)

set_option maxHeartbeats 4000000 in
theorem call178 {n : Nat} (E : Env n) {X : Mem 64 → Prop} (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = E.a) (hmem : s.dmem =⋆ W E b st w cnt bk) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 179 + -29143 ∧
        QCall E s (refine1Prog.toExecutable.addrOf 179) st'.data)
      ⟨s, refine1Prog.toExecutable.addrOf 178⟩ := by
  have hsp : s.dmem =⋆ Owned 8 (E.a - 8#64) ⋆ WB E b st w cnt (CellsAt 4 E.bkp bk E.bkN) X := by
    rw [W_eq, hR] at hmem
    unfold WB BodyS Scr at *
    ecancel
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hsp
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hm (by simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega)
  case h_len => exact hbs
  kstep 0
  tactic =>
  rename_i r
  have hr : r = E.a - 8#64 := by
    simp (config := { zetaDelta := true }) only [hrsp] <;> bv_omega
  clear_value r; subst hr
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp.toBitVec = E.a - 8#64 ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.dmem = Mem.storeInt s.dmem (E.a - 8#64) 8
        (refine1Prog.toExecutable.addrOf 179).toBitVec.toInt ∧ RegsK s s' := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, e.1, e.2.2.2.1, e.2.1, e.2.2.1, e.2.2.2.2⟩

/-- Index 179, after `memset(&bucket[bmax + 1], 0, 4 (c - bmax))`. -/
structure H179 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) : Prop where
  fix : Fix E ws st cell1 cell2 w b
  base : Base E s
  mem : s.dmem =⋆ W E b st w cnt bk
  r14 : s.regs.r14.toBitVec = E.bkp
  lo : cell1 < i
  hi : i ≤ cell2
  r15 : s.regs.r15.toBitVec = cellAddr 4 E.pl (i + 1)
  r12 : s.regs.r12.toBitVec = cellAddr 4 E.pcnt (i + 1)
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (CS E ws st cell1 cell2)[i - cell1]!
  c8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (CS E ws st cell1 cell2)[i - cell1]!
  r13 : s.regs.r13.toBitVec.setWidth 32 =
    BitVec.ofNat 32 (pmin (CS E ws st cell1 cell2) (i - cell1 - 1))
  gt : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) < (CS E ws st cell1 cell2)[i - cell1]!
  cnts : ∀ o < i - cell1, cnt (cell1 + o) = ((CS E ws st cell1 cell2)[o]! : Int)
  bks : ∀ v, pmin (CS E ws st cell1 cell2) (i - cell1 - 1) ≤ v →
    v ≤ (CS E ws st cell1 cell2)[i - cell1]! →
    bk v = (pmult (CS E ws st cell1 cell2) (i - cell1 - 1) v : Int)

set_option maxHeartbeats 4000000 in
/-- Indices 179 to 181: `bucket[c]++`, `count[i] = c` (`c > bmax`). -/
theorem blk179 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : H179 E ws st cell1 cell2 i w b cnt bk s) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => st'.pc = refine1Prog.toExecutable.addrOf 181 ∧ ∃ cnt' bk',
          Done1 E ws st cell1 cell2 i w b cnt' bk' st'.data ∧
          BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1)))
      ⟨s, refine1Prog.toExecutable.addrOf 179⟩ := by
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hrbp, hc8, hr13, hgt,
    hcnts, hbks⟩ := h
  have hlen : i - cell1 < (CS E ws st cell1 cell2).length := by
    rw [countsOf_length]; have := hf.cell.c12; omega
  have hwin := win_le E ws st cell1 cell2 (i - cell1 - 1) (by have := hf.cell.c12; omega)
  have hbkN : n + 2 ≤ E.bkN := by
    have := hok.bcap; show n + 2 ≤ (E.nb .bucketSz).toNat; omega
  have hcn : (CS E ws st cell1 cell2)[i - cell1]! ≤ n := countsOf_le _ _ _ _ _ _
  have hps := pmin_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  have hPs := pmax_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  have hms := pmult_succ (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  have hout := pmult_out (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1) (by omega)
  rw [show i - cell1 - 1 + 1 = i - cell1 by omega] at hps hPs hms
  generalize hbm : pmin (CS E ws st cell1 cell2) (i - cell1 - 1) = bmin at *
  generalize hbM : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) = bmax at *
  generalize hcc : (CS E ws st cell1 cell2)[i - cell1]! = c at *
  have hc31 : c < 2 ^ 31 := by have := hok.n64; omega
  have hin : i < n := by have := hf.cell.c2n; omega
  obtain ⟨Fb, hbk⟩ := bk_ld hmem (i := c) (Nat.lt_of_lt_of_le (by omega : c < n + 2) hbkN)
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq hbk (by kaddr; rw [hr14, hrbp, sib_nat])
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  sym =>
  kstep 0
  case h_mem => tactic => exact sep_at_eq hbk (by kaddr; rw [hr14, hrbp, sib_nat])
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd1 : Mem.storeInt s.dmem _ 4 _ = dm1
  have hm1 := bk_st hd1 hmem rfl (by kaddr; rw [hr14, hrbp, sib_nat])
    (Nat.lt_of_lt_of_le (by omega : c < n + 2) hbkN)
  have habs1 := abs_st hd1 habs hbk (Int.toBytes_length _ _) (by kaddr; rw [hr14, hrbp, sib_nat])
  clear hd1 hbk Fb
  refine ckpt fun s1 hs1 => ?_
  have e1 : s1.regs = s.regs ∧ s1.df = s.df ∧ s1.rom = s.rom ∧ s1.dmem = dm1 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨er, edf, erom, edm⟩ := e1
  rw [← edm] at hm1 habs1
  clear edm
  clear_lets
  obtain ⟨Fc, hcl⟩ := cnt_ld hm1 hin
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq hcl ?_
    kaddr
    rw [er, hr12, dm4, cellAddr, cellAddr]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hd2 : Mem.storeInt s1.dmem _ 4 _ = dm2
  have hm2 := cnt_st hd2 hm1 rfl (by kaddr; rw [er, hr12, dm4, cellAddr, cellAddr]; bv_omega) hin
  have habs2 := abs_st hd2 habs1 hcl (Int.toBytes_length _ _)
    (by kaddr; rw [er, hr12, dm4, cellAddr, cellAddr]; bv_omega)
  clear hd2 hcl Fc
  clear_lets
  refine ckpt fun s2 hs2 => ?_
  have e2 : s2.regs = s1.regs ∧ s2.df = s.df ∧ s2.rom = s.rom ∧ s2.dmem = dm2 := by
    subst hs2
    exact ⟨rfl, edf, erom, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4⟩ := e2
  rw [er] at f1
  rw [← f4] at hm2 habs2
  have hbkc := hbks c (by omega) (by omega)
  have hpc : pmult (CS E ws st cell1 cell2) (i - cell1 - 1) c = 0 := hout c (.inr hgt)
  refine .done _ ⟨by first | trivial | rfl, _, _, ⟨hf, ⟨by rw [f1]; exact hrsp, by rw [f2]; exact hdf,
    by rw [f3]; exact hrom, habs2⟩, hm2, by rw [f1]; exact hr14, hlo, hhi, by rw [f1]; exact hr15,
    by rw [f1]; exact hr12, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [f1, hps, Nat.min_eq_left (by omega)]; exact hr13
  · rw [f1, hcc]; exact hrbp
  · intro o ho
    simp only [upd]
    split
    · rw [show o = i - cell1 by omega, hcc]
      simp only [er, u32of64 hrbp, ofNat32_toNat, hrbp, sw32_ofNat]
      exact toInt_ofNat32 hc31
    · exact hcnts o (by omega)
  · intro v h1 h2
    rw [hps, Nat.min_eq_left (by omega)] at h1
    rw [hPs, Nat.max_eq_right (by omega)] at h2
    rw [hms v]
    simp only [upd]
    split
    · rename_i hvc
      subst hvc
      rw [if_pos rfl, ofInt32_bytes, hbkc, hpc]
      rfl
    · rename_i hvc
      rw [if_neg (by omega), Nat.add_zero]
      exact hbks v h1 (by omega)
  · rw [hPs, Nat.max_eq_right (by omega)]; exact hc8

set_option maxHeartbeats 4000000 in
/-- Index 181, member `i` counted, `c8 = bmax`: the next member (index 185) or the end of the
cell (index 220). -/
theorem tail181 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (w : BitVec 64) (b : FrameF → Int) (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : Done1 E ws st cell1 cell2 i w b cnt bk s)
    (hc8 : BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1))) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun st' => (i < cell2 ∧ st'.pc = refine1Prog.toExecutable.addrOf 185 ∧
          LoopAt E ws st cell1 cell2 (i + 1) st'.data) ∨
        (i = cell2 ∧ st'.pc = refine1Prog.toExecutable.addrOf 220 ∧
          FinAt E ws st cell1 cell2 st'.data))
      ⟨s, refine1Prog.toExecutable.addrOf 181⟩ := by
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hr13, hrbp, hcnts,
    hbks⟩ := h
  sym =>
  kstep 1
  case h_mem => tactic => exact sep_at_eq (frame_load hmem .endp) (by saddr)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access]
  sym =>
  kstep 1
  tactic =>
  have hin : i < n := by have := hf.cell.c2n; omega
  have h2n := hf.cell.c2n
  have hn := hok.n64
  simp only [FrameF.width, ofInt64_bytes, hf.endp, hr15, cond_z64]
  by_cases hic : i = cell2
  · subst hic
    simp only [decide_true, ↓reduceIte]
    sym =>
    kstep 2
    case h_mem => tactic => exact sep_at_eq (frame_load hmem .c8) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic => exact sep_at_eq (frame_load hmem .sv13) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have hw := win_le E ws st cell1 i (i - cell1) (by omega)
    have hp31 : pmin (CS E ws st cell1 i) (i - cell1) < 2 ^ 31 := by omega
    exact .done _ (.inr ⟨trivial, rfl, ⟨w, b, cnt, bk, hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14,
      hcnts, hbks, by simp only [ofNat32_toNat, hr13, signExtend_ofNat32' hp31],
      by simp only [setWidth_setWidth32, FrameF.width, ofInt32_bytes, hc8],
      by simp only [setWidth_setWidth32, FrameF.width, ofInt32_bytes, hf.sv13]⟩⟩)
  · have hne : cellAddr 4 E.pl (cell2 + 1) ≠ cellAddr 4 E.pl (i + 1) := by
      intro he
      apply hic
      have := congrArg BitVec.toNat he
      simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
    clear_lets
    sym =>
    kstep 1
    case h_mem => tactic => exact sep_at_eq (frame_load hmem .c8) (by saddr)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    have e1 : i - cell1 = i + 1 - cell1 - 1 := by omega
    exact .done _ (.inl ⟨by omega, rfl, w, b, cnt, bk, ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14,
      by omega, by omega, hr15, hr12, by
        simp only [setWidth_setWidth32, FrameF.width, ofInt32_bytes, ← e1, hc8],
      by rw [← e1]; exact hr13, hcnts, by rw [← e1]; exact hbks⟩⟩)

end Blocks

theorem call204_target :
    A049 204 + -29232 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [A049, chunk049_exe, chunk004_exe]
  decide +kernel

theorem call179_target :
    A049 179 + -29143 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [A049, chunk049_exe, chunk004_exe]
  decide +kernel

/-- `memset(&bucket[lo], 0, 4 M)` from the count phase, after its `call`. -/
theorem memset_ret {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0)
    (b : FrameF → Int) (st : RefineSt n) (w : BitVec 64) (cnt bk : Nat → Int) (lo M : Nat)
    (ra : Int64) (s d : MachineData) (hlo : lo + M ≤ E.bkN) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hdf : s.df = false) (habs : Absent bitTbl 512 s.dmem) (hmem : s.dmem =⋆ W E b st w cnt bk)
    (hrdi : s.regs.rdi.toBitVec = cellAddr 4 E.bkp lo)
    (hrsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8) (hrdx : s.regs.rdx.toBitVec.toNat = 4 * M)
    (hM : 4 * M ≤ 2 ^ 64)
    (hdrsp : d.regs.rsp.toBitVec = E.a - 8#64)
    (hddm : d.dmem = s.dmem.storeInt (E.a - 8#64) 8 ra.toBitVec.toInt)
    (hddf : d.df = s.df) (hdrom : d.rom = s.rom) (hk : RegsK s d) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = ra ∧ st'.data.regs.rsp.toBitVec = E.a ∧ st'.data.df = false ∧
        st'.data.rom = s.rom ∧ Absent bitTbl 512 st'.data.dmem ∧ SysV.SavedRegs s st'.data ∧
        st'.data.dmem =⋆ W E b st w cnt (zeroed bk lo M))
      ⟨d, (letI := chunk004_WF; chunk004.toExecutable.addrOf 0)⟩ := by
  have hsp := W_split hR b st w cnt bk hlo ▸ hmem
  obtain ⟨bs, hbs, hm⟩ := Owned.elim hsp
  have hcm : d.dmem =⋆ CallMem E b st w cnt bk X lo M ra := by
    rw [hddm]; exact Mem.storeInt_sep _ 8 bs _ _ ⟨hm, hbs⟩ _
  have hab : Absent bitTbl 512 d.dmem := by rw [hddm]; exact habs.store hm hbs _
  refine eventually_weaken _ _ _ _ ?_
    (memset_window E hR hal b st w cnt bk lo M ra d hlo hdrsp (by rw [hddf]; exact hdf) hab hcm
      (by rw [hk.rdi]; exact hrdi) (by rw [hk.rsi]; exact hrsi) (by rw [hk.rdx]; exact hrdx) hM)
  rintro ⟨t, pc⟩ ⟨hpc, h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6⟩, h6⟩
  exact ⟨hpc, h1, h2, by rw [h3, hdrom], h4,
    ⟨by rw [s1, hk.rbx], by rw [s2, hk.rbp], by rw [s3, hk.r12], by rw [s4, hk.r13],
      by rw [s5, hk.r14], by rw [s6, hk.r15]⟩, h6⟩


end Track4.Fn.Refine1.Count

namespace Track4.Fn.Refine1.Count
open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn.Refine1

/-- Indices 195 to 204 (in the dense image): the count `c` below the window, `memset` of
`bucket[c, bmin)`. -/
theorem low_dense {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 i : Nat) (w : BitVec 64) (b : FrameF → Int)
    (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : P195 E ws st cell1 cell2 i w b cnt bk s) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 204 ∧ ∃ bk', A204 E ws st cell1 cell2 i w b cnt bk' st'.data)
      ⟨s, A049 195⟩ := by
  have hwin := win_le E ws st cell1 cell2 (i - cell1 - 1)
    (by have := h.fix.cell.c12; have := h.hi; have := h.lo; omega)
  have hbkN : n + 2 ≤ E.bkN := by
    have := hok.bcap; show n + 2 ≤ (E.nb .bucketSz).toNat; omega
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hrbp, hc8, hrbx, hr13,
    hlt, hcnts, hbks⟩ := h
  generalize hbm : pmin (CS E ws st cell1 cell2) (i - cell1 - 1) = bmin at *
  generalize hcc : (CS E ws st cell1 cell2)[i - cell1]! = c at *
  have hb31 : bmin < 2 ^ 31 := by have := hok.n64; omega
  refine eventually_trans _ _ _ _ (lift049 (k := 195)
    (P := fun A t => t.pc = A 196 ∧ ∃ v : UInt64, t.data = { s with regs := { s.regs with rax := v } } ∧
          v.toBitVec.setWidth 32 = BitVec.ofNat 32 (bmin - 1))
    (s195' s hr13 (by omega) hb31)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, v, hd1, hv⟩
  simp only at hpc hd1; subst hpc hd1
  refine eventually_trans _ _ _ _ (lift049 (k := 196) (P := fun A t => t.pc = A 203 ∧ Q196 _ c bmin t.data)
    (s196 _ bmin c hlt hb31 hr13 hv hrbp)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (lift049 (k := 203) (P := fun A t => t.pc = A 204 + -29232 ∧ QCall E d2 (A 204) t.data)
    (call203 E hR b st w cnt bk d2 (by rw [e2]; exact hrsp) (by rw [e1]; exact hmem))) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, f1, f2, f3, f4, f5⟩
  simp only at hpc; subst hpc
  rw [call204_target]
  refine eventually_weaken _ _ _ _ ?_
    (memset_ret E hR hal b st w cnt bk c (bmin - c) (A049 204) d2 d3 (by omega)
      (by rw [e2]; exact hrsp) (by rw [e3]; exact hdf) (by rw [e1]; exact habs)
      (by rw [e1]; exact hmem) (by rw [e13]; exact congrArg (cellAddr 4 · c) hr14) e11 e12 (by omega) f1 f2 f3 f4 f5)
  rintro ⟨t, pc⟩ ⟨hpc, g1, g2, g3, g4, ⟨r1, r2, r3, r4, r5, r6⟩, g6⟩
  simp only at hpc; subst hpc
  refine ⟨rfl, _, ⟨hf, ⟨g1, g2, by rw [g3, e4]; exact hrom, g4⟩, g6,
    by rw [r5, e8]; exact hr14, hlo, hhi, by rw [r6, e9]; exact hr15, by rw [r3, e7]; exact hr12,
    ?_, ?_, ?_, ?_, hcnts, ?_⟩⟩
  · rw [r2, e6, hrbp, hcc]
  · rw [hcc]; exact hc8
  · rw [r1, e5]; exact hrbx
  · rw [r4, hcc, Nat.min_eq_right (by omega)]; exact e10
  · intro v h1 h2
    rw [hcc, Nat.min_eq_right (by omega)] at h1
    simp only [zeroed]
    split
    · rw [pmult_out (by rw [countsOf_length]; have := hf.cell.c12; omega) v (.inl (by omega))]
      rfl
    · exact hbks v (by omega) h2

/-- The result of one member: the next member's loop head or the end of the cell. -/
def Step185 {n : Nat} (E : Env n) (ws : VSet n) (st : RefineSt n) (cell1 cell2 i : Nat)
    (t : MachineState) : Prop :=
  (i < cell2 ∧ t.pc = A049 185 ∧ LoopAt E ws st cell1 cell2 (i + 1) t.data) ∨
    (i = cell2 ∧ t.pc = A049 220 ∧ FinAt E ws st cell1 cell2 t.data)

/-- Indices 168 to 185 or 220 (in the dense image): the count `c` above the window, `memset` of
`bucket[bmax + 1, c]`, then the member's bookkeeping. -/
theorem hi_dense {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 i : Nat) (w : BitVec 64) (b : FrameF → Int)
    (cnt bk : Nat → Int) (s : MachineData) (sf : StatusFlags) (hok : E.Ok)
    (h : A204 E ws st cell1 cell2 i w b cnt bk s)
    (hgt : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) < (CS E ws st cell1 cell2)[i - cell1]!) :
    Eventually (step1 denseProg.toExecutable) (Step185 E ws st cell1 cell2 i)
      ⟨{ s with status := sf }, A049 168⟩ := by
  have hwin := win_le E ws st cell1 cell2 (i - cell1 - 1)
    (by have := h.fix.cell.c12; have := h.hi; have := h.lo; omega)
  have hbkN : n + 2 ≤ E.bkN := by
    have := hok.bcap; show n + 2 ≤ (E.nb .bucketSz).toNat; omega
  have hcn : (CS E ws st cell1 cell2)[i - cell1]! ≤ n := countsOf_le _ _ _ _ _ _
  have hout := pmult_out (cs := CS E ws st cell1 cell2) (k := i - cell1 - 1)
    (by rw [countsOf_length]; have := h.fix.cell.c12; have := h.hi; have := h.lo; omega)
  obtain ⟨hf, ⟨hrsp, hdf, hrom, habs⟩, hmem, hr14, hlo, hhi, hr15, hr12, hrbp, hc8, hrbx, hr13,
    hcnts, hbks⟩ := h
  generalize hbm : pmin (CS E ws st cell1 cell2) (i - cell1 - 1) = bmin at *
  generalize hbM : pmax (CS E ws st cell1 cell2) (i - cell1 - 1) = bmax at *
  generalize hcc : (CS E ws st cell1 cell2)[i - cell1]! = c at *
  have hc31 : c < 2 ^ 31 := by have := hok.n64; omega
  have hn := hok.n64
  have hin : i < n := by have := hf.cell.c2n; omega
  refine eventually_trans _ _ _ _ (lift049 (k := 168)
    (P := fun A t => t.pc = A 170 ∧ ∃ v : UInt64,
      t.data = { ({ s with status := sf } : MachineData) with
        regs := { ({ s with status := sf } : MachineData).regs with rax := v } } ∧
      v.toBitVec.setWidth 32 = BitVec.ofNat 32 (c - 1))
    (s168 _ (c := c) (by show s.regs.rbp.toBitVec.setWidth 32 = _; rw [hrbp, sw32_ofNat])
      (by omega) hc31)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, v, hd1, hv⟩
  simp only at hpc hd1; subst hpc hd1
  refine eventually_trans _ _ _ _ (lift049 (k := 170) (P := fun A t => t.pc = A 178 ∧ Q170 _ c bmax t.data)
    (s170 _ c bmax hgt hc31 hv hrbx)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _ (lift049 (k := 178) (P := fun A t => t.pc = A 179 + -29143 ∧ QCall E d2 (A 179) t.data)
    (call178 E hR b st w cnt bk d2 (by rw [e2]; exact hrsp) (by rw [e1]; exact hmem))) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc, f1, f2, f3, f4, f5⟩
  simp only at hpc; subst hpc
  rw [call179_target]
  refine eventually_trans _ _ _ _
    (memset_ret E hR hal b st w cnt bk (bmax + 1) (c - bmax) (A049 179) d2 d3 (by omega)
      (by rw [e2]; exact hrsp) (by rw [e3]; exact hdf) (by rw [e1]; exact habs)
      (by rw [e1]; exact hmem) (by rw [e13]; exact congrArg (cellAddr 4 · (bmax + 1)) hr14) e11 e12
      (by omega) f1 f2 f3 f4 f5) ?_
  rintro ⟨t, pc⟩ ⟨hpc, g1, g2, g3, g4, ⟨r1, r2, r3, r4, r5, r6⟩, g6⟩
  simp only at hpc; subst hpc
  have hH : H179 E ws st cell1 cell2 i w b cnt (zeroed bk (bmax + 1) (c - bmax)) t := by
    refine ⟨hf, ⟨g1, g2, by rw [g3, e4]; exact hrom, g4⟩, g6, by rw [r5, e8]; exact hr14, hlo, hhi,
      ?_, ?_, ?_, ?_, ?_, ?_, hcnts, ?_⟩
    · rw [r6, e9]; show s.regs.r15.toBitVec + 4#64 = _; rw [hr15, cellAddr, cellAddr]; bv_omega
    · rw [r3, e10]; show s.regs.r12.toBitVec + 4#64 = _; rw [hr12, cellAddr, cellAddr]; bv_omega
    · rw [r2, e6, hcc]; exact hrbp
    · rw [hcc]; exact hc8
    · rw [r4, e7, hbm]; show s.regs.r13.toBitVec.setWidth 32 = _
      rw [hr13, Nat.min_eq_left (by omega)]
    · rw [hbM, hcc]; exact hgt
    · intro v h1 h2
      rw [hbm] at h1
      rw [hcc] at h2
      simp only [zeroed]
      split
      · rw [hout v (.inr (by omega))]; rfl
      · exact hbks v (by omega) (by omega)
  refine eventually_trans _ _ _ _ (lift049 (k := 179)
    (P := fun A t => t.pc = A 181 ∧ ∃ cnt' bk',
          Done1 E ws st cell1 cell2 i w b cnt' bk' t.data ∧
          BitVec.ofInt 32 (b .c8) = BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1)))
    (blk179 E ws st cell1 cell2 i w b cnt _ t hok hH)) ?_
  rintro ⟨t2, pc⟩ ⟨hpc, cnt', bk', hd, hc8'⟩
  simp only at hpc; subst hpc
  exact lift049 (k := 181) (P := fun A t => (i < cell2 ∧ t.pc = A 185 ∧
          LoopAt E ws st cell1 cell2 (i + 1) t.data) ∨
        (i = cell2 ∧ t.pc = A 220 ∧ FinAt E ws st cell1 cell2 t.data))
    (tail181 E ws st cell1 cell2 i w b cnt' bk' t2 hok hd hc8')

theorem mid_dense {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 i : Nat) (w : BitVec 64) (b : FrameF → Int)
    (cnt bk : Nat → Int) (s : MachineData) (hok : E.Ok)
    (h : A204 E ws st cell1 cell2 i w b cnt bk s) :
    Eventually (step1 denseProg.toExecutable) (Step185 E ws st cell1 cell2 i) ⟨s, A049 204⟩ := by
  refine eventually_trans _ _ _ _ (lift049 (k := 204)
    (P := fun A t => (t.pc = A 168 ∧
          (∃ sf, t.data = { s with status := sf }) ∧
          pmax (CS E ws st cell1 cell2) (i - cell1 - 1) < (CS E ws st cell1 cell2)[i - cell1]!) ∨
        (t.pc = A 211 ∧ ∃ cnt' bk',
          Done1 E ws st cell1 cell2 i w b cnt' bk' t.data ∧
          t.data.regs.rbx.toBitVec.setWidth 32 =
            BitVec.ofNat 32 (pmax (CS E ws st cell1 cell2) (i - cell1))))
    (mid_spec E ws st cell1 cell2 i w b cnt bk s hok h)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, ⟨sf, hd⟩, hgt⟩ | ⟨hpc, cnt', bk', hd, hrbx⟩) <;> simp only at hpc <;>
    subst hpc
  · simp only at hd; subst hd
    exact hi_dense E hR hal ws st cell1 cell2 i w b cnt bk s sf hok h hgt
  · exact lift049 (k := 211) (P := fun A t => (i < cell2 ∧ t.pc = A 185 ∧
          LoopAt E ws st cell1 cell2 (i + 1) t.data) ∨
        (i = cell2 ∧ t.pc = A 220 ∧ FinAt E ws st cell1 cell2 t.data))
      (tail211 E ws st cell1 cell2 i w b cnt' bk' d hok hd hrbx)

/-- One member of the cell (index 185 in the dense image). -/
theorem iter_dense {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 i : Nat) (s : MachineData) (hok : E.Ok)
    (h : LoopAt E ws st cell1 cell2 i s) :
    Eventually (step1 denseProg.toExecutable) (Step185 E ws st cell1 cell2 i) ⟨s, A049 185⟩ := by
  obtain ⟨w, b, cnt, bk, h⟩ := h
  refine eventually_trans _ _ _ _ (lift049 (k := 185)
    (P := fun A t => (t.pc = A 204 ∧ ∃ b', A204 E ws st cell1 cell2 i w b' cnt bk t.data) ∨
        (t.pc = A 195 ∧ ∃ b', P195 E ws st cell1 cell2 i w b' cnt bk t.data))
    (head_spec E ws st cell1 cell2 i w b cnt bk s hok h)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, b', ha⟩ | ⟨hpc, b', hp⟩) <;> simp only at hpc <;> subst hpc
  · exact mid_dense E hR hal ws st cell1 cell2 i w b' cnt bk d hok ha
  · refine eventually_trans _ _ _ _ (low_dense E hR hal ws st cell1 cell2 i w b' cnt bk d hok hp) ?_
    rintro ⟨d2, pc⟩ ⟨hpc, bk', ha⟩
    simp only at hpc; subst hpc
    exact mid_dense E hR hal ws st cell1 cell2 i w b' cnt bk' d2 hok ha

/-- The member loop, from member `i` to the end of the cell. -/
theorem loop_dense {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.a.toNat % 16 = 0) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 : Nat) (hok : E.Ok) :
    ∀ N i s, cell2 + 1 - i = N → LoopAt E ws st cell1 cell2 i s →
      Eventually (step1 denseProg.toExecutable)
        (fun t => t.pc = A049 220 ∧ FinAt E ws st cell1 cell2 t.data) ⟨s, A049 185⟩ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro i s hN h
  have hhi : i ≤ cell2 := by obtain ⟨_, _, _, _, h⟩ := h; exact h.hi
  refine eventually_trans _ _ _ _ (iter_dense E hR hal ws st cell1 cell2 i s hok h) ?_
  rintro ⟨d, pc⟩ (⟨hlt, hpc, hl⟩ | ⟨heq, hpc, hf⟩) <;> simp only at hpc <;> subst hpc
  · exact ih (cell2 + 1 - (i + 1)) (by omega) (i + 1) d rfl hl
  · exact .done _ ⟨rfl, hf⟩

theorem own_cells_sep {k N : Nat} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ Owned (k * N) a ⋆ R) (hb : k * N ≤ 2 ^ 64) : ∃ vs, m =⋆ CellsAt k a vs N ⋆ R := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned k a N m1 hb h1
  exact ⟨vs, m1, m2, hu, hd, hvs, h2⟩

/-- The scratch between passes as the count phase's: `count` and `bucket` as cells. -/
theorem cnt_entry {n : Nat} {E : Env n} {b : FrameF → Int} {st : RefineSt n} {w : BitVec 64}
    {s : MachineData} (hok : E.Ok) (h : MemAt E b (Body E st w) s) :
    ∃ cnt bk, s.dmem =⋆ W E b st w cnt bk := by
  unfold MemAt Body BodyS Scratch WorkB at h
  have h1 : s.dmem =⋆ Owned (4 * n) E.pcnt ⋆ (DynBlock 4 (E.nb .bucketSz) (E.nb .bucket) ⋆
      ((frameR E.a).At b ⋆ (Above E ⋆ (CellsAt 8 E.g (words E.gw) n ⋆
        (CellsAt 4 E.pl (arrInt st.lab) n ⋆ (CellsAt 4 E.pp (arrInt st.ptn) n ⋆
          (cell 4 E.pnc st.numcells ⋆ (cell 8 E.pact w.toInt ⋆ (naugraphR.At E.nb ⋆
            (DynBlock 4 (E.nb .workpermSz) (E.nb .workperm) ⋆
              (DynBlock 8 (E.nb .worksetSz) (E.nb .workset) ⋆
                (Owned 4 E.pcode ⋆ E.Rest)))))))))))) := by
    ecancel
  have hn := hok.n64
  obtain ⟨cnt, h2⟩ := own_cells_sep h1 (by omega)
  rw [sep_comm_l] at h2
  obtain ⟨m1, m2, hu, hd, hb1, hb2⟩ := h2
  have hbc : (E.nb .bucketSz).toNat ≠ 0 := by have := hok.bcap; omega
  have hbd := DynBlock.bound hb1 hbc
  obtain ⟨bk, h3⟩ := own_cells_sep (k := 4) (N := E.bkN) (a := E.bkp)
    ⟨m1, m2, hu, hd, DynBlock.owned hb1, hb2⟩ (by show 4 * (E.nb .bucketSz).toNat ≤ _; omega)
  refine ⟨cnt, bk, ?_⟩
  unfold W BodyS CntScratch
  ecancel

/-- Index 220: the cell counted. -/
theorem fin_counted {n : Nat} {E : Env n} {ws : VSet n} {st : RefineSt n} {cell1 cell2 : Nat}
    {s : MachineData} (h : FinAt E ws st cell1 cell2 s) : NtCounted E ws st cell1 cell2 s := by
  obtain ⟨w, b, cnt, bk, hf, hb, hm, hr14, hcnts, hbks, hrcx, hrbp, hr13⟩ := h.ex
  have hk : cell2 - cell1 + 1 = (CS E ws st cell1 cell2).length := by
    rw [countsOf_length]; have := hf.cell.c12; omega
  refine ⟨w, b, cnt, bk, hb, hf.slots, hf.scal, hf.act, hm, ⟨hf.level, hf.wperm, hf.ws0, hr14⟩,
    hf.cell, hf.c1, hf.c1x, hf.c1y, hf.off4, hf.c2, hf.labc, hf.off4p, hf.diff, hf.sv13, hr13,
    ?_, ?_, ?_, ?_⟩
  · intro o ho; have := hf.cell.c12; exact hcnts o (by omega)
  · intro v h1 h2
    rw [← pmin_last hk] at h1
    rw [← pmax_last hk] at h2
    rw [hbks v h1 h2, pmult_last hk]
  · rw [← pmin_last hk]; exact hrcx
  · rw [← pmax_last hk]; exact hrbp

/-- **Counting a cell** (indices 134 to 220, in the dense image), given the 8 bytes below the
frame (the return-address cell of the two `memset` calls) and the frame's alignment. -/
theorem nt_count' {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.r.toNat % 16 = 8) (ws : VSet n)
    (st : RefineSt n) (cell1 cell2 : Nat) (s : MachineData) (hok : E.Ok)
    (h : NtCellIn E ws st cell1 cell2 s) :
    Eventually (step1 denseProg.toExecutable)
      (fun st' => st'.pc = A049 220 ∧ NtCounted E ws st cell1 cell2 st'.data) ⟨s, A049 134⟩ := by
  have hal' : E.a.toNat % 16 = 0 := by
    have : E.r.toNat % 16 = 8 := hal
    simp only [Env.a, Env.r] at *
    bv_omega
  obtain ⟨w, b, hat, hfx, hc, hc1, hc1x, hc1y, hoff4, hc2, hr13, hrbx, -, hrdi⟩ := h
  obtain ⟨cnt, bk, hmem⟩ := cnt_entry hok hat.mem
  have hf0 : Fix0 E ws st cell1 cell2 w b :=
    ⟨hat.slots, hat.scal, hat.act, hc, hfx.level, hfx.wperm, hfx.ws0, hc1, hc1x, hc1y, hoff4, hc2⟩
  refine eventually_trans _ _ _ _ (lift049 (k := 134)
    (P := fun A t => t.pc = A 185 ∧ LoopAt E ws st cell1 cell2 (cell1 + 1) t.data)
    (entry1_spec E ws st cell1 cell2 w b cnt bk s hok hf0 hat.base.rsp hat.base.df
      hat.base.rom.1 hat.base.rom.2 hmem hfx.r14 hr13 hrbx hrdi)) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hl⟩
  simp only at hpc; subst hpc
  exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1, fin_counted h2⟩)
    (loop_dense E hR hal' ws st cell1 cell2 hok _ (cell1 + 1) d rfl hl)

end Track4.Fn.Refine1.Count
