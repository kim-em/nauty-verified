import Track4.Fn.Refine1.NtCell
import Track4.Fn.Refine1.HeadDense
import Track4.Fn.Refine1.HeadNext
import Track4.Fn.Refine1.Trivial
import Track4.Fn.Refine1.Inv
import Track4.Fn.Refine1.Exit

/-!
# `refine1`'s main loop

`blk366`/`blk372`: after a pass, `*numcells ≥ n` exits (index 538), else `rax = bit[hint]` and the
loop test (index 47). `main_loop`: by induction on HexGraphIso's fuel (`refineLoop`, with
`refineFuel st < F`), each turn `head_dense` (the splitter), the trivial pass (`triv_pass`) or the
nontrivial pass (`nt_pass`), then `after_pass`. `exit_dense`: from index 538 to `ret`.
-/

set_option maxRecDepth 100000

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

namespace Track4.Fn.Refine1.Loop
open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn Track4.Fn.Refine1

section Blocks
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
/-- `L408d99` (index 366), after a pass: `*numcells ≥ n` exits (index 538), else
`rax = bit[hint]` and the loop test (index 47). -/
theorem blk366 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hok : E.Ok) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hinv : StInv n E.level st) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (t.pc = refine1Prog.toExecutable.addrOf 372 ∧ st.numcells < n ∧
          At E st w b t.data ∧ LevelR15 E t.data ∧
          t.data.regs.rax.toBitVec = BitVec.ofNat 64 st.hint) ∨
        (t.pc = refine1Prog.toExecutable.addrOf 538 ∧ n ≤ st.numcells ∧ ExitPt E st t.data))
      ⟨s, refine1Prog.toExecutable.addrOf 366⟩ := by
  have hn := hok.n64
  have hnc := hinv.ncSmall
  obtain ⟨F1, h1⟩ := hat.mem.slot .nc
  obtain ⟨F2, h2⟩ := hat.mem.nc
  obtain ⟨bs, F3, hbl, hbv, h3⟩ := hat.mem.nArg
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h2 ?_
    kaddr
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl, hat.slots.nc]
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h3 ?_
    kaddr
    simp only [Int64.reduceToInt]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact hbl
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  have hnc31 : st.numcells < 2 ^ 31 := by omega
  simp only [Track4.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, signExtend_ofNat32 hnc31,
    hbv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv : BitVec.ofNat 32 (BitVec.ofNat 64 st.numcells).toNat = BitVec.ofNat 32 st.numcells := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  try simp only [hsv]
  refine gen_status _ _ fun sf hsf => ?_
  obtain ⟨hf1, hf2, -⟩ := sub_flags st.numcells n hnc31 (by omega)
  have hcnd : (sf.sf == sf.of) = decide (n ≤ st.numcells) := by
    have hsv2 : (BitVec.ofNat 64 st.numcells).setWidth 32 = BitVec.ofNat 32 st.numcells := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [← hsf]; dsimp only; rw [hsv2, hf1, hf2]
    by_cases h : n ≤ st.numcells
    · simp [h] <;> omega
    · simp [h] <;> omega
  clear hsf
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hge : n ≤ st.numcells
  · simp only [hge, decide_true, ↓reduceIte]
    exact .done _ (.inr ⟨rfl, trivial, w, b, hat.congr rfl rfl rfl rfl, hinv, rfl⟩)
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hh := hinv.hint
    obtain ⟨F4, h4⟩ := hat.mem.slot .hint
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine sep_at_eq h4 ?_
      kaddr
      simp only [Int64.reduceToInt, FrameF.off]
      rw [hat.base.rsp]; bv_omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    try simp only [Kraken.Effects.All_require_read_access]
    rw [ofInt32_hint hat.scal (by omega)]
    refine ckpt fun s' hs' => ?_
    have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
        s'.regs.r15 = s.regs.r15 ∧ s'.regs.rax.toBitVec = BitVec.ofNat 64 st.hint := by
      subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hs'
    exact .done _ (.inl ⟨rfl, by omega, hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1,
      LevelR15.congr hlev e.2.2.2.2.1, e.2.2.2.2.2⟩)

end Blocks

section Rom
variable [WellFormedLayout refine1Prog]
use_load_rom

set_option maxHeartbeats 10000000 in
/-- `mov bit(,%rax,8),%rax; jmp L4088bf`: `rax = bit[hint]`, the loop test (index 47). -/
theorem blk372 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hok : E.Ok) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hinv : StInv n E.level st) (hnc : st.numcells < n)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 st.hint) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 47 ∧ Head E st t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 372⟩ := by
  have hv : st.hint < 64 := by have := hinv.hint; have := hok.n64; omega
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax, BitVec.setWidth_eq]
    rw [bit_addr' hv]
    exact loadInt_none (by decide) (hat.base.rom.2 (8 * st.hint) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hrax, BitVec.setWidth_eq]
    rw [bit_addr' hv, hat.base.rom.1]
    exact hok.rom st.hint hv
  kstep 1
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧ s'.dmem = s.dmem ∧
      s'.regs.r15 = s.regs.r15 := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrax' : s'.regs.rax.toBitVec = bitAt st.hint := by
    subst hs'
    show BitVec.ofInt 64 (bitsU st.hint) = _
    rw [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, w, b, hat.congr e.2.2.2.1 e.1 e.2.1 e.2.2.1,
    LevelR15.congr hlev e.2.2.2.2, hinv, hnc, hrax'⟩

end Rom



theorem step_triv {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level v : Nat) (st : RefineSt n)
    (hv : v < n) (hsz : st.ptn.size = n) (hle : st.ptn[v]! ≤ level) :
    Hex.GraphIso.Nauty.refineStep ctx level v st =
      Hex.GraphIso.Nauty.refineTrivial ctx level v (stS st v v) := by
  have hce : Hex.GraphIso.Nauty.cellEnd st.ptn level v = v :=
    cellEnd_eq (Nat.le_refl _) (by omega) hle (fun k h1 h2 => by omega)
  unfold Hex.GraphIso.Nauty.refineStep
  simp only [hce, beq_self_eq_true, ↓reduceIte]
  rfl

theorem step_nt {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (level v : Nat) (st : RefineSt n)
    (hv : v < n) (hok : Hex.GraphIso.Nauty.StOk n level st) (hgt : level < st.ptn[v]!) :
    Hex.GraphIso.Nauty.refineStep ctx level v st =
      Hex.GraphIso.Nauty.refineNontrivial ctx level v
        (Hex.GraphIso.Nauty.cellEnd st.ptn level v)
        (stS st v (Hex.GraphIso.Nauty.cellEnd st.ptn level v)) := by
  have hsz := hok.ptnSize
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hsz] at this
  obtain ⟨h1, h2, h3, h4⟩ := NautyVerified.Spec.cellEnd_spec hsz hv hend
  have hne : v ≠ Hex.GraphIso.Nauty.cellEnd st.ptn level v := by
    intro h; rw [← h] at h3; omega
  unfold Hex.GraphIso.Nauty.refineStep
  simp only [show (v == Hex.GraphIso.Nauty.cellEnd st.ptn level v) = false from by simpa using hne,
    Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The loop's end (index 538) with the final state. -/
def LoopEnd {n : Nat} (E : Env n) (st : RefineSt n) (t : MachineState) : Prop :=
  t.pc = A049 538 ∧ ExitPt E st t.data

set_option maxHeartbeats 10000000 in
/-- After a pass (index 366): the loop test, then the remaining turns (`ih`). -/
theorem after_pass {n : Nat} (E : Env n) (hok : E.Ok) {F : Nat}
    (ih : ∀ (st : RefineSt n) (s : MachineData), NautyVerified.Spec.refineFuel st < F →
      Head E st s →
      Eventually (step1 denseProg.toExecutable)
        (LoopEnd E (Hex.GraphIso.Nauty.refineLoop E.ctx E.level F st)) ⟨s, A049 47⟩)
    (st : RefineSt n) (s : MachineData) (hfG : NautyVerified.Spec.refineFuel st < F)
    (hinv : StInv n E.level st) (hap : AfterPass E st s) :
    Eventually (step1 denseProg.toExecutable)
      (LoopEnd E (Hex.GraphIso.Nauty.refineLoop E.ctx E.level F st)) ⟨s, A049 366⟩ := by
  obtain ⟨w, b, hat, hlev⟩ := hap
  refine eventually_trans _ _ _ _ (lift049 (k := 366)
    (P := fun A t => (t.pc = A 372 ∧ st.numcells < n ∧ At E st w b t.data ∧ LevelR15 E t.data ∧
        t.data.regs.rax.toBitVec = BitVec.ofNat 64 st.hint) ∨
      (t.pc = A 538 ∧ n ≤ st.numcells ∧ ExitPt E st t.data))
    (blk366 E st w b s hok hat hlev hinv)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hlt, h1, h2, h3⟩ | ⟨hpc, hge, hx⟩)
  · simp only at hpc; subst hpc
    refine eventually_trans _ _ _ _ (lift049 (k := 372)
      (P := fun A t => t.pc = A 47 ∧ Head E st t.data)
      (blk372 E st w b d hok h1 h2 hinv hlt h3)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, hh⟩
    simp only at hpc2; subst hpc2
    exact ih st d2 hfG hh
  · simp only at hpc; subst hpc
    refine .done _ ⟨rfl, ?_⟩
    rw [NautyVerified.Spec.refineLoop_stop E.ctx E.level st (Or.inl (by omega))]
    exact hx

set_option maxHeartbeats 10000000 in
/-- **The main loop** from its test (index 47), by induction on the fuel. -/
theorem main_loop {n : Nat} (E : Env n) {X : Mem 64 → Prop}
    (hR : E.Rest = Owned 8 (E.a - 8#64) ⋆ X) (hal : E.r.toNat % 16 = 8) (hok : E.Ok) :
    ∀ (F : Nat) (st : RefineSt n) (s : MachineData), NautyVerified.Spec.refineFuel st < F →
      Head E st s →
      Eventually (step1 denseProg.toExecutable)
        (LoopEnd E (Hex.GraphIso.Nauty.refineLoop E.ctx E.level F st)) ⟨s, A049 47⟩ := by
  intro F
  induction F with
  | zero => intro st s h; omega
  | succ F ih =>
    intro st s hfuel hh
    have hh' := hh
    obtain ⟨_, _, _, _, hinv, hnc, _⟩ := hh'
    refine eventually_trans _ _ _ _ (head_dense E st X s hok hR hal hh) ?_
    rintro ⟨d, pc⟩ (⟨hnone, hpc, hx⟩ | ⟨v, hsome, hsp⟩)
    · simp only at hpc; subst hpc
      refine .done _ ⟨rfl, ?_⟩
      rw [NautyVerified.Spec.refineLoop_stop E.ctx E.level st (Or.inr hnone)]
      exact hx
    · have hv : v < n := Hex.GraphIso.Nauty.pickSplit_lt hsome
      obtain ⟨G, hG, hfG, hloop⟩ := NautyVerified.Spec.refineLoop_next E.ctx E.level hfuel hnc hsome
      obtain rfl : G = F := by omega
      rw [hloop]
      have hinv' := Inv.stepInv E.ctx st v hok.levlt hinv hnc hv
      rcases hsp with ⟨hle, hpc, hte⟩ | ⟨hgt, hpc, hne⟩
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _ (Triv.triv_pass E (stS st v v) v d hok hte) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc3, hap⟩
        simp only at hpc3; subst hpc3
        rw [← step_triv E.ctx E.level v st hv hinv.ok.ptnSize hle] at hap
        exact after_pass E hok ih _ d3 hfG hinv' hap
      · simp only at hpc; subst hpc
        refine eventually_trans _ _ _ _ (Cell.nt_pass E hR hal hok _ v _ d hne) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc3, hap⟩
        simp only at hpc3; subst hpc3
        rw [← step_nt E.ctx E.level v st hv hinv.ok hgt] at hap
        exact after_pass E hok ih _ d3 hfG hinv' hap

/-- What the exit leaves (before the contract's memory shape). -/
def RetF {n : Nat} (E : Env n) (st : RefineSt n) (t : MachineState) : Prop :=
  t.pc = E.ra ∧ t.data.regs.rsp.toBitVec = E.r + 8 ∧ t.data.df = false ∧
    SysV.SavedRegs E.t t.data ∧ t.data.rom = denseImage.romMem ∧ ∃ w b,
      SetRep (fun _ => w) 1 st.active ∧
      t.data.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyC E st w
        (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells)))

/-- **From the loop's end (index 538) to `ret`**, in the dense image. -/
theorem exit_dense {n : Nat} (E : Env n) (hok : E.Ok) (st : RefineSt n) (s : MachineData)
    (h : ExitPt E st s) :
    Eventually (step1 denseProg.toExecutable) (RetF E st) ⟨s, A049 538⟩ := by
  obtain ⟨w, b, hat, hinv, hrax⟩ := h
  have hrom := hat.base.rom.1
  have hact := hat.act
  refine eventually_weaken _ _ _ _ ?_ (lift049 (k := 538)
    (P := fun _ t => t.pc = E.ra ∧ t.data.regs.rsp.toBitVec = E.r + 8 ∧ t.data.df = false ∧
        SysV.SavedRegs E.t t.data ∧ t.data.rom = s.rom ∧
        t.data.dmem =⋆ (frameR E.a).At b ⋆ (Above E ⋆ BodyC E st w
          (Hex.GraphIso.Nauty.cleanup (Hex.GraphIso.Nauty.mash st.longcode st.numcells))))
    (exit538 E st w b s hok hat hinv hrax))
  rintro t ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, by rw [h5, hrom], w, b, hact, h6⟩

end Track4.Fn.Refine1.Loop
