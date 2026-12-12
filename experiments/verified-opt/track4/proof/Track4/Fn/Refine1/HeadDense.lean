import Track4.Fn.Refine1.HeadNext

/-!
# The loop test in the dense program (indices 47 to 81, 389, 509 to 538)

`pick_dense`: from `L4088bf` (index 47) the loop test computes HexGraphIso's
`pickSplit active hint` with the two `nextelement` calls (through `nextelement`'s contract), and
reaches index 54 with the splitter or the exit (index 538) with `*numcells` in `rax`.
`head_dense`: then the splitter's cell: the trivial pass's entry (index 389) or the nontrivial
pass's (index 81).
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open NautyVerified.Proofs.Nextelement (InSet NextSpec)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- The `int` position `nextelement` is called with for `q` (Clight `posOf`). -/
def posOf : Option Nat → Int
  | none => -1
  | some p => p

/-- `nextelement`'s result on words representing `s` is `s.nextElem` (Clight `next_eq`, on
`BitVec` words). -/
theorem next_eq {n M : Nat} {ws : Nat → BitVec 64} {s : VSet n} (hs : SetRep ws M s)
    {q : Option Nat} {r : Int} (h : NextSpec ws M (posOf q) r) :
    (s.nextElem q = none ∧ r = -1) ∨ ∃ v : Nat, s.nextElem q = some v ∧ r = v := by
  have hst : ∀ v : Nat, posOf q < v ↔ VSet.scanStart q ≤ v := fun v => by
    cases q <;> simp [posOf, VSet.scanStart] <;> omega
  rcases h with ⟨rfl, hnone⟩ | ⟨v, rfl, hpv, hin, hmin⟩
  · left
    refine ⟨?_, rfl⟩
    rcases hq : s.nextElem q with _ | v
    · rfl
    · obtain ⟨hm, hv, -⟩ := VSet.nextElem_eq_some_iff.1 hq
      exact absurd ((Iso.inSet_iff hs).2 hm) (hnone v ((hst v).2 hv))
  · right
    refine ⟨v, VSet.nextElem_eq_some_iff.2 ⟨(Iso.inSet_iff hs).1 hin, (hst v).1 hpv,
      fun w hw hwv => ?_⟩, rfl⟩
    rcases hm : s.mem w with _ | _
    · rfl
    · exact absurd ((Iso.inSet_iff hs).2 hm) (hmin w ((hst w).2 hw) (by omega))

/-- The first `call nextelement` (index 513, `.rel (-14028)` from the return address 514). -/
theorem call513_target :
    A049 514 + -14028 = (letI := chunk027_WF; chunk027.toExecutable.addrOf 0) := by
  rw [A049, chunk049_exe, chunk027_exe]
  decide +kernel

/-- The second `call nextelement` (index 532, `.rel (-14099)` from the return address 533). -/
theorem call532_target :
    A049 533 + -14099 = (letI := chunk027_WF; chunk027.toExecutable.addrOf 0) := by
  rw [A049, chunk049_exe, chunk027_exe]
  decide +kernel

/-- After `nextelement` returns: the loop state again. -/
theorem at_of_ret {n : Nat} {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {R' : Mem 64 → Prop} {ra : Int64} {pos : Int} {t s' : MachineData}
    (h : AtNext E st w b R' ra pos t) (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R'))
    (hret : SysV.Ret 0 (WordsAt E.pact (fun _ => w) 1 ⋆ NFr E st b R') ra t s')
    (hdm : s'.dmem = t.dmem) (hrm : s'.rom = t.rom) : At E st w b s' ∧ LevelR15 E s' := by
  obtain ⟨hrsp, hdf, ⟨-, -, -, -, -, h15⟩, hm⟩ := hret
  rw [h.rsp] at hrsp hm
  exact ⟨At.mk' (by rw [hrsp]; bv_omega) hdf (by rw [hrm]; exact h.rom)
    (by rw [hdm]; exact h.absent) h.slots h.scal h.act (join_mem hR hm), LevelR15.congr h.lev h15⟩

/-- A `call nextelement` from `refine1` (return address index `k`), through `nextelement`'s
contract. -/
theorem call_next {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (k : Nat) (off : Int64) (pos : Int) {init : MachineState}
    {P : MachineState → Prop}
    (htg : A049 k + off = (letI := chunk027_WF; chunk027.toExecutable.addrOf 0))
    (hpos : -1 ≤ pos) (hpos' : pos < 64) (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R'))
    (hseg : Eventually (step1 denseProg.toExecutable)
      (fun t => t.pc = A049 k + off ∧ AtNext E st w b R' (A049 k) pos t.data) init)
    (hk : ∀ s', At E st w b s' → LevelR15 E s' →
      NextSpec (fun _ => w) 1 pos (s'.regs.rax.toBitVec.setWidth 32).toInt →
      Eventually (step1 denseProg.toExecutable) P ⟨s', A049 k⟩) :
    Eventually (step1 denseProg.toExecutable) P init := by
  rw [htg] at hseg
  refine call_step1 (Q := AtNext E st w b R' (A049 k) pos) (ra := A049 k)
    (Post := fun t d => SysV.Ret 0 (WordsAt E.pact (fun _ => w) 1 ⋆ NFr E st b R') (A049 k) t d ∧
      NextSpec (fun _ => w) 1 pos (d.regs.rax.toBitVec.setWidth 32).toInt ∧ d.dmem = t.dmem ∧
      d.rom = t.rom) hseg
    (fun t h => next_dense _ 1 pos E.pact _ (A049 k) t h.call h.rdi h.rsi h.rdx (Nat.le_refl 1)
      (by decide) hpos hpos')
    (fun _ h => h) fun t s h ⟨hret, hns, hdm, hrm⟩ => ?_
  obtain ⟨ha, hl⟩ := at_of_ret h hR hret hdm hrm
  exact hk s ha hl hns

theorem next_res {n : Nat} {w : BitVec 64} {s : VSet n} (hs : SetRep (fun _ => w) 1 s)
    {q : Option Nat} {r : Int} (h : NextSpec (fun _ => w) 1 (posOf q) r) :
    r = -1 ∨ ∃ v : Nat, r = v ∧ v < n := by
  rcases next_eq hs h with ⟨-, h1⟩ | ⟨v, hv, h2⟩
  · exact .inl h1
  · exact .inr ⟨v, h2, VSet.mem_lt (VSet.nextElem_eq_some_iff.1 hv).1⟩

section G
variable [WellFormedLayout refine1Prog]

/-- `L408fc2` (index 517) to the splitter's test (index 54). -/
theorem blk517 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (h : Pre518 E st w b v s) (hn : n ≤ 64) (hok : E.Ok) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 54 ∧ At E st w b t.data ∧
        LevelR15 E t.data ∧ PickR w v t.data)
      ⟨s, refine1Prog.toExecutable.addrOf 517⟩ :=
  eventually_trans _ _ _ _ (blk518 E st w b s v h hn) fun ⟨d, pc⟩ ⟨hpc, hp⟩ => by
    simp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ (fun _ ⟨a, b, c, d⟩ => ⟨a, b, LevelR15.congr hp.lev c, d⟩)
      (blk521 E st w b d v hp hn hok)

end G

/-- The splitter `pickSplit active hint` found, at index 54 (`PickR`), or none, at the exit. -/
def PickPost {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (t : MachineState) : Prop :=
  (Hex.GraphIso.Nauty.pickSplit st.active st.hint = none ∧ t.pc = A049 538 ∧
      At E st w b t.data ∧ LevelR15 E t.data ∧
      t.data.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells) ∨
    (∃ v, Hex.GraphIso.Nauty.pickSplit st.active st.hint = some v ∧ t.pc = A049 54 ∧
      At E st w b t.data ∧ LevelR15 E t.data ∧ PickR w v t.data)

/-- After the second `nextelement` (index 533), with `hint ∉ active` and nothing after `hint`. -/
theorem after533 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (hok : E.Ok)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hat : At E st w b s) (hlev : LevelR15 E s) (hnc : st.numcells < n)
    (hm : st.active.mem st.hint = false) (hq1 : st.active.nextElem (some st.hint) = none)
    (hns : NextSpec (fun _ => w) 1 (posOf none) (s.regs.rax.toBitVec.setWidth 32).toInt) :
    Eventually (step1 denseProg.toExecutable) (PickPost E st w b) ⟨s, A049 533⟩ := by
  have hn := hok.n64
  have hq := next_eq hat.act hns
  refine eventually_trans _ _ _ _ (lift049 (k := 533)
    (P := fun A t => (∃ v : Nat, (s.regs.rax.toBitVec.setWidth 32).toInt = v ∧ t.pc = A 517 ∧
        Pre518 E st w b v t.data) ∨
      ((s.regs.rax.toBitVec.setWidth 32).toInt = -1 ∧ t.pc = A 538 ∧ At E st w b t.data ∧
        LevelR15 E t.data ∧ t.data.regs.rax.toBitVec = BitVec.ofNat 64 st.numcells))
    (blk533 E st w b R' s _ hat hlev hR hal rfl (next_res hat.act hns) hn (by omega))) ?_
  rintro ⟨d, pc⟩ (⟨v, hv, hpc, hpre⟩ | ⟨hm1, hpc, ha, hl, hrax⟩) <;> simp only at hpc <;> subst hpc
  · have hne : st.active.nextElem none = some v := by
      rcases hq with ⟨-, h⟩ | ⟨v', h1, h2⟩
      · omega
      · rw [h1]; congr; omega
    exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ =>
      Or.inr ⟨v, by simp [Hex.GraphIso.Nauty.pickSplit, hm, hq1, hne], h1, h2, h3, h4⟩)
      (lift049 (k := 517) (P := fun A t => t.pc = A 54 ∧ At E st w b t.data ∧
        LevelR15 E t.data ∧ PickR w v t.data) (blk517 E st w b d v hpre hn hok))
  · have hne : st.active.nextElem none = none := by
      rcases hq with ⟨h, -⟩ | ⟨v', -, h2⟩
      · exact h
      · omega
    exact .done _ (Or.inl ⟨by simp [Hex.GraphIso.Nauty.pickSplit, hm, hq1, hne], rfl, ha, hl,
      hrax⟩)

/-- **The loop test** (`L4088bf`, index 47, to index 54 or the exit at 538): HexGraphIso's
`pickSplit active hint`, with `nextelement` through its contract. -/
theorem pick_dense {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (R' : Mem 64 → Prop) (s : MachineData) (hok : E.Ok)
    (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hat : At E st w b s) (hlev : LevelR15 E s) (hinv : StInv n E.level st)
    (hnc : st.numcells < n) (hrax : s.regs.rax.toBitVec = bitAt st.hint) :
    Eventually (step1 denseProg.toExecutable) (PickPost E st w b) ⟨s, A049 47⟩ := by
  have hn := hok.n64
  have hh := hinv.hint
  refine eventually_trans _ _ _ _ (lift049 (k := 47)
    (P := fun A t => (t.pc = A 54 ∧ st.active.mem st.hint = true ∧
        At E st w b t.data ∧ t.data.regs.r15 = s.regs.r15 ∧ PickR w st.hint t.data) ∨
      (t.pc = A 509 ∧ st.active.mem st.hint = false ∧
        At E st w b t.data ∧ t.data.regs.r15 = s.regs.r15 ∧
        t.data.regs.rcx.toBitVec = BitVec.ofNat 64 st.hint))
    (blkA E st w b s hat hh hn hrax)) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hm, ha, h15, hpk⟩ | ⟨hpc, hm, ha, h15, hrcx⟩) <;> simp only at hpc <;>
    subst hpc
  · exact .done _ (Or.inr ⟨st.hint, by simp [Hex.GraphIso.Nauty.pickSplit, hm], rfl, ha,
      LevelR15.congr hlev h15, hpk⟩)
  have hl := LevelR15.congr hlev h15
  refine call_next E st w b R' 514 (-14028) st.hint call513_target (by omega) (by omega) hR
    (lift049 (k := 509) (P := fun A t => t.pc = A 514 + -14028 ∧
      AtNext E st w b R' (A 514) st.hint t.data)
      (blk509 E st w b R' d st.hint ha hl hR hal hrcx (by omega))) fun s1 ha1 hl1 hns => ?_
  have hq := next_eq (q := some st.hint) ha1.act hns
  refine eventually_trans _ _ _ _ (lift049 (k := 514)
    (P := fun A t => (∃ v : Nat, (s1.regs.rax.toBitVec.setWidth 32).toInt = v ∧ t.pc = A 517 ∧
        Pre518 E st w b v t.data) ∨
      ((s1.regs.rax.toBitVec.setWidth 32).toInt = -1 ∧ t.pc = A 528 ∧ At E st w b t.data ∧
        LevelR15 E t.data))
    (blk514 E st w b R' s1 _ ha1 hl1 hR hal rfl (next_res (q := some st.hint) ha1.act hns) hn)) ?_
  rintro ⟨d2, pc2⟩ (⟨v, hv, hpc, hpre⟩ | ⟨hm1, hpc, ha2, hl2⟩) <;> simp only at hpc <;> subst hpc
  · have hne : st.active.nextElem (some st.hint) = some v := by
      rcases hq with ⟨-, h⟩ | ⟨v', h1, h2⟩
      · omega
      · rw [h1]; congr; omega
    exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ =>
      Or.inr ⟨v, by simp [Hex.GraphIso.Nauty.pickSplit, hm, hne], h1, h2, h3, h4⟩)
      (lift049 (k := 517) (P := fun A t => t.pc = A 54 ∧ At E st w b t.data ∧
        LevelR15 E t.data ∧ PickR w v t.data) (blk517 E st w b d2 v hpre hn hok))
  · have hq1 : st.active.nextElem (some st.hint) = none := by
      rcases hq with ⟨h, -⟩ | ⟨v', -, h2⟩
      · exact h
      · omega
    refine call_next E st w b R' 533 (-14099) (-1) call532_target (by omega) (by omega) hR
      (lift049 (k := 528) (P := fun A t => t.pc = A 533 + -14099 ∧
        AtNext E st w b R' (A 533) (-1) t.data)
        (blk528 E st w b R' d2 ha2 hl2 hR hal)) fun s3 ha3 hl3 hns3 => ?_
    exact after533 E st w b R' s3 hok hR hal ha3 hl3 hnc hm hq1 hns3

/-- What the splitter's cell is: trivial (index 389) or not (index 81). -/
def SplitPost {n : Nat} (E : Env n) (st : RefineSt n) (v : Nat) (A : Nat → Int64)
    (t : MachineState) : Prop :=
  (st.ptn[v]! ≤ E.level ∧ t.pc = A 389 ∧ TrivEntry E (stS st v v) v t.data) ∨
    (E.level < st.ptn[v]! ∧ t.pc = A 81 ∧
      NtEntry E (stS st v (Hex.GraphIso.Nauty.cellEnd st.ptn E.level v)) v
        (Hex.GraphIso.Nauty.cellEnd st.ptn E.level v) t.data)

section G
variable [WellFormedLayout refine1Prog]

/-- From the splitter's test (index 54) to the pass for its cell. -/
theorem blkS {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (v : Nat) (hok : E.Ok) (hat : At E st w b s) (hlev : LevelR15 E s)
    (hpk : PickR w v s) (hv : v < n) (hinv : StInv n E.level st) (hnc : st.numcells < n) :
    Eventually (step1 refine1Prog.toExecutable)
      (SplitPost E st v fun j => refine1Prog.toExecutable.addrOf j)
      ⟨s, refine1Prog.toExecutable.addrOf 54⟩ := by
  have hn := hok.n64
  refine eventually_trans _ _ _ _ (blkD1 E st w b s v hat hpk hv hn hlev hinv hok.levlt) ?_
  rintro ⟨d, pc⟩ ⟨hpc, hd⟩
  simp only at hpc; subst hpc
  rcases Nat.lt_or_ge E.level st.ptn[v]! with hpv | hpv
  · refine eventually_trans _ _ _ _ (blkN0 E st w b d v hd hv hn hpv hinv hok.levlt) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc, j, hce, hvj, hjn, hsm, hrax, hrsi⟩
    simp only at hpc; subst hpc
    have hce' : Hex.GraphIso.Nauty.cellEnd st.ptn E.level v = j := hce
    refine eventually_weaken _ _ _ _ (fun t ⟨h1, h2⟩ => Or.inr ⟨hpv, h1, by rw [hce']; exact h2⟩)
      (blkX E st w b d d2 v j hd hsm hn hvj hjn hce' hrax hrsi hinv hnc)
  · exact eventually_weaken _ _ _ _ (fun t ⟨h1, h2⟩ => Or.inl ⟨hpv, h1, h2⟩)
      (blkT E st w b d v hd hv hn hpv hinv hnc)

end G

theorem pickSplit_mem {n : Nat} {a : VSet n} {h v : Nat}
    (hp : Hex.GraphIso.Nauty.pickSplit a h = some v) : a.mem v = true := by
  unfold Hex.GraphIso.Nauty.pickSplit at hp
  split at hp
  · cases hp; assumption
  · split at hp
    · cases hp; exact (VSet.nextElem_eq_some_iff.1 (by assumption)).1
    · exact (VSet.nextElem_eq_some_iff.1 hp).1

/-- **The loop body's head**, from `L4088bf` (index 47) in the dense program: no splitter
(`pickSplit = none`) and the exit, or the splitter `v` and the pass for its cell. -/
theorem head_dense {n : Nat} (E : Env n) (st : RefineSt n) (R' : Mem 64 → Prop) (s : MachineData)
    (hok : E.Ok) (hR : E.Rest = (Owned 8 (E.a - 8#64) ⋆ R')) (hal : E.r.toNat % 16 = 8)
    (hh : Head E st s) :
    Eventually (step1 denseProg.toExecutable)
      (fun t => (Hex.GraphIso.Nauty.pickSplit st.active st.hint = none ∧ t.pc = A049 538 ∧
          ExitPt E st t.data) ∨
        (∃ v, Hex.GraphIso.Nauty.pickSplit st.active st.hint = some v ∧ SplitPost E st v A049 t))
      ⟨s, A049 47⟩ := by
  obtain ⟨w, b, hat, hlev, hinv, hnc, hrax⟩ := hh
  refine eventually_trans _ _ _ _ (pick_dense E st w b R' s hok hR hal hat hlev hinv hnc hrax) ?_
  rintro ⟨d, pc⟩ (⟨hp, hpc, ha, -, hrx⟩ | ⟨v, hp, hpc, ha, hl, hpk⟩) <;> simp only at hpc <;>
    subst hpc
  · exact .done _ (Or.inl ⟨hp, rfl, w, b, ha, hinv, hrx⟩)
  · have hv := VSet.mem_lt (pickSplit_mem hp)
    exact eventually_weaken _ _ _ _ (fun _ h => Or.inr ⟨v, hp, h⟩)
      (lift049 (k := 54) (P := fun A t => SplitPost E st v A t)
        (blkS E st w b d v hok ha hl hpk hv hinv hnc))

end Track4.Fn.Refine1
