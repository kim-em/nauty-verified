import Track4.Fn.T3Refine.PlumbDefs
import Track4.Lib.Refine

/-!
# Plumbing: `t3_refine`'s contract from its entry guard, the old `refine` and the fast path

`t3_refine` starts with a guard: if naugraph.c's `DYNALLSTAT` sizes are too small
(`¬ GuardOk`), it tail-jumps to the old `refine` at `0x407d10`, having changed only `rax`,
`r10`, `r11` and the flags; otherwise it continues at its fast path (`fast`). This file proves
`RefineC.RefineContract` at the new entry from

* `hguard`: the guard, as an `Eventually` of the dense image's Kraken semantics from the new
  entry, ending at the old entry or at `fast` (with `GuardMem`), in a state that `Agree`s with
  the entry state;
* `hold`: the old `refine`'s `RefineContract` at `0x407d10` (track 4's `dense_refine_spec`);
* `hfast`: `FastContract` at `fast`: `RefineContract`'s pre with `GuardMem`, and its post.

Both branches are covered: the guard's post is a disjunction and each disjunct has a contract.
-/

namespace Track3.Refine

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 Track4.Dense Track4.NautyState Track4.RefineC
open Hex.GraphIso.Nauty (VSet)
open Std.ExtHashMap

/-- The old `refine`'s entry (track 4's `refineA`, `chunk048`). -/
abbrev oldRefineA : Int := 0x407d10

/-- **The dispatch condition**, on naugraph.c's statics `b` (`NaugraphAt`'s fields):
`workperm_sz ≥ n`, `bucket_sz ≥ n + 2`, `workset_sz ≥ M`. -/
def GuardOk (n M : Nat) (b : NaugraphF → Int) : Prop :=
  (n : Int) ≤ b .workpermSz ∧ (n : Int) + 2 ≤ b .bucketSz ∧ (M : Int) ≤ b .worksetSz

instance (n M : Nat) (b : NaugraphF → Int) : Decidable (GuardOk n M b) := by
  unfold GuardOk; infer_instance

section
variable (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
  (gw : Nat → BitVec 64) (M : Nat) (pl pp : BitVec 64) (level : Nat)
  (pnc pcnt pact pcode : BitVec 64) (lab ptn : Array Nat) (active : VSet n) (numcells : Nat)
  (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)

/-- `RefineContract`'s precondition. -/
def RefPre (t : MachineData) : Prop :=
  SysV.Call d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
      (RefineMem ctx g gw M pl pp pnc pcnt pact (initSt lab ptn active numcells) dnSz dn ⋆
        Owned 4 pcode ⋆ Heap ⋆ R)) ra t ∧
    t.regs.rdi.toBitVec = g ∧ t.regs.rsi.toBitVec = pl ∧ t.regs.rdx.toBitVec = pp ∧
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level ∧
    t.regs.r8.toBitVec = pnc ∧ t.regs.r9.toBitVec = pcnt ∧
    t.rom = denseImage.romMem ∧ Absent 0x40dba0#64 512 t.dmem ∧
    RefinePre n M level lab ptn numcells

/-- `RefineContract`'s postcondition. -/
def RefPost (os : OS) (t : MachineData) (os' : OS) (s : MachineData) : Prop :=
  let r := Hex.GraphIso.Nauty.refine ctx level lab ptn active numcells
  os' = os ∧
  SysV.Ret d (StackArgs t.regs.rsp.toBitVec pact pcode M n ⋆
    (RefineMem ctx g gw M pl pp pnc pcnt pact r dnSz dn ⋆
      cell 4 pcode r.longcode ⋆ Heap ⋆ Track4.Junk ⋆ R)) ra t s

theorem refineContract_eq (entry : Int64) :
    RefineContract entry d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
      dnSz dn R ra =
    ProcSpec denseImage entry ra
      (fun _ t => RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
        dnSz dn R ra t)
      (RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
        ra) := rfl

/-- **The fast path's contract** at `fast`: `RefineContract` with the dispatch condition
(`GuardMem`, read from memory) added to the precondition. -/
def FastContract (fast : Int64) : Prop :=
  ProcSpec denseImage fast ra
    (fun _ t => RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
      dnSz dn R ra t ∧ GuardMem n M t.dmem)
    (RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra)

variable {d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra}

theorem RefPre.agree {t s : MachineData} (h : Agree t s)
    (hp : RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
      ra t) :
    RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra s := by
  obtain ⟨⟨hal, hdf, hm⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9⟩ <;>
    simp only [EntryAligned, h.rsp, h.df, h.dmem, h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9,
      h.rom] <;> assumption

theorem RefPost.agree {t t' : MachineData} (h : Agree t t') {os os' : OS} {s : MachineData}
    (hp : RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R
      ra os t' os' s) :
    RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
      os t os' s := by
  obtain ⟨hos, hrsp, hdf, ⟨hbx, hbp, h12, h13, h14, h15⟩, hm⟩ := hp
  refine ⟨hos, ?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hrsp, h.rsp]
  · rw [hbx, h.rbx]
  · rw [hbp, h.rbp]
  · rw [h12, h.r12]
  · rw [h13, h.r13]
  · rw [h14, h.r14]
  · rw [h15, h.r15]
  · rw [h.rsp] at hm; exact hm

/-- **`RefineContract` at the new entry from the guard, the old `refine` and the fast path.** -/
theorem contract_of_guard (entry fast : Int64)
    (hguard : ∀ t, RefPre d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
        dnSz dn R ra t →
      Eventually (step1 denseImage.exe)
        (fun st => Agree t st.data ∧
          (st.pc = Int64.ofInt oldRefineA ∨ (st.pc = fast ∧ GuardMem n M st.data.dmem)))
        ⟨t, entry⟩)
    (hold : RefineContract (Int64.ofInt oldRefineA) d ctx g gw M pl pp level pnc pcnt pact pcode
      lab ptn active numcells dnSz dn R ra)
    (hfast : FastContract d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
      dnSz dn R ra fast) :
    RefineContract entry d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells
      dnSz dn R ra := by
  rw [refineContract_eq] at hold ⊢
  intro os t hpre
  refine lift (hguard t hpre) fun ⟨s, pc⟩ ⟨hag, hbr⟩ => ?_
  have hpre' := RefPre.agree hag hpre
  have k : ∀ σ : Proc, (σ.exit = none ∧ σ.m.pc = ra ∧
      RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
        os s σ.os σ.m.data) →
      (σ.exit = none ∧ σ.m.pc = ra ∧
      RefPost d ctx g gw M pl pp level pnc pcnt pact pcode lab ptn active numcells dnSz dn R ra
        os t σ.os σ.m.data) :=
    fun σ ⟨h1, h2, h3⟩ => ⟨h1, h2, RefPost.agree hag h3⟩
  rcases hbr with hpc | ⟨hpc, hg⟩
  · simp only at hpc; subst hpc
    exact eventually_weaken _ _ _ _ k (hold os s hpre')
  · simp only at hpc hg; subst hpc
    exact eventually_weaken _ _ _ _ k (hfast os s ⟨hpre', hg⟩)

end

/-- The guard's memory reading is `GuardOk` of the statics `NaugraphAt` holds. -/
theorem guardOk_of_mem {n M : Nat} {b : NaugraphF → Int} {F : Mem 64 → Prop} {m : Mem 64}
    (h : m =⋆ naugraphR.At b ⋆ F) (hwp : 0 ≤ b .workpermSz ∧ b .workpermSz < 2 ^ 64)
    (hbk : 0 ≤ b .bucketSz ∧ b .bucketSz < 2 ^ 64) (hws : 0 ≤ b .worksetSz ∧ b .worksetSz < 2 ^ 64)
    (hg : GuardMem n M m) : GuardOk n M b := by
  obtain ⟨wp, bk, ws, h1, h2, h3, h4, h5, h6⟩ := hg
  have e1 := naugraphR.loadInt h .workpermSz (by decide)
  have e2 := naugraphR.loadInt h .bucketSz (by decide)
  have e3 := naugraphR.loadInt h .worksetSz (by decide)
  have a1 : naugraphR.addr .workpermSz = workpermSzA := by decide
  have a2 : naugraphR.addr .bucketSz = bucketSzA := by decide
  have a3 : naugraphR.addr .worksetSz = worksetSzA := by decide
  rw [a1, show naugraphR.width .workpermSz = 8 from rfl, h1, ofBytes_toBytes] at e1
  rw [a2, show naugraphR.width .bucketSz = 8 from rfl, h2, ofBytes_toBytes] at e2
  rw [a3, show naugraphR.width .worksetSz = 8 from rfl, h3, ofBytes_toBytes] at e3
  simp only [Option.some.injEq, Int.take] at e1 e2 e3
  rw [Int.emod_eq_of_lt hwp.1 (by simpa using hwp.2)] at e1
  rw [Int.emod_eq_of_lt hbk.1 (by simpa using hbk.2)] at e2
  rw [Int.emod_eq_of_lt hws.1 (by simpa using hws.2)] at e3
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem pr_foc' {C F : Mem 64 → Prop} {m : Mem 64} {G : Prop} (h : m =⋆ C ⋆ F)
    (k : (m =⋆ C ⋆ F) → G) : G := k h

/-! ## Values -/

theorem toBytes8_ofInt (x : Int) : Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8 x, ← Int.toBytes_emod 8 (BitVec.ofInt 64 x).toInt]
  congr 1
  simp only [Int.take, BitVec.toInt_ofInt, show (8 * 8 : Nat) = 64 from rfl]
  exact Int.bmod_emod

theorem toInt_emod_toNat (x : BitVec 64) : x.toInt % 2 ^ 64 = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem sx_toNat (n : Nat) (hn : n < 2 ^ 31) (v : BitVec 64)
    (hv : v.setWidth 32 = BitVec.ofInt 32 (n : Int)) :
    (BitVec.signExtend 64 (v.setWidth 32)).toNat = n := by
  rw [hv, BitVec.ofInt_natCast]
  have h1 : (BitVec.signExtend 64 (BitVec.ofNat 32 n)).toInt = n := by
    rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.toInt_eq_toNat_cond] at h1
  split at h1 <;> omega

theorem ofInt_toNat_of (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    ((BitVec.ofInt 64 x).toNat : Int) = x := by
  rw [BitVec.toNat_ofInt]; omega

/-! ## What the guard reads, from `RefineContract`'s precondition -/

theorem dyn_cap {k : Nat} {cap p : Int} {m : Mem 64} (h : DynBlock k cap p m) (hk : 0 < k) :
    0 ≤ cap ∧ cap < 2 ^ 64 := by
  obtain ⟨h0, h1, -⟩ := h
  refine ⟨h0, ?_⟩
  rcases h1 with h1 | ⟨h2, h3⟩
  · omega
  · have : cap.toNat ≤ k * cap.toNat := Nat.le_mul_of_pos_left _ hk
    omega

/-- The cells the guard reads, with the statics' bounds. -/
theorem guard_cells (d : Nat) {n : Nat} (ctx : Hex.GraphIso.Nauty.Ctx n) (g : BitVec 64)
    (gw : Nat → BitVec 64) (M : Nat) (pl pp pnc pcnt pact pcode : BitVec 64)
    (st : Hex.GraphIso.Nauty.RefineSt n) (dnSz dn : Int) (R : Mem 64 → Prop) (ra : Int64)
    (r : BitVec 64) (m : Mem 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve d r ⋆ (StackArgs r pact pcode M n ⋆
      (RefineMem ctx g gw M pl pp pnc pcnt pact st dnSz dn ⋆ Owned 4 pcode ⋆ Heap ⋆ R)))) :
    ∃ (vn vM : BitVec 64) (nb : NaugraphF → Int),
      vn.setWidth 32 = BitVec.ofInt 32 (n : Int) ∧ vM.setWidth 32 = BitVec.ofInt 32 (M : Int) ∧
      (0 ≤ nb .workpermSz ∧ nb .workpermSz < 2 ^ 64) ∧ (0 ≤ nb .bucketSz ∧ nb .bucketSz < 2 ^ 64) ∧
      (0 ≤ nb .worksetSz ∧ nb .worksetSz < 2 ^ 64) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 32#64)) ⋆ F) ∧
      (∃ F, m =⋆ Eq ((Int.toBytes 8 vM.toInt).At (r + 24#64)) ⋆ F) ∧
      (∃ F, m =⋆ naugraphR.At nb ⋆ F) := by
  unfold StackArgs RefineMem at h
  refine pr_foc' (C := StackInt (r + 32) n) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨vn, hvn, h3⟩, h4⟩ := h1
  have hn : m =⋆ Eq ((Int.toBytes 8 vn.toInt).At (r + 32#64)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := StackInt (r + 24) M) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨vM, hvM, h3⟩, h4⟩ := h1
  have hM : m =⋆ Eq ((Int.toBytes 8 vM.toInt).At (r + 24#64)) ⋆ _ := ⟨m1, m2, hu, hdj, h3, h4⟩
  clear h3 h4 hu hdj
  refine pr_foc' (C := NaugraphAt dnSz dn) (by ecancel) fun h1 => ?_
  obtain ⟨m1, m2, hu, hdj, ⟨nb, -, -, h3⟩, h4⟩ := h1
  have h3' := h3
  obtain ⟨ma, md3, -, -, ⟨mb, md2, -, -, ⟨mc, md1, -, -, hAt, hd1⟩, hd2⟩, hd3⟩ := h3'
  have hW : m =⋆ (naugraphR.At nb ⋆ DynBlock 4 (nb .bucketSz) (nb .bucket) ⋆
      DynBlock 4 (nb .workpermSz) (nb .workperm) ⋆ DynBlock 8 (nb .worksetSz) (nb .workset)) ⋆ _ :=
    ⟨m1, m2, hu, hdj, h3, h4⟩
  refine ⟨vn, vM, nb, hvn, hvM, dyn_cap hd2 (by decide), dyn_cap hd1 (by decide),
    dyn_cap hd3 (by decide), ⟨_, hn⟩, ⟨_, hM⟩, ⟨_, by ecancel⟩⟩


theorem load8 {m : Mem 64} {x : BitVec 64} {a : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 x.toInt).At a) ⋆ F) : m.loadInt a 8 = some (x.toNat : Int) := by
  rw [Mem.loadInt_sep _ _ _ _ m h (Int.toBytes_length _ _) (by decide), ofBytes_toBytes]
  simp only [Int.take, show (8 * 8 : Nat) = 64 from rfl, toInt_emod_toNat]

end Track3.Refine
