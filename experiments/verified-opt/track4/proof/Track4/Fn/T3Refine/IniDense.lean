import Track4.Fn.T3Refine.IniCell
import Track4.Fn.T3Refine.Ini4Loop
import Track4.Fn.T3Refine.Lift54

/-!
# D15-IU: the list build `.Linit` .. `.Linit_done` in the dense program (`ini_dense`)

Since D15-IU, `.Linit` is `jmp t3_ini`: the build runs `t3_refine` (`chunk054`, layout `L54`)
and `t3_ini` (`t3iniProg`, layout `LI`) in turn. `ini_dense` is stated over the dense program
with `IniLink` (the three jumps between the two chunks and `t3_ini`'s lift), by strong induction
on `n - cell1`: `.Linit`'s `jmp` to `t3_ini`, `iu_loop`, then either `jmp .Linit_done` (the rest
are singletons: `buildE_skip`, `ini_buildE_ge`) or `jmp .Linit_ns` at the next nonsingleton cell
(`buildE_skip`, `ini_cellStep`) and back to `.Linit`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

/-- The links between `t3_refine` and `t3_ini` in the dense image, for a layout `LI` of
`t3iniProg`. -/
structure IniLink (LI : WellFormedLayout t3iniProg) : Prop where
  lift : ∀ {post : MachineState → Prop} {init : MachineState},
    (letI := LI; Eventually (step1 t3iniProg.toExecutable) post init) →
    Eventually (step1 denseProg.toExecutable) post init
  jin : ∀ d : MachineData, Eventually (step1 denseProg.toExecutable)
    (fun st => st.data = d ∧ st.pc = @iA LI 0) ⟨d, dA3 kInit⟩
  jns : @iA LI 22 + -8169 = dA3 kInitScan
  jdone : @iA LI 31 + -8151 = dA3 kInitDone
  aScan : @tA L54 kInitScan = dA3 kInitScan
  aInit : @tA L54 kInit = dA3 kInit

/-- The post of the build from `cell1`, `prev` with fuel `k`, in the dense program. -/
abbrev IniPostD (t : MachineData) (P : TP) (s : St) (k cell1 prev : Nat) (st : MachineState) : Prop :=
  st.pc = dA3 kInitDone ∧
    ∃ fr', At t P { s with count := buildE P.par s.ptn k cell1 prev s.count } fr' st.data ∧
      MapT P st.data ∧ st.data.regs.r8.toBitVec = P.pnc

theorem ini_dense {LI : WellFormedLayout t3iniProg} (hL : IniLink LI) (t : MachineData) (P : TP)
    (hP : Fx P) : ∀ (m : Nat) (s : St) (fr : SF → Int) (d : MachineData) (k cell1 prev : Nat),
    P.n - cell1 = m → At t P s fr d → MapT P d → (∀ i < P.n, I32 (s.ptn i)) →
    s.ptn (P.n - 1) ≤ P.level → cell1 ≤ P.n → prev < P.n → P.n - cell1 ≤ k →
    d.regs.rax.toBitVec = BitVec.ofNat 64 cell1 → d.regs.rdx.toBitVec = BitVec.ofNat 64 prev →
    d.regs.r8.toBitVec = P.pnc →
    Eventually (step1 denseProg.toExecutable) (IniPostD t P s k cell1 prev) ⟨d, dA3 kInit⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro s fr d k cell1 prev hm ha hmt hpI hlast hc hp hk hax hdx h8
  refine eventually_trans _ _ _ _ (hL.jin d) ?_
  rintro ⟨d1, pc1⟩ ⟨rfl, hpc⟩
  obtain rfl : pc1 = @iA LI 0 := hpc
  refine eventually_trans _ _ _ _
    (hL.lift (@iu_loop LI t P s fr hP hpI (P.n - cell1) cell1 d1 rfl hc ha hmt hax).2) ?_
  rintro ⟨d2, pc2⟩ ⟨c', h1, h2, hle, hk2, hax2, hcase⟩
  have hsk := buildE_skip P s.ptn prev s.count (c' - cell1) k cell1 (by omega)
    (fun j hj1 hj2 => hle j hj1 (by omega)) hk
  rw [show cell1 + (c' - cell1) = c' by omega] at hsk
  have ha2 : At t P s fr d2 := hk2.at ha
  have hm2 : MapT P d2 := hk2.mapT hmt
  rcases hcase with ⟨hc', hpt, hpc⟩ | ⟨rfl, hpc⟩
  · -- `jmp .Linit_ns` at the nonsingleton cell `c'`
    simp only at hpc
    rw [hL.jns, ← hL.aScan] at hpc
    subst hpc
    obtain ⟨k', hk'⟩ : ∃ k', k - (c' - cell1) = k' + 1 := ⟨k - (c' - cell1) - 1, by omega⟩
    refine eventually_trans _ _ _ _ (lift54 (@ini_cellStep L54 t P hP s fr d2 k' c' prev ha2 hm2 hpI
      hlast hc' hp hpt hax2 (by rw [hk2.rdx]; exact hdx) (by rw [hk2.r8]; exact h8))) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, cell2, prev', count', fr3, hc12, hc2n, hp', hb, ha3, hm3, hax3, hdx3, h83⟩
    simp only at hpc3
    rw [hL.aInit] at hpc3
    subst hpc3
    have := ih (P.n - (cell2 + 1)) (by omega) { s with count := count' } fr3 d3 k' (cell2 + 1) prev'
      rfl ha3 hm3 hpI hlast (by omega) hp' (by omega) hax3 hdx3 h83
    refine eventually_weaken _ _ _ _ ?_ this
    rintro st ⟨hst1, fr', hst2, hst3, hst4⟩
    refine ⟨hst1, fr', ?_, hst3, hst4⟩
    rw [hsk, hk', hb]; exact hst2
  · -- `jmp .Linit_done`: the rest are singletons
    simp only at hpc
    rw [hL.jdone] at hpc
    subst hpc
    refine .done _ ⟨rfl, fr, ?_, hm2, by rw [hk2.r8]; exact h8⟩
    rw [hsk, @ini_buildE_ge L54 P s.ptn _ P.n prev s.count (Nat.le_refl _)]
    exact ha2

/-- **`kPush` to `.Lmain`** with `initSE P s`, in the dense program (D15-IU: `SegStartE` with the
list build through `t3_ini`). -/
def SegStartD : Prop :=
  ∀ (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData),
    Fx P → Agree t d → t.regs.rsp.toBitVec = P.r → t.df = false →
    t.regs.rdi.toBitVec = P.g → t.regs.rsi.toBitVec = P.pl → t.regs.rdx.toBitVec = P.pp →
    t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level → t.regs.r8.toBitVec = P.pnc →
    t.regs.r9.toBitVec = P.pcnt → (d.dmem =⋆ Body P s fr) →
    (∀ i < P.n, I32 (s.ptn i)) → s.ptn (P.n - 1) ≤ P.level →
    0 ≤ s.numcells → s.numcells < 2147483648 →
    Eventually (step1 denseProg.toExecutable)
      (fun st => st.pc = dA3 kMain ∧ AtT t P (initSE P s) st.data)
      ⟨d, dA3 kPush⟩

/-- `SegStartD` from the links: `seg_pro`, `ini_dense` (fuel `n`), `seg_initDone`. -/
theorem seg_startD_of {LI : WellFormedLayout t3iniProg} (hL : IniLink LI)
    (aPush : @tA L54 kPush = dA3 kPush) (aDone : @tA L54 kInitDone = dA3 kInitDone)
    (aMain : @tA L54 kMain = dA3 kMain) : SegStartD := by
  intro t P s fr d hP ha hr hdf hdi hsi hdx hcx hr8 hr9 hm hpI hlast hnc0 hnc1
  have h1 := lift54 (@seg_pro L54 t P s fr d hP ha hr hdf hdi hsi hdx hcx hr8 hr9 hm)
  rw [aPush] at h1
  refine eventually_trans _ _ _ _ h1 ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, fr1, ha1, hm1, hax1, hdx1, h81⟩
  simp only at hpc
  rw [hL.aInit] at hpc
  subst hpc
  refine eventually_trans _ _ _ _ (ini_dense hL t P hP (P.n - 0) _ fr1 d1 P.n 0 0 rfl ha1 hm1 hpI
    hlast (Nat.zero_le _) hP.n0 (by omega) hax1 hdx1 h81) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, fr2, ha2, hm2, h82⟩
  simp only at hpc
  rw [← aDone] at hpc
  subst hpc
  have h3 := lift54 (@seg_initDone L54 t P _ fr2 d2 ha2 hm2 h82 hnc0 hnc1)
  rw [aMain] at h3
  exact h3

end Track3.Refine
