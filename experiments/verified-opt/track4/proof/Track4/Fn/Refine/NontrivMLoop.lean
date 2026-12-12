import Track4.Fn.Refine.NontrivMember
import Track4.Fn.Refine.NontrivModel

/-!
# The nontrivial pass: the member loop `L4080c0`

By induction on the members left: after members `0..k` of the cell `[c1, e]` (counts `cs`),
`count[c1 + o] = cs[o]` for `o ≤ k`, the window `[pmin cs k, pmax cs k]` in `r12d`/`ecx` with
`bucket[x] = pmult cs k x` on it, `r14 = &lab[c1 + k + 1]` and `0x10 = &count[c1 + k + 1]`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)
open NautyVerified.Spec (SetRep pmin pmax pmult)

/-- The member loop's invariant after members `0..k`. -/
structure MLI (t : MachineData) (P : RP) (V0 : BV) (cs : List Nat) (c1 k : Nat) (V : BV)
    (s : MachineData) : Prop where
  mach : Mach t P s
  mem : s.dmem =⋆ Body P V
  lab : V.lab = V0.lab
  ptn : V.ptn = V0.ptn
  nc : V.nc = V0.nc
  aw : V.aw = V0.aw
  ws : V.ws = V0.ws
  wp : V.wp = V0.wp
  fr : ∀ r, r ≠ .s10 → r ≠ .s1c → r ≠ .s20 → r ≠ .s24 → V.fr r = V0.fr r
  s10 : BitVec.ofInt 64 (V.fr .s10) = cellAddr 4 P.pcnt (c1 + k + 1)
  cnt : ∀ o ≤ k, V.cnt (c1 + o) = (cs[o]! : Int)
  bk : ∀ x, pmin cs k ≤ x → x ≤ pmax cs k → V.bk x = (pmult cs k x : Int)
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 (pmin cs k)
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 (pmax cs k)
  r14 : s.regs.r14.toBitVec = cellAddr 4 P.pl (c1 + k + 1)
  r13 : s.regs.r13.toBitVec = P.pS
  r15 : s.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 (P.M - 1)

/-- The constant facts the member loop needs: the counts `cs` are the members' neighbour counts
in the splitter set `W` (`V0.ws`), the frame's constant slots. -/
structure MLC (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : Hex.GraphIso.Nauty.VSet P.n)
    (L : Array Nat) (V0 : BV) (cs : List Nat) (c1 e : Nat) : Prop where
  hF : Fixed t P ctx
  len : cs.length = e + 1 - c1
  cs : ∀ o, o < e + 1 - c1 → cs[o]! = W.cardInter ctx.g[L[c1 + o]!]!
  lab : ∀ i < P.n, V0.lab i = (L[i]! : Int)
  labS : ∀ i < P.n, L[i]! < P.n
  ws : SetRep V0.ws P.M W
  c1e : c1 < e
  en : e < P.n
  f28 : BitVec.ofInt 64 (V0.fr .s28) = BitVec.ofNat 64 (8 * P.M)
  f30 : BitVec.ofInt 64 (V0.fr .s30) = P.g
  f08 : BitVec.ofInt 64 (V0.fr .s08) = P.pB
  f38 : BitVec.ofInt 64 (V0.fr .s38) = cellAddr 4 P.pl (e + 1)

theorem nt_cs_le {t : MachineData} {P : RP} {ctx : Hex.GraphIso.Nauty.Ctx P.n} {W : Hex.GraphIso.Nauty.VSet P.n}
    {L : Array Nat} {V0 : BV} {cs : List Nat} {c1 e : Nat} (hC : MLC t P ctx W L V0 cs c1 e)
    (o : Nat) : cs[o]! ≤ P.n := by
  by_cases ho : o < e + 1 - c1
  · rw [hC.cs o ho]; exact nt_cardInter_le _ _
  · rw [getElem!_neg cs o (by rw [hC.len]; omega)]; simp

/-- **The member loop**, from member `c1 + k + 1` to the loop's exit `L4081cb`. -/
theorem nt_mloop (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n)
    (W : Hex.GraphIso.Nauty.VSet P.n) (L : Array Nat) (V0 : BV) (cs : List Nat) (c1 e : Nat)
    (hC : MLC t P ctx W L V0 cs c1 e) :
    ∀ d k (V : BV) (s : MachineData), e - (c1 + k + 1) = d → c1 + k + 1 ≤ e →
      MLI t P V0 cs c1 k V s →
      Eventually (step1 denseProg.toExecutable)
        (fun st' => st'.pc = dA 295 ∧ ∃ V', MLI t P V0 cs c1 (e - c1) V' st'.data)
        ⟨s, dA 217⟩ := by
  have hF := hC.hF
  have hal : P.r.toNat % 16 = 8 := by
    have := hF.al; rw [hF.r]; exact this
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro k V s hd hk hI
  have hkl : k + 1 < cs.length := by rw [hC.len]; omega
  have hvn := hC.labS (c1 + k + 1) (by have := hC.en; omega)
  have hcnt : ntSum (fun u => P.gw (P.M * L[c1 + k + 1]! + u)) V.ws P.M = cs[k + 1]! := by
    rw [hI.ws, nt_ntSum_count ctx P.gw V0.ws W _ (hF.rows _ hvn) hC.ws,
      hC.cs (k + 1) (by omega), Nat.add_assoc]
  have hlh : pmin cs k ≤ pmax cs k := NautyVerified.Spec.pmin_le_pmax (by omega)
  have hhi : pmax cs k ≤ P.n :=
    NautyVerified.Spec.pmax_le (fun o => nt_cs_le hC o) (by omega)
  have hnlt := hF.nlt
  refine eventually_trans _ _ _ _ (nt_member P V (cs[k + 1]!) (pmin cs k) (pmax cs k) (c1 + k + 1) e
    (L[c1 + k + 1]!) s hal hI.mach.df hI.mem hI.mach.absent hI.mach.rsp hF.nlt hF.M0 hF.Mlt hk hC.en
    (by rw [hI.lab]; exact hC.lab _ (by have := hC.en; omega)) hvn
    (by rw [hI.fr .s28 (by decide) (by decide) (by decide) (by decide)]; exact hC.f28)
    (by rw [hI.fr .s30 (by decide) (by decide) (by decide) (by decide)]; exact hC.f30)
    (by rw [hI.fr .s08 (by decide) (by decide) (by decide) (by decide)]; exact hC.f08)
    hI.s10
    (by rw [hI.fr .s38 (by decide) (by decide) (by decide) (by decide)]; exact hC.f38)
    hI.r14 hI.r13 hI.r15 hI.r12 hI.rcx hlh hhi hcnt (nt_cs_le hC _)
    (fun h1 h2 => ⟨pmult cs k cs[k + 1]!, hI.bk _ h1 h2, by
      have := NautyVerified.Spec.pmult_le (cs := cs) k (cs[k + 1]!); have := hC.en; omega⟩)) ?_
  rintro ⟨d1, pc1⟩ ⟨V', hmv, hnl, hend⟩
  have hI' : MLI t P V0 cs c1 (k + 1) V' d1 := by
    refine ⟨⟨hnl.rsp, by rw [hnl.df, hI.mach.df], by rw [hnl.rom, hI.mach.rom], hnl.abs⟩, hnl.mem,
      by rw [hmv.lab, hI.lab], by rw [hmv.ptn, hI.ptn], by rw [hmv.nc, hI.nc], by rw [hmv.aw, hI.aw],
      by rw [hmv.ws, hI.ws], by rw [hmv.wp, hI.wp],
      fun r a b c' d' => by rw [hmv.fr r a b c' d', hI.fr r a b c' d'],
      by rw [hmv.s10, show c1 + (k + 1) + 1 = c1 + k + 1 + 1 by omega], ?_, ?_, ?_, ?_, by rw [hnl.r14, show c1 + (k + 1) + 1 = c1 + k + 1 + 1 by omega], hnl.r13, hnl.r15⟩
    · intro o ho
      rw [hmv.cnt]
      by_cases h : o = k + 1
      · subst h; simp only [upd]; rw [if_pos (by omega)]
      · simp only [upd]
        rw [if_neg (by omega)]
        exact hI.cnt o (by omega)
    · intro x h1 h2
      rw [hmv.bk]
      exact nt_bucket_step hkl _ hI.bk _
        (fun v a b c' => by
          simp only [ntZ]
          rw [NautyVerified.Spec.pmin_succ hkl] at a
          rw [NautyVerified.Spec.pmax_succ hkl] at b
          rw [if_pos (by omega)])
        (fun v a b => by simp only [ntZ]; rw [if_neg (by omega)]) x h1 h2
    · rw [hnl.r12, NautyVerified.Spec.pmin_succ hkl]
    · rw [hnl.rcx, NautyVerified.Spec.pmax_succ hkl]
  rcases hend with ⟨hpc, hlt⟩ | ⟨hpc, hge⟩
  · obtain rfl : pc1 = dA 217 := hpc
    exact ih (e - (c1 + (k + 1) + 1)) (by omega) (k + 1) V' d1 rfl (by omega) hI'
  · obtain rfl : pc1 = dA 295 := hpc
    have hk' : e - c1 = k + 1 := by omega
    rw [hk']
    exact .done _ ⟨rfl, V', hI'⟩

end Track4.Fn.RefineP
