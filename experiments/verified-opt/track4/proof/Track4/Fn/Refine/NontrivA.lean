import Track4.Fn.Refine.NontrivInv

/-!
# The nontrivial pass: a cell's head, `L407fa0` to the member loop `L4080c0`

From `NzC` at the cell starting at `c`: a singleton cell goes straight to the cell step (and on to
the next cell or the pass's end); otherwise the `ptn` scan finds the cell's end `e`, the first
member's count is taken (`nt_pop1`) and the member loop's invariant `MLI` holds for `k = 0`.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense
open Track4.NautyState (setF)
open NautyVerified.Spec (SetRep pmin pmax pmult)
open Hex.GraphIso.Nauty (VSet RefineSt nontrivialCell cells cellEnd countsOf)

/-! ## Frame bookkeeping -/

/-- The slots `FrOk` reads. -/
def nzK : RF → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 | .s30 | .s48 | .s60 | .s58 | .sa0 | .s80 | .sb0
  | .s28 | .sb8 => true
  | _ => false

theorem nz_frok {t : MachineData} {P : RP} {fr fr' : RF → Int} (h : FrOk t P fr)
    (e : ∀ r, nzK r = true → fr' r = fr r) : FrOk t P fr' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, c1, c2⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    (first
      | (rw [e .rbx rfl]; assumption) | (rw [e .rbp rfl]; assumption)
      | (rw [e .r12 rfl]; assumption) | (rw [e .r13 rfl]; assumption)
      | (rw [e .r14 rfl]; assumption) | (rw [e .r15 rfl]; assumption)
      | (rw [e .s30 rfl]; assumption) | (rw [e .s48 rfl]; assumption)
      | (rw [e .s60 rfl]; assumption) | (rw [e .s58 rfl]; assumption)
      | (rw [e .sa0 rfl]; assumption) | (rw [e .s80 rfl]; assumption)
      | (rw [e .sb0 rfl]; assumption) | (rw [e .s28 rfl]; assumption)
      | (rw [e .sb8 rfl]; assumption))

theorem nz_rep {P : RP} {V V' : BV} {st : RefineSt P.n} (h : Rep P V st) (hl : V'.lab = V.lab)
    (hp : V'.ptn = V.ptn) (hn : V'.nc = V.nc) (ha : V'.aw = V.aw) (h50 : V'.fr .s50 = V.fr .s50)
    (h70 : V'.fr .s70 = V.fr .s70) (h98 : V'.fr .s98 = V.fr .s98) : Rep P V' st :=
  ⟨by rw [hl]; exact h.lab, by rw [hp]; exact h.ptn, by rw [hn]; exact h.nc, by rw [ha]; exact h.act,
    by rw [h50]; exact h.code, by rw [h70]; exact h.hint, by rw [h98]; exact h.maxpos⟩

/-- Frame-slot agreement by evaluation. -/
macro "frk" : tactic => `(tactic| (intro r hr; cases r <;>
  simp_all [setF, nzK, ntV1, ntV3, ntV4a, ntV4b, ntV4c]))

/-- `Keep1`'s registers as `RegK`. -/
theorem nz_keep1 {a b : MachineData} (h : Keep1 a b) : RegK [.rax, .rcx, .rdx, .rbp] a b := by
  intro r hr
  cases r <;> simp [Reg64s.get64, h.rbx, h.rsi, h.rdi, h.rsp, h.r8, h.r9, h.r10, h.r11, h.r12,
    h.r13, h.r14, h.r15] at hr ⊢

/-! ## The program points -/

/-- What a cell leaves (in `refineProg` with `A = addrOf`, or the dense program with `A = dA`):
the next cell's `NzC`, at `L407fa0` or (`n ≤ e + 1`) at `L408436`. -/
def NzPost (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 stc : RefineSt P.n) (c : Nat) (A : Nat → Int64) (st' : MachineState) : Prop :=
  ∃ V, NzC t P W (nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc)
      (cellEnd st0.ptn P.level c + 1) V st'.data ∧
    ((st'.pc = A 143 ∧ cellEnd st0.ptn P.level c + 1 < P.n) ∨
      (st'.pc = A 458 ∧ P.n ≤ cellEnd st0.ptn P.level c + 1))

/-- At the member loop `L4080c0` with `k = 0`, for the cell `[c, e]`. -/
structure NzM (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c e : Nat) (V0 : BV) (s : MachineData) : Prop where
  S : NzS P ctx W st0 R c stc
  ce : c < e
  eE : cellEnd st0.ptn P.level c = e
  en : e < P.n
  C : MLC t P ctx W stc.lab V0 (countsOf ctx stc.lab W c e) c e
  I : MLI t P V0 (countsOf ctx stc.lab W c e) c 0 V0 s
  fr : FrOk t P V0.fr
  rep : Rep P V0 stc
  f18 : BitVec.ofInt 32 (V0.fr .s18) = BitVec.ofNat 32 c
  f5c : BitVec.ofInt 32 (V0.fr .s5c) = BitVec.ofNat 32 (e - 1)
  f68 : BitVec.ofInt 64 (V0.fr .s68) = BitVec.ofNat 64 c
  f78 : BitVec.ofInt 64 (V0.fr .s78) = P.pW
  fa8 : BitVec.ofInt 64 (V0.fr .sa8) = P.pl + 8#64
  f90 : BitVec.ofInt 64 (V0.fr .s90) = BitVec.ofNat 64 (4 * c + 4)
  f88 : BitVec.ofInt 64 (V0.fr .s88) = cellAddr 4 P.pl c
  f9c : BitVec.ofInt 32 (V0.fr .s9c) = BitVec.ofNat 32 (e - 1 - c)
  f40 : BitVec.ofInt 64 (V0.fr .s40) = BitVec.ofNat 64 (4 * c)
  f74 : BitVec.ofInt 32 (V0.fr .s74) = BitVec.ofNat 32 e
  ws : SetRep V0.ws P.M W

/-- Part A's postcondition. -/
def NzPA (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c : Nat) (A : Nat → Int64) (st' : MachineState) : Prop :=
  (st'.pc = A 217 ∧ ∃ V0, NzM t P ctx W st0 R stc c (cellEnd st0.ptn P.level c) V0 st'.data) ∨
    NzPost t P ctx W st0 stc c A st'

theorem nz_rsp {l : List Reg64} {a b : MachineData} (h : RegK l a b) (hr : Reg64.rsp ∉ l) :
    b.regs.rsp.toBitVec = a.regs.rsp.toBitVec := h .rsp hr

theorem nz_rg {l : List Reg64} {a b : MachineData} (h : RegK l a b) (r : Reg64) (hr : r ∉ l) :
    b.regs.get64 r = a.regs.get64 r := h r hr

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 400000 in
theorem nz_nop156 (s : MachineData) (Q : MachineState → Prop)
    (hk : Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 157⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 156⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  sym =>
  kstep 1
  tactic =>
  exact hk'.out

set_option maxHeartbeats 4000000 in
/-- **Part A**: from `L407fa0` to the member loop, or (singleton cell) past the cell step. -/
theorem nz_partA (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (W : VSet P.n)
    (st0 R stc : RefineSt P.n) (c : Nat) (V : BV) (s : MachineData) (hF : Fixed t P ctx)
    (hS : NzS P ctx W st0 R c stc) (hc : c < P.n) (h0 : StI P st0) (h0n : st0.numcells < P.n)
    (hN : NzC t P W stc c V s) :
    Eventually (step1 refineProg.toExecutable)
      (NzPA t P ctx W st0 R stc c fun j => refineProg.toExecutable.addrOf (min j 709))
      ⟨s, refineProg.toExecutable.addrOf 143⟩ := by
  have hm := hN.at_.mem
  have hrsp := hN.at_.mach.rsp
  have hfr := hN.at_.fr
  have hnlt := hF.nlt
  have hlev := hF.levlt
  have hI := nz_sti hS hc h0n
  refine nt_h1 P V c s _ hm hN.at_.mach.absent hrsp hN.cell1 hc hnlt hfr.args.ptn hfr.args.level
    hlev (stc.ptn[c]!) (hN.rep.ptn c hc) (hS.small c hc) fun s1 h1 => ?_
  have hrsp1 : s1.regs.rsp.toBitVec = P.r - 248#64 := by rw [nz_rsp h1.regs (by simp)]; exact hrsp
  by_cases hp : stc.ptn[c]! ≤ P.level
  · rw [if_pos hp]
    have hE : cellEnd st0.ptn P.level c = c :=
      nz_cellEnd hS h0 (Nat.le_refl _) hc (fun k h1 h2 => absurd h2 (by omega)) hp
    have hfin : ∀ (s2 : MachineData),
        (s2.dmem =⋆ Body P { ntV1 V c with
          fr := setF (ntV1 V c).fr .s18 (BitVec.ofNat 32 (c + 1)).toInt }) →
        Absent bitTbl 512 s2.dmem → s2.rom = s1.rom → s2.df = s1.df → RegK [.rax] s1 s2 →
        NzC t P W (nontrivialCell ctx P.level W c (cellEnd st0.ptn P.level c) stc)
          (cellEnd st0.ptn P.level c + 1)
          { ntV1 V c with fr := setF (ntV1 V c).fr .s18 (BitVec.ofNat 32 (c + 1)).toInt } s2 := by
      intro s2 hm2 habs2 hro2 hdf2 hrk2
      rw [hE, nt_cell_self]
      have hrk : RegK [.rax, .rcx, .rdx, .r14] s s2 := h1.regs.trans (hrk2.mono (by simp))
      exact ⟨⟨⟨by rw [nz_rsp hrk (by simp)]; exact hrsp, by rw [hdf2, h1.df]; exact hN.at_.mach.df,
          by rw [hro2, h1.rom]; exact hN.at_.mach.rom, habs2⟩, nz_frok hfr (by frk), hm2⟩,
        nz_rep hN.rep rfl rfl rfl rfl (by simp [ntV1, setF]) (by simp [ntV1, setF])
          (by simp [ntV1, setF]),
        hN.ws, by simp [setF], by simpa [ntV1, setF] using hN.wp,
        by simpa [ntV1, setF] using hN.lab8,
        by rw [show s2.regs.r13.toBitVec = s.regs.r13.toBitVec from hrk .r13 (by simp)]; exact hN.r13,
        by rw [show s2.regs.r12.toBitVec = s.regs.r12.toBitVec from hrk .r12 (by simp)]; exact hN.r12,
        by rw [show s2.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk .r15 (by simp)]; exact hN.r15⟩
    refine nt_cstep P (ntV1 V c) c s1 _ h1.mem h1.abs hrsp1 hnlt hc
      (by simpa [ntV1, setF] using hN.cell1)
      (fun hlt s2 hm2 habs2 hro2 hdf2 hrk2 => .done _ (Or.inr ⟨_, hfin s2 hm2 habs2 hro2 hdf2 hrk2,
        Or.inl ⟨rfl, by rw [hE]; exact hlt⟩⟩))
      (fun hge s2 hm2 habs2 hro2 hdf2 hrk2 => .done _ (Or.inr ⟨_, hfin s2 hm2 habs2 hro2 hdf2 hrk2,
        Or.inr ⟨rfl, by rw [hE]; exact hge⟩⟩))
  · rw [if_neg hp]
    refine nz_nop156 s1 _ ?_
    refine nt_h2 P (ntV1 V c) c (fun k => stc.ptn[k]!) s1 _ h1.mem hnlt hlev
      (fun k hk => hN.rep.ptn k hk) (fun k hk => hS.small k hk)
      (by have := hS.ok.ptnEnd; rwa [hS.ok.ptnSize] at this) h1.rdx ?_ (P.n - c) c s1 rfl
      (Nat.le_refl _) hc (fun k hk1 hk2 => by
        obtain rfl : k = c := by omega
        omega) rfl rfl rfl (rk_refl _ _) h1.rax h1.r14
    intro s2 e h2 hce hen hgt hle
    have hE : cellEnd st0.ptn P.level c = e := nz_cellEnd hS h0 (by omega) hen hgt hle
    have hrk2 : RegK [.rax, .rcx, .rdx, .r14] s s2 := h1.regs.trans (h2.regs.mono (by simp))
    have hv0n := hI.labSmall c hc
    refine nt_h3 P (ntV1 V c) c e (stc.lab[c]!) s2 _ (by rw [h2.dmem]; exact h1.mem)
      (by rw [h2.dmem]; exact h1.abs) (by rw [nz_rsp hrk2 (by simp)]; exact hrsp)
      (by simpa [ntV1, setF] using hN.cell1) hce hen hnlt h2.r14 h2.rcx
      (by simpa [ntV1, setF] using hfr.args.lab) (by simp [ntV1, setF])
      (by simpa [ntV1, setF] using hfr.m8) (by simpa [ntV1, setF] using hfr.args.g) hF.Mlt
      (hN.rep.lab c hc) hv0n
      (by rw [show s2.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk2 .r15 (by simp)]; exact hN.r15)
      fun s3 h3 => ?_
    have hrk3 : RegK [.rax, .rcx, .rdx, .rsi, .rbp, .r14] s s3 :=
      (hrk2.mono (by simp)).trans (h3.regs.mono (by simp))
    refine nt_pop1 P (ntV3 (ntV1 V c) P c e) (stc.lab[c]!) s3 _ h3.mem hv0n hF.Mlt h3.rsi
      (by rw [show s3.regs.r13.toBitVec = s.regs.r13.toBitVec from hrk3 .r13 (by simp)]; exact hN.r13)
      (by rw [show s3.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk3 .r15 (by simp)]; exact hN.r15)
      ?_ P.M 0 s3 (by omega) hF.M0 (Keep1.refl _) h3.rax (by rw [h3.rbp]; simp [ntSum])
    intro s4 hk4 hbp4
    have hrk4 : RegK [.rax, .rcx, .rdx, .rsi, .rbp, .r14] s s4 :=
      hrk3.trans ((nz_keep1 hk4).mono (by simp))
    have hc0 : ntSum (fun u => P.gw (P.M * stc.lab[c]! + u)) V.ws P.M =
        W.cardInter ctx.g[stc.lab[c]!]! :=
      nt_ntSum_count ctx P.gw V.ws W _ (hF.rows _ hv0n) hN.ws
    have hcs0 : (countsOf ctx stc.lab W c e)[0]! = W.cardInter ctx.g[stc.lab[c]!]! := by
      rw [nt_countsOf_get ctx stc.lab W (show 0 < e + 1 - c by omega), Nat.add_zero]
    have hc0n : ntSum (fun u => P.gw (P.M * stc.lab[c]! + u)) V.ws P.M ≤ P.n := by
      rw [hc0]; exact nt_cardInter_le _ _
    have hr14 : s4.regs.r14.toBitVec = BitVec.ofNat 64 e := by
      rw [show s4.regs.r14 = s3.regs.r14 from hk4.r14,
        show s3.regs.r14.toBitVec = s2.regs.r14.toBitVec from h3.regs .r14 (by simp)]
      exact h2.r14
    refine nt_h4a P (ntV3 (ntV1 V c) P c e) c e _ s4 _ (by rw [hk4.dmem]; exact h3.mem)
      (by rw [hk4.dmem]; exact h3.abs) (by rw [nz_rsp hrk4 (by simp)]; exact hrsp) hce hen hnlt hc0n
      hbp4
      (by rw [show s4.regs.r12.toBitVec = s.regs.r12.toBitVec from hrk4 .r12 (by simp)]; exact hN.r12)
      (by simpa [ntV3, ntV1, setF] using hfr.args.cnt) (by simp [ntV3, ntV1, setF])
      (by simpa [ntV3, ntV1, setF] using hN.cell1) (by simp [ntV3, setF])
      (by simpa [ntV3, ntV1, setF] using hfr.args.lab) fun s5 h4 => ?_
    have hrk5 : RegK [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r14] s s5 :=
      (hrk4.mono (by simp)).trans (h4.regs.mono (by simp))
    refine nt_h4b P (ntV4b (ntV3 (ntV1 V c) P c e) P c e _) c e _ s5 _ h4.mem h4.abs
      (by rw [nz_rsp hrk5 (by simp)]; exact hrsp) hce hen hnlt hc0n
      (by rw [show s5.regs.rbp.toBitVec = s4.regs.rbp.toBitVec from h4.regs .rbp (by simp)]; exact hbp4)
      (by rw [show s5.regs.r14.toBitVec = s4.regs.r14.toBitVec from h4.regs .r14 (by simp)]; exact hr14)
      h4.rax h4.rcx h4.rdi h4.r10 (by simp [ntV4b, ntV3, ntV1, setF])
      (by simpa [ntV4b, ntV3, ntV1, setF] using hN.lab8) fun s6 h6 => ?_
    have hrk6 : RegK [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r10, .r12, .r14] s s6 :=
      (hrk5.mono (by simp)).trans (h6.regs.mono (by simp))
    refine .done _ (Or.inl ⟨rfl, ntV4c (ntV4b (ntV3 (ntV1 V c) P c e) P c e
      (ntSum (fun u => P.gw (P.M * stc.lab[c]! + u)) V.ws P.M)) P c e, ?_⟩)
    rw [hE]
    have hlen := nt_countsOf_length ctx stc.lab W c e
    refine ⟨hS, hce, hE, hen, ⟨hF, hlen, fun o ho => nt_countsOf_get ctx stc.lab W ho,
        fun i hi => hN.rep.lab i hi, fun i hi => hI.labSmall i hi, hN.ws, hce, hen,
        by simpa [ntV4c, ntV4b, ntV3, ntV1, setF] using hfr.m8,
        by simpa [ntV4c, ntV4b, ntV3, ntV1, setF] using hfr.args.g,
        by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
        by simp [ntV4c, setF]⟩,
      ⟨⟨by rw [nz_rsp hrk6 (by simp)]; exact hrsp,
          by rw [h6.df, h4.df, hk4.df, h3.df, h2.df, h1.df]; exact hN.at_.mach.df,
          by rw [h6.rom, h4.rom, hk4.rom, h3.rom, h2.rom, h1.rom]; exact hN.at_.mach.rom, h6.abs⟩,
        h6.mem, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => rfl,
        by simp [ntV4c, setF], ?_, ?_, ?_, ?_, by simpa using h6.r14,
        by rw [show s6.regs.r13.toBitVec = s.regs.r13.toBitVec from hrk6 .r13 (by simp)]; exact hN.r13,
        by rw [show s6.regs.r15.toBitVec = s.regs.r15.toBitVec from hrk6 .r15 (by simp)]; exact hN.r15⟩,
      nz_frok hfr (by frk),
      nz_rep hN.rep rfl rfl rfl rfl (by simp [ntV4c, ntV4b, ntV3, ntV1, setF])
        (by simp [ntV4c, ntV4b, ntV3, ntV1, setF]) (by simp [ntV4c, ntV4b, ntV3, ntV1, setF]),
      by simpa [ntV4c, ntV4b, ntV3, ntV1, setF] using hN.cell1,
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simpa [ntV4c, ntV4b, ntV3, ntV1, setF] using hN.wp,
      by simpa [ntV4c, ntV4b, ntV3, ntV1, setF] using hN.lab8,
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      by simp [ntV4c, ntV4b, ntV3, ntV1, setF],
      hN.ws⟩
    · intro o ho
      obtain rfl : o = 0 := by omega
      simp only [ntV4c, ntV4b, ntV4a, upd, Nat.add_zero, if_true]
      rw [hcs0, ← hc0]
    · intro x h1 h2
      rw [NautyVerified.Spec.pmin_zero (by omega), hcs0, ← hc0] at h1
      rw [NautyVerified.Spec.pmax_zero (by omega), hcs0, ← hc0] at h2
      obtain rfl : x = ntSum (fun u => P.gw (P.M * stc.lab[c]! + u)) V.ws P.M := by omega
      rw [NautyVerified.Spec.pmult_zero (by omega), hcs0, ← hc0]
      simp [ntV4c, ntV4b, ntV4a, upd]
    · rw [NautyVerified.Spec.pmin_zero (by omega), hcs0, ← hc0, h6.r12]; exact nt_sw32 _
    · rw [NautyVerified.Spec.pmax_zero (by omega), hcs0, ← hc0, h6.rcx]; exact nt_sw32 _

end

end Track4.Fn.RefineP
