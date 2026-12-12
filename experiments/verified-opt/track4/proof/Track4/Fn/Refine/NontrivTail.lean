import Track4.Fn.Refine.NontrivFix

/-!
# The nontrivial pass: from the scan's end to the cell step

`L4082ab` (index 351) to `L408420` (index 453): the placement (`nt_place_loop`), the copy back
(`nt_copy`) and the cell's end (`nt_fix`), composed.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet multOf)
open Track4.Fn.Refine1.Place (cmin cur wpv wpv_zero)

/-- The registers the tail may change. -/
abbrev tlK : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

section
variable [WellFormedLayout refineProg]

set_option maxHeartbeats 4000000 in
/-- **`L4082ab` to `L408420`**: the placement, the copy back and `nontrivialFix`. -/
theorem nt_tail351 (t : MachineData) (P : RP) (V : BV) (A : VSet P.n) (cs : List Nat)
    (mem : Array Nat) (c1 e mp : Nat) (s : MachineData) (Q : MachineState → Prop)
    (hm : s.dmem =⋆ Body P V) (habs : Absent bitTbl 512 s.dmem)
    (hrsp : s.regs.rsp.toBitVec = P.r - 248#64) (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M)
    (hbit : RomCells 8 bitTbl bitsU 64 t.rom) (hrom : s.rom = t.rom)
    (hc1e : c1 < e) (hen : e < P.n) (hmp : mp < P.n)
    (hlen : cs.length = e + 1 - c1) (hcsn : ∀ o : Nat, cs[o]! ≤ P.n)
    (hcnt : ∀ o < cs.length, V.cnt (c1 + o) = (cs[o]! : Int))
    (hlab : ∀ o < cs.length, V.lab (c1 + o) = (mem[o]! : Int))
    (hmemn : ∀ o < cs.length, mem[o]! < P.n)
    (hbk : ∀ y, cmin cs ≤ y → 0 < multOf cs y → V.bk y = cur cs (cmin cs) c1 0 y)
    (hwp : ∀ q, c1 ≤ q → q ≤ e →
      ∃ u : Nat, wpv cs (cmin cs) c1 mem P.n cs.length V.wp q = (u : Int) ∧ u < 2147483648)
    (h18 : BitVec.ofInt 32 (V.fr .s18) = BitVec.ofNat 32 c1)
    (h5c : BitVec.ofInt 32 (V.fr .s5c) = BitVec.ofNat 32 (e - 1))
    (h68 : BitVec.ofInt 64 (V.fr .s68) = BitVec.ofNat 64 c1)
    (h78 : BitVec.ofInt 64 (V.fr .s78) = P.pW) (h48 : BitVec.ofInt 64 (V.fr .s48) = P.pl)
    (h80 : BitVec.ofInt 64 (V.fr .s80) = P.pcnt)
    (h90 : BitVec.ofInt 64 (V.fr .s90) = BitVec.ofNat 64 (4 * c1 + 4))
    (h88 : BitVec.ofInt 64 (V.fr .s88) = cellAddr 4 P.pl c1)
    (h9c : BitVec.ofInt 32 (V.fr .s9c) = BitVec.ofNat 32 (e - 1 - c1))
    (h40 : BitVec.ofInt 64 (V.fr .s40) = BitVec.ofNat 64 (4 * c1))
    (h98 : BitVec.ofInt 32 (V.fr .s98) = BitVec.ofNat 32 mp)
    (hr14 : s.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e)
    (hr12 : s.regs.r12.toBitVec = P.pB) (hact : SetRep V.aw P.M A)
    (hk : ∀ (s1 : MachineData) (Vp : BV) (aw : Nat → BitVec 64),
      (s1.dmem =⋆ Body P { Vp with lab := cpL Vp c1 (e + 1 - c1), aw := aw, fr := setF Vp.fr .s18 (BitVec.ofNat 32 e).toInt }) →
      Absent bitTbl 512 s1.dmem → s1.rom = s.rom → s1.df = s.df → RegK tlK s s1 →
      (∀ q, Vp.wp q = wpv cs (cmin cs) c1 mem P.n cs.length V.wp q) →
      Vp.fr = V.fr → Vp.lab = V.lab → Vp.ptn = V.ptn → Vp.nc = V.nc → Vp.cnt = V.cnt →
      Vp.ws = V.ws →
      SetRep aw P.M (if A.mem c1 then A else (A.insert c1).erase mp) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s1, refineProg.toExecutable.addrOf 453⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 351⟩ := by
  refine nt_p351 P V c1 e s Q hm habs hrsp hnlt hc1e hen h18 h5c h68 h78 h48 h80 hr14 ?_
  intro s1 hd1 hro1 hdf1 hrg1 hrax1 hrdi1 hr91 hr101 hr111 hr81
  have hK : PK P V cs c1 e mem s1 :=
    ⟨hnlt, hrdi1, hr91, hr101, hr111, rk_bv hrg1 .r12 (by simp) hr12, hlen, hc1e, hen, hcsn,
      hcnt, hlab, hmemn⟩
  refine nt_place_loop hK Q ?_ (cs.length - 0) 0 s1 V rfl (by omega)
    ⟨by rw [hd1]; exact hm, by rw [hd1]; exact habs, rfl, rfl, rk_refl _ _,
      by rw [hrax1, Nat.add_zero], rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbk,
      fun q => by rw [wpv_zero]⟩
  intro s2 V2 hI
  have hrg2 : RegK tlK s s2 := RegK.trans (RegK.mono hrg1 (by cpk)) (RegK.mono hI.regs (by cpk))
  have hfr2 := hI.fr
  refine nt_copy P V2 c1 e s2 Q hI.mem_ hI.abs (rk_bv hrg2 .rsp (by simp) hrsp) hnlt hc1e hen
    (fun q h1 h2 => by rw [hI.wp q]; exact hwp q h1 h2)
    (rk_bv hI.regs .rdi (by simp) hrdi1) (rk_bv hI.regs .r8 (by simp) hr81)
    (by rw [hfr2]; exact h90) (by rw [hfr2]; exact h78) (by rw [hfr2]; exact h88)
    (by rw [hfr2]; exact h9c) (by rw [hfr2]; exact h40) (by rw [hfr2]; exact h68)
    (by rw [hfr2]; exact h48) (by rw [hfr2]; exact h18) (by rw [hfr2]; exact h5c) ?_
  intro s3 hm3 habs3 hro3 hdf3 hrg3
  have hrg23 : RegK tlK s s3 := RegK.trans hrg2 (RegK.mono hrg3 (by cpk))
  refine nt_fix t P { V2 with lab := cpL V2 c1 (e + 1 - c1) } A c1 e mp s3 Q hm3 habs3
    (rk_bv hrg23 .rsp (by simp) hrsp) hnlt hnM hbit
    (by rw [hro3, hI.rom, hro1, hrom]) (by omega) hmp
    (by show BitVec.ofInt 32 (V2.fr .s18) = _; rw [hfr2]; exact h18)
    (by show BitVec.ofInt 32 (V2.fr .s98) = _; rw [hfr2]; exact h98)
    (by rw [show s3.regs.r14.toBitVec = s.regs.r14.toBitVec from hrg23 .r14 (by simp)]; exact hr14)
    (by show SetRep V2.aw P.M A; rw [hI.aw]; exact hact) ?_
  intro s4 aw hm4 habs4 hro4 hdf4 hrg4
  exact hk s4 V2 aw hm4 habs4 (by rw [hro4, hro3, hI.rom, hro1]) (by rw [hdf4, hdf3, hI.df, hdf1])
    (RegK.trans hrg23 (RegK.mono hrg4 (by cpk))) hI.wp hfr2 hI.lab hI.ptn hI.nc hI.cnt hI.ws

end

end Track4.Fn.RefineP
