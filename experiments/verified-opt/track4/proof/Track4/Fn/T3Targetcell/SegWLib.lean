import Track4.Fn.T3Targetcell.Segs

/-!
# Helpers for the window segments `SegW1` .. `SegW5` of `t3_targetcell` (Tier A)

Congruence lemmas for `At` and the register maps `MapWc`, `MapW1` .. `MapW5` (a step that does
not touch a structure's registers keeps it), and small value lemmas.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

theorem At.kcCongr {t : MachineData} {P : TP} {s s' : St} {fr : SF → Int} {d d' : MachineData}
    (h : At t P s fr d) (hsp : d'.regs.rsp = d.regs.rsp) (hdf : d'.df = d.df)
    (hrom : d'.rom = d.rom) (hm : d'.dmem =⋆ Body P s' fr) : At t P s' fr d' :=
  ⟨hsp ▸ h.rsp, hdf ▸ h.df, hrom ▸ h.rom, hm, h.fix⟩

theorem MapWc.kcCongr {P : TP} {st v2 : Nat} {d d' : MachineData} (h : MapWc P st v2 d)
    (hax : d'.regs.rax = d.regs.rax) (h11 : d'.regs.r11 = d.regs.r11)
    (h12 : d'.regs.r12 = d.regs.r12) (h13 : d'.regs.r13 = d.regs.r13)
    (hdx : d'.regs.rdx = d.regs.rdx) (hbx : d'.regs.rbx = d.regs.rbx)
    (h15 : d'.regs.r15 = d.regs.r15) : MapWc P st v2 d' :=
  ⟨hax ▸ h.rax, h11 ▸ h.r11, h12 ▸ h.r12, h13 ▸ h.r13, hdx ▸ h.rdx, hbx ▸ h.rbx, h15 ▸ h.r15⟩

theorem MapW4.kcCongr {P : TP} {nnt lo hi v2 v1 : Nat} {c2 : Int} {d d' : MachineData}
    (h : MapW4 P nnt lo hi v2 v1 c2 d)
    (hcx : d'.regs.rcx = d.regs.rcx) (hdx : d'.regs.rdx = d.regs.rdx)
    (hdi : d'.regs.rdi = d.regs.rdi) (h8 : d'.regs.r8 = d.regs.r8)
    (h11 : d'.regs.r11 = d.regs.r11) (h12 : d'.regs.r12 = d.regs.r12)
    (hbp : d'.regs.rbp = d.regs.rbp) (hbx : d'.regs.rbx = d.regs.rbx)
    (h15 : d'.regs.r15 = d.regs.r15) : MapW4 P nnt lo hi v2 v1 c2 d' :=
  ⟨hcx ▸ h.rcx, hdx ▸ h.rdx, hdi ▸ h.rdi, h8 ▸ h.r8, h11 ▸ h.r11, h12 ▸ h.r12, hbp ▸ h.rbp,
    hbx ▸ h.rbx, h15 ▸ h.r15⟩

open Track3.Refine (ofInt_ofBytes_toBytes toInt_sx32 toInt_ofNat64)

theorem kcw_sx_nat {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x))) =
      BitVec.ofNat 64 x.toNat := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toInt_eq
  rw [toInt_sx32 (by omega) h1, toInt_ofNat64 (by omega)]; omega

theorem kcw_ushr6 (h : Nat) (hh : h < 2 ^ 64) :
    (BitVec.ofNat 64 h).ushiftRight 6 = BitVec.ofNat 64 (h / 64) := by
  show (BitVec.ofNat 64 h) >>> 6 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem kcw_ws_val (ws : Nat → BitVec 64) (j : Nat) :
    BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (wd ws j))) = ws j := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, wd, BitVec.ofInt_toInt]

end Track3.Targetcell
