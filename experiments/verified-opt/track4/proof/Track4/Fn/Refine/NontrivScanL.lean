import Track4.Fn.Refine.NontrivScanE
import Track4.Fn.Refine1.PlacePure

/-!
# The nontrivial pass: the window scan `L408220` as a loop

The count values `A, …, B` (`rbp`), by induction: after the values `A, …, A + j - 1` the machine
holds Refine1's `scanAt … j = (a, mc, S)` (the group start `a` in `eax`, `maxcell` in `r8d`,
`longcode` in `rsi`, `hint` in `r13d`, the rest of `S` in memory), and `bucket[y]` is the
multiplicity of `y` for the values still to come and the group start for the values done.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Dense
open Track4.NautyState (setF sepList)
open NautyVerified.Spec (SetRep)
open Track4.Fn.Refine1.Place (cmin cmax below scanAt scanAt_succ scanAt_c1 scanAt_sb grp
  windowStep_eq below_succ below_le multOf_le)
open Hex.GraphIso.Nauty (RefineSt multOf)

/-- The registers the scan changes. -/
abbrev scK : List Reg64 := [.rax, .rbx, .rdx, .rdi, .rsi, .r8, .r9, .r13, .rbp]

/-- The scan's constants: the registers and slots it reads, and the counts. -/
structure SCn (t : MachineData) (P : RP) (V0 : BV) (st : RefineSt P.n) (cs : List Nat)
    (c1 e A B : Nat) (s0 : MachineData) : Prop where
  nlt : P.n < 1073741824
  nM : P.n ≤ 64 * P.M
  levlt : P.level < 2147483648
  bit : RomCells 8 bitTbl bitsU 64 t.rom
  rom : s0.rom = t.rom
  rsp : s0.regs.rsp.toBitVec = P.r - 248#64
  r12 : s0.regs.r12.toBitVec = P.pB
  rcx : s0.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 B
  r14 : s0.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e
  r10 : s0.regs.r10.toBitVec = P.pnc
  r11 : s0.regs.r11.toBitVec = P.pact
  f18 : BitVec.ofInt 32 (V0.fr .s18) = BitVec.ofNat 32 c1
  f60 : BitVec.ofInt 64 (V0.fr .s60) = P.pp
  f58 : BitVec.ofInt 32 (V0.fr .s58) = BitVec.ofNat 32 P.level
  len : cs.length = e + 1 - c1
  hA : ∀ c ∈ cs, A ≤ c
  c1e : c1 < e
  en : e < P.n
  Bn : B ≤ P.n
  sti : StI P st
  /-- The pass's cells before `c1` added at most `c1` cells to a state with fewer than `n`. -/
  ncb : st.numcells < P.n + c1

/-- The scan's invariant after `j` values, with `(a, mc, S) = scanAt … j`. -/
structure SI (P : RP) (V0 : BV) (cs : List Nat) (c1 A B j : Nat) (a : Nat) (mc : Int)
    (S : RefineSt P.n) (s0 s : MachineData) (V : BV) : Prop where
  mem : s.dmem =⋆ Body P V
  abs : Absent bitTbl 512 s.dmem
  rom : s.rom = s0.rom
  df : s.df = s0.df
  regs : RegK scK s0 s
  rbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 (A + j)
  rax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 a
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 S.longcode
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32 mc
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 S.hint
  lab : V.lab = V0.lab
  cnt : V.cnt = V0.cnt
  ws : V.ws = V0.ws
  wp : V.wp = V0.wp
  fr : ∀ r, r ≠ .s98 → V.fr r = V0.fr r
  s98 : BitVec.ofInt 32 (V.fr .s98) = BitVec.ofNat 32 S.maxpos
  ptn : ∀ i < P.n, V.ptn i = (S.ptn[i]! : Int)
  nc : V.nc = (S.numcells : Int)
  aw : SetRep V.aw P.M S.active
  hint : S.hint < P.n
  bkHi : ∀ y, A + j ≤ y → y ≤ B → V.bk y = (multOf cs y : Int)
  bkLo : ∀ y, A ≤ y → y < A + j → 0 < multOf cs y → V.bk y = ((c1 + below cs y : Nat) : Int)

theorem nt_ofInt_toInt32 (x : BitVec 32) : BitVec.ofInt 32 x.toInt = x := BitVec.ofInt_toInt

theorem nt_getElem_set {a : Array Nat} {i j v : Nat} (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl]; exact Array.getElem!_set!_self _ _ _ hi
  · rw [if_neg h]; exact Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)

theorem nt_f98_ne {fr : RF → Int} {m : Nat} {mc : Int} {a : Nat} {r : RF} (h : r ≠ .s98) :
    ntF98 fr m mc a r = fr r := by
  unfold ntF98; split
  · simp [setF, h]
  · rfl

theorem nt_f98 {fr : RF → Int} {m : Nat} {mc : Int} {a mp : Nat}
    (h : BitVec.ofInt 32 (fr .s98) = BitVec.ofNat 32 mp) :
    BitVec.ofInt 32 (ntF98 fr m mc a .s98) =
      BitVec.ofNat 32 (if Int.ofNat m > mc then a else mp) := by
  unfold ntF98
  by_cases hm : mc < (m : Int)
  · rw [if_pos hm, if_pos (by simpa [Int.ofNat_eq_natCast] using hm)]
    simp [setF, nt_ofInt_toInt32]
  · rw [if_neg hm, if_neg (by simpa [Int.ofNat_eq_natCast] using hm)]; exact h

section
variable [WellFormedLayout refineProg]

/-- The end of one nonempty group at `L408294`: `rbp++`, the invariant for `j + 1`. -/
theorem nt_scan_fin {t : MachineData} {P : RP} {V0 : BV} {st : RefineSt P.n} {cs : List Nat}
    {c1 e A B : Nat} {s0 : MachineData} (hC : SCn t P V0 st cs c1 e A B s0) (j : Nat)
    (a : Nat) (mc : Int) (S : RefineSt P.n) (s V : _) (hS : SI P V0 cs c1 A B j a mc S s0 s V)
    (hj : A + j ≤ B) (hm : 0 < multOf cs (A + j)) (ha : a = c1 + below cs (A + j))
    (Q : MachineState → Prop) (s3 : MachineData) (V3 : BV)
    (hm3 : s3.dmem =⋆ Body P V3) (habs3 : Absent bitTbl 512 s3.dmem) (hrom3 : s3.rom = s.rom)
    (hdf3 : s3.df = s.df) (hrg3 : RegK [.rax, .rbx, .rdx, .rdi, .rsi, .r8, .r9, .r13] s s3)
    (hrax3 : s3.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (a + multOf cs (A + j)))
    (hrsi3 : s3.regs.rsi.toBitVec =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash S.longcode (A + j + a)))
    (hr83 : s3.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32
      (if mc < (multOf cs (A + j) : Int) then (multOf cs (A + j) : Int) else mc))
    (S' : RefineSt P.n)
    (hS' : S' = Hex.GraphIso.Nauty.windowStep P.level c1 e (A + j) a (a + multOf cs (A + j)) mc S)
    (hr133 : s3.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 S'.hint) (hhint : S'.hint < P.n)
    (hlab : V3.lab = V.lab) (hcnt : V3.cnt = V.cnt) (hws : V3.ws = V.ws) (hwp : V3.wp = V.wp)
    (hbk : V3.bk = upd V.bk (A + j) a)
    (hfr : ∀ r, r ≠ .s98 → V3.fr r = V.fr r)
    (h98 : BitVec.ofInt 32 (V3.fr .s98) = BitVec.ofNat 32 S'.maxpos)
    (hptn : ∀ i < P.n, V3.ptn i = (S'.ptn[i]! : Int)) (hnc : V3.nc = (S'.numcells : Int))
    (haw : SetRep V3.aw P.M S'.active)
    (hk : ∀ (s' : MachineData) (V' : BV) (a' : Nat) (mc' : Int) (S'' : RefineSt P.n),
      grp P.level c1 e cs (A + j) (a, mc, S) = (a', mc', S'') →
      SI P V0 cs c1 A B (j + 1) a' mc' S'' s0 s' V' →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s', refineProg.toExecutable.addrOf (if A + j + 1 ≤ B then 309 else 348)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s3, refineProg.toExecutable.addrOf 344⟩ := by
  have hrbp3 : s3.regs.rbp.toBitVec = BitVec.ofNat 64 (A + j) := by
    rw [show s3.regs.rbp.toBitVec = s.regs.rbp.toBitVec from hrg3 .rbp (by simp)]; exact hS.rbp
  have hrcx3 : s3.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 B := by
    rw [show s3.regs.rcx.toBitVec = s.regs.rcx.toBitVec from hrg3 .rcx (by simp),
      show s.regs.rcx.toBitVec = s0.regs.rcx.toBitVec from hS.regs .rcx (by simp)]
    exact hC.rcx
  refine nt_sD P (A + j) B s3 Q hC.nlt (by have := hC.Bn; omega) hC.Bn hrbp3 hrcx3 ?_
  intro s4 hd4 hro4 hdf4 hrg4 hrbp4
  have hg : grp P.level c1 e cs (A + j) (a, mc, S) =
      (a + multOf cs (A + j),
        (if Int.ofNat (multOf cs (A + j)) > mc then Int.ofNat (multOf cs (A + j)) else mc), S') := by
    rw [hS']; unfold grp; rw [if_pos hm]
  refine hk s4 V3 _ _ _ hg ?_
  have hrg : RegK scK s0 s4 :=
    RegK.trans (RegK.trans hS.regs (RegK.mono hrg3 (by intro r hr; cases r <;> simp_all))) (RegK.mono hrg4 (by intro r hr; cases r <;> simp_all))
  have hr4 : ∀ r : Reg64, r ∉ [Reg64.rbp] → s4.regs.get64 r = s3.regs.get64 r := hrg4
  refine ⟨hd4 ▸ hm3, hd4 ▸ habs3, by rw [hro4, hrom3, hS.rom], by rw [hdf4, hdf3, hS.df], hrg,
    by rw [hrbp4]; congr 1, ?_, ?_, ?_, ?_, by rw [hlab, hS.lab], by rw [hcnt, hS.cnt],
    by rw [hws, hS.ws], by rw [hwp, hS.wp], fun r hr => by rw [hfr r hr, hS.fr r hr], h98, hptn,
    hnc, haw, hhint, ?_, ?_⟩
  · rw [show s4.regs.rax.toBitVec = s3.regs.rax.toBitVec from hr4 .rax (by simp)]; exact hrax3
  · rw [show s4.regs.rsi.toBitVec = s3.regs.rsi.toBitVec from hr4 .rsi (by simp), hrsi3]
    obtain ⟨_, e2, -⟩ := windowStep_eq P.level c1 e (A + j) a (multOf cs (A + j)) mc S
    rw [hS', e2]
  · rw [show s4.regs.r8.toBitVec = s3.regs.r8.toBitVec from hr4 .r8 (by simp), hr83]
    simp only [Int.ofNat_eq_natCast, gt_iff_lt]
  · rw [show s4.regs.r13.toBitVec = s3.regs.r13.toBitVec from hr4 .r13 (by simp)]; exact hr133
  · intro y hy1 hy2
    rw [hbk, upd, if_neg (by omega)]; exact hS.bkHi y (by omega) hy2
  · intro y hy1 hy2 hmy
    rw [hbk, upd]
    by_cases hyx : y = A + j
    · rw [if_pos hyx, ha, hyx]
    · rw [if_neg hyx]; exact hS.bkLo y hy1 (by omega) hmy

set_option maxHeartbeats 4000000 in
/-- `L40827c` for a nonempty group: the `ptn` boundary, then `nt_scan_fin`. -/
theorem nt_scan_C {t : MachineData} {P : RP} {V0 : BV} {st : RefineSt P.n} {cs : List Nat}
    {c1 e A B : Nat} {s0 : MachineData} (hC : SCn t P V0 st cs c1 e A B s0) (j : Nat)
    (a : Nat) (mc : Int) (S : RefineSt P.n) (s V : _) (hS : SI P V0 cs c1 A B j a mc S s0 s V)
    (hj : A + j ≤ B) (hm : 0 < multOf cs (A + j)) (ha : a = c1 + below cs (A + j))
    (hae : a + multOf cs (A + j) ≤ e + 1) (hpsz : S.ptn.size = P.n)
    (Q : MachineState → Prop)
    (hk : ∀ (s' : MachineData) (V' : BV) (a' : Nat) (mc' : Int) (S'' : RefineSt P.n),
      grp P.level c1 e cs (A + j) (a, mc, S) = (a', mc', S'') →
      SI P V0 cs c1 A B (j + 1) a' mc' S'' s0 s' V' →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s', refineProg.toExecutable.addrOf (if A + j + 1 ≤ B then 309 else 348)⟩)
    (S' : RefineSt P.n)
    (hS' : S' = Hex.GraphIso.Nauty.windowStep P.level c1 e (A + j) a (a + multOf cs (A + j)) mc S)
    (s2 : MachineData) (V2 : BV)
    (hm2 : s2.dmem =⋆ Body P V2) (habs2 : Absent bitTbl 512 s2.dmem) (hrom2 : s2.rom = s.rom)
    (hdf2 : s2.df = s.df) (hrg2 : RegK [.rbx, .rdx, .rdi, .rsi, .r8, .r9, .r13] s s2)
    (hrsi2 : s2.regs.rsi.toBitVec =
      BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash S.longcode (A + j + a)))
    (hr82 : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofInt 32
      (if mc < (multOf cs (A + j) : Int) then (multOf cs (A + j) : Int) else mc))
    (hr92 : s2.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 (a + multOf cs (A + j)))
    (hr132 : s2.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 S'.hint) (hhint : S'.hint < P.n)
    (hlab : V2.lab = V.lab) (hcnt : V2.cnt = V.cnt) (hws : V2.ws = V.ws) (hwp : V2.wp = V.wp)
    (hbk : V2.bk = upd V.bk (A + j) a) (hptn : V2.ptn = V.ptn)
    (hfr : ∀ r, r ≠ .s98 → V2.fr r = V.fr r)
    (h98 : BitVec.ofInt 32 (V2.fr .s98) = BitVec.ofNat 32 S'.maxpos)
    (hnc : V2.nc = (S'.numcells : Int)) (haw : SetRep V2.aw P.M S'.active) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s2, refineProg.toExecutable.addrOf 336⟩ := by
  obtain ⟨-, -, -, -, -, -, e7⟩ := windowStep_eq P.level c1 e (A + j) a (multOf cs (A + j)) mc S
  rw [← hS'] at e7
  have hreg : ∀ r : Reg64, r ∉ scK → s2.regs.get64 r = s0.regs.get64 r := fun r hr =>
    (hrg2 r (by intro h; apply hr; revert h; cases r <;> simp)).trans (hS.regs r hr)
  have hrsp2 : s2.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [show s2.regs.rsp.toBitVec = s0.regs.rsp.toBitVec from hreg .rsp (by simp)]; exact hC.rsp
  have hr142 : s2.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 e := by
    rw [show s2.regs.r14.toBitVec = s0.regs.r14.toBitVec from hreg .r14 (by simp)]; exact hC.r14
  have h60 : BitVec.ofInt 64 (V2.fr .s60) = P.pp := by
    rw [hfr _ (by simp), hS.fr _ (by simp)]; exact hC.f60
  have h58 : BitVec.ofInt 32 (V2.fr .s58) = BitVec.ofNat 32 P.level := by
    rw [hfr _ (by simp), hS.fr _ (by simp)]; exact hC.f58
  have hen := hC.en
  refine nt_sC P V2 (a + multOf cs (A + j)) e s2 Q hm2 habs2 hrsp2 hC.nlt (by omega) (by omega)
    hC.en h60 h58 hC.levlt hr92 hr142 ?_ ?_
  · intro hlt s3 hd3 hro3 hdf3 hrg3 hrax3
    refine nt_scan_fin hC j a mc S s V hS hj hm ha Q s3 V2 (hd3 ▸ hm2) (hd3 ▸ habs2)
      (by rw [hro3, hrom2]) (by rw [hdf3, hdf2])
      (RegK.trans (RegK.mono hrg2 (by intro r hr; cases r <;> simp_all))
        (RegK.mono hrg3 (by intro r hr; cases r <;> simp_all))) hrax3
      (by rw [show s3.regs.rsi.toBitVec = s2.regs.rsi.toBitVec from hrg3 .rsi (by simp)]; exact hrsi2)
      (by rw [show s3.regs.r8.toBitVec = s2.regs.r8.toBitVec from hrg3 .r8 (by simp)]; exact hr82)
      S' hS'
      (by rw [show s3.regs.r13.toBitVec = s2.regs.r13.toBitVec from hrg3 .r13 (by simp)]; exact hr132)
      hhint hlab hcnt hws hwp hbk hfr h98 ?_ hnc haw hk
    intro i hi
    rw [hptn, hS.ptn i hi, e7, if_neg (by omega)]
  · intro hle s3 hm3 habs3 hro3 hdf3 hrg3 hrax3
    refine nt_scan_fin hC j a mc S s V hS hj hm ha Q s3 _ hm3 habs3
      (by rw [hro3, hrom2]) (by rw [hdf3, hdf2])
      (RegK.trans (RegK.mono hrg2 (by intro r hr; cases r <;> simp_all))
        (RegK.mono hrg3 (by intro r hr; cases r <;> simp_all))) hrax3
      (by rw [show s3.regs.rsi.toBitVec = s2.regs.rsi.toBitVec from hrg3 .rsi (by simp)]; exact hrsi2)
      (by rw [show s3.regs.r8.toBitVec = s2.regs.r8.toBitVec from hrg3 .r8 (by simp)]; exact hr82)
      S' hS'
      (by rw [show s3.regs.r13.toBitVec = s2.regs.r13.toBitVec from hrg3 .r13 (by simp)]; exact hr132)
      hhint hlab hcnt hws hwp hbk hfr h98 ?_ hnc haw hk
    intro i hi
    simp only
    rw [e7, if_pos hle, nt_getElem_set (by rw [hpsz]; omega), upd, hptn]
    by_cases hii : i = a + multOf cs (A + j) - 1
    · rw [if_pos hii, if_pos hii]
    · rw [if_neg hii, if_neg hii, hS.ptn i hi]

set_option maxHeartbeats 4000000 in
/-- **One value of the scan**, `L408220` to `L408220` or `L40829c`. -/
theorem nt_scan_step {t : MachineData} {P : RP} {V0 : BV} {st : RefineSt P.n} {cs : List Nat}
    {c1 e A B : Nat} {s0 : MachineData} (hC : SCn t P V0 st cs c1 e A B s0) (j : Nat)
    (a : Nat) (mc : Int) (S : RefineSt P.n) (s V : _) (hS : SI P V0 cs c1 A B j a mc S s0 s V)
    (hr : scanAt P.level c1 e cs st A j = (a, mc, S)) (hj : A + j ≤ B)
    (Q : MachineState → Prop)
    (hk : ∀ (s' : MachineData) (V' : BV) (a' : Nat) (mc' : Int) (S'' : RefineSt P.n),
      grp P.level c1 e cs (A + j) (a, mc, S) = (a', mc', S'') →
      SI P V0 cs c1 A B (j + 1) a' mc' S'' s0 s' V' →
      Eventually (step1 refineProg.toExecutable) Q
        ⟨s', refineProg.toExecutable.addrOf (if A + j + 1 ≤ B then 309 else 348)⟩) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 309⟩ := by
  have hsb := scanAt_sb P.level c1 e cs st hC.en hC.hA hC.len hC.sti.code hC.sti.maxpos j
  rw [hr] at hsb
  simp only at hsb
  have hc1 := scanAt_c1 P.level c1 e cs st hC.hA j
  rw [hr] at hc1
  simp only at hc1
  have hb1 := below_succ cs (A + j)
  have hbl := below_le cs (A + j + 1)
  have hml := multOf_le cs (A + j)
  have hlen := hC.len
  have hen := hC.en
  have hBn := hC.Bn
  have hnM := hC.nM
  have hc1e := hC.c1e
  have hnlt := hC.nlt
  have hsn := hC.ncb
  have hsbnc := hsb.nc
  have hmc2 := hsb.mc2
  have hsbc1 := hsb.c1
  have hpsz : S.ptn.size = P.n := by rw [hsb.psize, hC.sti.ptnSize]
  have hrsp : s.regs.rsp.toBitVec = P.r - 248#64 := by
    rw [show s.regs.rsp.toBitVec = s0.regs.rsp.toBitVec from hS.regs .rsp (by simp)]; exact hC.rsp
  have hr12 : s.regs.r12.toBitVec = P.pB := by
    rw [show s.regs.r12.toBitVec = s0.regs.r12.toBitVec from hS.regs .r12 (by simp)]; exact hC.r12
  refine nt_sA P V (A + j) (multOf cs (A + j)) a S.longcode mc s Q hS.mem hS.abs hrsp hC.nlt
    (by omega) (by omega) (by omega) hsb.code hsb.mc1 (by omega) (hS.bkHi _ (Nat.le_refl _) hj)
    hS.rbp hr12 hS.rax hS.rsi hS.r8 ?_ ?_
  · -- an empty group
    intro hm0 s1 hd1 hro1 hdf1 hrg1
    have hrcx1 : s1.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 B := by
      rw [show s1.regs.rcx.toBitVec = s.regs.rcx.toBitVec from hrg1 .rcx (by simp),
        show s.regs.rcx.toBitVec = s0.regs.rcx.toBitVec from hS.regs .rcx (by simp)]
      exact hC.rcx
    refine nt_sD P (A + j) B s1 Q hC.nlt (by omega) hC.Bn
      (by rw [show s1.regs.rbp.toBitVec = s.regs.rbp.toBitVec from hrg1 .rbp (by simp)]; exact hS.rbp)
      hrcx1 ?_
    intro s2 hd2 hro2 hdf2 hrg2 hrbp2
    have hg : grp P.level c1 e cs (A + j) (a, mc, S) = (a, mc, S) := by
      unfold grp; rw [if_neg (by omega)]
    have hr2 : ∀ r : Reg64, r ∉ [Reg64.rdx, .rbp] → s2.regs.get64 r = s.regs.get64 r :=
      fun r hr => (hrg2 r (by intro h; apply hr; revert h; cases r <;> simp)).trans
        (hrg1 r (by intro h; apply hr; revert h; cases r <;> simp))
    refine hk s2 V a mc S hg ⟨by rw [hd2, hd1]; exact hS.mem, by rw [hd2, hd1]; exact hS.abs,
      by rw [hro2, hro1, hS.rom], by rw [hdf2, hdf1, hS.df],
      RegK.trans hS.regs (RegK.mono hr2 (by intro r hr; cases r <;> simp_all)),
      by rw [hrbp2]; congr 1, ?_, ?_, ?_, ?_, hS.lab, hS.cnt, hS.ws, hS.wp, hS.fr, hS.s98, hS.ptn,
      hS.nc, hS.aw, hS.hint, fun y h1 h2 => hS.bkHi y (by omega) h2, ?_⟩
    · rw [show s2.regs.rax.toBitVec = s.regs.rax.toBitVec from hr2 .rax (by simp)]; exact hS.rax
    · rw [show s2.regs.rsi.toBitVec = s.regs.rsi.toBitVec from hr2 .rsi (by simp)]; exact hS.rsi
    · rw [show s2.regs.r8.toBitVec = s.regs.r8.toBitVec from hr2 .r8 (by simp)]; exact hS.r8
    · rw [show s2.regs.r13.toBitVec = s.regs.r13.toBitVec from hr2 .r13 (by simp)]; exact hS.r13
    · intro y h1 h2 h3
      by_cases hy : y = A + j
      · subst hy; omega
      · exact hS.bkLo y h1 (by omega) h3
  · -- a nonempty group
    intro hmpos s1 hA1
    have hae : a + multOf cs (A + j) ≤ e + 1 := by omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ :=
      windowStep_eq P.level c1 e (A + j) a (multOf cs (A + j)) mc S
    generalize hS' : Hex.GraphIso.Nauty.windowStep P.level c1 e (A + j) a
      (a + multOf cs (A + j)) mc S = S' at e1 e2 e3 e4 e5 e6 e7
    have hr1 : ∀ r : Reg64, r ∉ [Reg64.rdx, .rdi, .rsi, .r8, .r9] →
        s1.regs.get64 r = s.regs.get64 r := hA1.regs
    have hrsp1 : s1.regs.rsp.toBitVec = P.r - 248#64 := by
      rw [show s1.regs.rsp.toBitVec = s.regs.rsp.toBitVec from hr1 .rsp (by simp)]; exact hrsp
    have hreg0 : ∀ r : Reg64, r ∉ scK → s1.regs.get64 r = s0.regs.get64 r := fun r hr =>
      (hr1 r (by intro h; apply hr; revert h; cases r <;> simp)).trans (hS.regs r hr)
    have h98 := nt_f98 (m := multOf cs (A + j)) (mc := mc) (a := a) hS.s98
    rw [← e3] at h98
    have h18 : BitVec.ofInt 32 (ntF98 V.fr (multOf cs (A + j)) mc a .s18) =
        BitVec.ofNat 32 c1 := by
      rw [nt_f98_ne (by simp), hS.fr _ (by simp)]; exact hC.f18
    refine nt_sB t P _ a c1 (multOf cs (A + j)) S.hint S.numcells s1 Q hA1.mem hA1.abs hrsp1
      hC.nlt hC.bit (by rw [hA1.rom, hS.rom, hC.rom]) (by omega) (by omega) (by omega) (by omega)
      hS.hint h18 hS.nc (by omega)
      (by rw [show s1.regs.rax.toBitVec = s.regs.rax.toBitVec from hr1 .rax (by simp)]; exact hS.rax)
      hA1.rdx
      (by rw [show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from hr1 .r13 (by simp)]; exact hS.r13)
      (by rw [show s1.regs.r10.toBitVec = s0.regs.r10.toBitVec from hreg0 .r10 (by simp)]; exact hC.r10)
      (by rw [show s1.regs.r11.toBitVec = s0.regs.r11.toBitVec from hreg0 .r11 (by simp)]; exact hC.r11)
      ?_ ?_
    · intro hac s2 hd2 hro2 hdf2 hrg2
      have hne : (a != c1) = false := by simp [hac]
      rw [hne] at e4 e5 e6
      simp only [Bool.false_eq_true, false_and, ↓reduceIte] at e4 e5 e6
      refine nt_scan_C hC j a mc S s V hS hj hmpos hc1 hae hpsz Q hk S' hS'.symm s2
        { V with bk := upd V.bk (A + j) a, fr := ntF98 V.fr (multOf cs (A + j)) mc a }
        (hd2 ▸ hA1.mem) (hd2 ▸ hA1.abs) (by rw [hro2, hA1.rom]) (by rw [hdf2, hA1.df])
        (RegK.trans (RegK.mono hA1.regs (by intro r hr; cases r <;> simp_all))
          (RegK.mono hrg2 (by intro r hr; cases r <;> simp_all)))
        (by rw [show s2.regs.rsi.toBitVec = s1.regs.rsi.toBitVec from hrg2 .rsi (by simp), hA1.rsi])
        (by rw [show s2.regs.r8.toBitVec = s1.regs.r8.toBitVec from hrg2 .r8 (by simp)]; exact hA1.r8)
        (by rw [show s2.regs.r9.toBitVec = s1.regs.r9.toBitVec from hrg2 .r9 (by simp)]; exact hA1.r9)
        (by rw [show s2.regs.r13.toBitVec = s1.regs.r13.toBitVec from hrg2 .r13 (by simp),
          show s1.regs.r13.toBitVec = s.regs.r13.toBitVec from hr1 .r13 (by simp), e6]; exact hS.r13)
        (by rw [e6]; exact hS.hint) rfl rfl rfl rfl rfl rfl (fun r hr => nt_f98_ne hr) h98
        (by rw [e5]; exact hS.nc) (by rw [e4]; exact hS.aw)
    · intro hac s2 hm2 habs2 hro2 hdf2 hrg2 hr132
      have hne : (a != c1) = true := by simp [hac]
      rw [hne] at e4 e5 e6
      simp only [↓reduceIte, true_and] at e4 e5 e6
      refine nt_scan_C hC j a mc S s V hS hj hmpos hc1 hae hpsz Q hk S' hS'.symm s2 _
        hm2 habs2 (by rw [hro2, hA1.rom]) (by rw [hdf2, hA1.df])
        (RegK.trans (RegK.mono hA1.regs (by intro r hr; cases r <;> simp_all))
          (RegK.mono hrg2 (by intro r hr; cases r <;> simp_all)))
        (by rw [show s2.regs.rsi.toBitVec = s1.regs.rsi.toBitVec from hrg2 .rsi (by simp), hA1.rsi])
        (by rw [show s2.regs.r8.toBitVec = s1.regs.r8.toBitVec from hrg2 .r8 (by simp)]; exact hA1.r8)
        (by rw [show s2.regs.r9.toBitVec = s1.regs.r9.toBitVec from hrg2 .r9 (by simp)]; exact hA1.r9)
        (by rw [hr132, e6]; by_cases h1 : multOf cs (A + j) = 1 <;> simp [h1])
        (by rw [e6]; split
            · omega
            · exact hS.hint)
        rfl rfl rfl rfl rfl rfl (fun r hr => nt_f98_ne hr) h98
        (by rw [e5])
        (by
          rw [e4]
          show SetRep (ntIns V.aw a) P.M _
          have ew : ntIns V.aw a = (fun w => if w = a / 64 then
              V.aw w ||| NautyVerified.Spec.bitAt (a % 64) else V.aw w) :=
            funext fun w => by by_cases hw : w = a / 64 <;> simp [ntIns, hw]
          rw [ew]; exact NautyVerified.Spec.setRep_insert hS.aw (by omega))

/-- **The scan loop**: from value `A + j` to `L40829c`, after all `B + 1 - A` values. -/
theorem nt_scan_loop {t : MachineData} {P : RP} {V0 : BV} {st : RefineSt P.n} {cs : List Nat}
    {c1 e A B : Nat} {s0 : MachineData} (hC : SCn t P V0 st cs c1 e A B s0)
    (Q : MachineState → Prop)
    (hk : ∀ (s' : MachineData) (V' : BV) (a' : Nat) (mc' : Int) (S'' : RefineSt P.n),
      scanAt P.level c1 e cs st A (B + 1 - A) = (a', mc', S'') →
      SI P V0 cs c1 A B (B + 1 - A) a' mc' S'' s0 s' V' →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 348⟩) :
    ∀ (d j : Nat) (a : Nat) (mc : Int) (S : RefineSt P.n) (s : MachineData) (V : BV),
      B + 1 - (A + j) = d → A + j ≤ B →
      scanAt P.level c1 e cs st A j = (a, mc, S) → SI P V0 cs c1 A B j a mc S s0 s V →
      Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 309⟩ := by
  intro d
  induction d with
  | zero => intro j a mc S s V hd hj; omega
  | succ d ih =>
    intro j a mc S s V hd hj hr hS
    refine nt_scan_step hC j a mc S s V hS hr hj Q ?_
    intro s' V' a' mc' S'' hg hS'
    have hr' : scanAt P.level c1 e cs st A (j + 1) = (a', mc', S'') := by
      rw [scanAt_succ, hr, hg]
    by_cases hlt : A + j + 1 ≤ B
    · rw [if_pos hlt]
      exact ih (j + 1) a' mc' S'' s' V' (by omega) (by omega) hr' hS'
    · rw [if_neg hlt]
      have hJ : j + 1 = B + 1 - A := by omega
      rw [hJ] at hr' hS'
      exact hk s' V' a' mc' S'' hr' hS'

end

end Track4.Fn.RefineP
