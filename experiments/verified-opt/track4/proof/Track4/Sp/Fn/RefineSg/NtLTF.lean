import Track4.Sp.Fn.RefineSg.NtLTE

/-!
# `NtTailSeg`, part F: a later fragment queued (1059-1066)

`++*numcells`, `ADDELEMENT(active, l)`, slot `0x24 = |queue| + 1`, `ACTIVE[|queue|] = l`
(the state `F2` at 1067).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open NautyVerified.Spec (SetRep bitAt)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- **At 1067** (`l` queued): `q` the queue's size before. -/
structure F2 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (lc q : Nat) (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) : Prop where
  tc : TC t P T i first last s V m
  r8 : m.regs.r8.toBitVec = BitVec.ofNat 64 lc ^^^ 27421#64
  rdi : m.regs.rdi.toBitVec = BitVec.ofNat 64 q
  r14 : m.regs.r14.toBitVec.setWidth 32 = BitVec.ofNat 32 q
  rcx : m.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  rbp : m.regs.rbp.toBitVec.setWidth 32 = BitVec.ofNat 32 l
  r9 : m.regs.r9.toBitVec = P.pl + BitVec.ofNat 64 (4 * l)
  s24 : BitVec.ofInt 32 (V.fr .s24) = BitVec.ofNat 32 (q + 1)
  s48 : BitVec.ofInt 32 (V.fr .s48) = BitVec.ofInt 32 (ltBp bp)
  s28 : BitVec.ofInt 32 (V.fr .s28) = BitVec.ofNat 32 bs
  s38 : BitVec.ofInt 32 (V.fr .s38) = BitVec.ofNat 32 P.level
  r12 : m.regs.r12.toBitVec = P.pact
  r10 : m.regs.r10.toBitVec = P.pnc

theorem lt_inc_bytes (x : Int) :
    Int.toBytes 4 ((BitVec.ofInt 32 x + 1#32).toInt) = Int.toBytes 4 (x + 1) := by
  rw [← Int.toBytes_emod 4 ((BitVec.ofInt 32 x + 1#32).toInt), ← Int.toBytes_emod 4 (x + 1)]
  congr 1
  have e : BitVec.ofInt 32 x + 1#32 = BitVec.ofInt 32 (x + 1) := by
    rw [BitVec.ofInt_add]; rfl
  rw [e, BitVec.toInt_ofInt]
  simp only [Int.take]
  exact Int.bmod_emod

theorem lt_body_nc {P : RP} {V : BV} {v w : Int} (h : Int.toBytes 4 v = Int.toBytes 4 w) :
    Body P { V with nc := v } = Body P { V with nc := w } := by
  rw [body_focus _ _ 6 (by decide), body_focus _ _ 6 (by decide)]
  show (cell 4 P.pnc v ⋆ _) = (cell 4 P.pnc w ⋆ _)
  rw [cell, cell, h]
  simp only [rest_nc]

theorem lt_aw_insert {M n : Nat} {aw : Nat → BitVec 64} {A : VSet n} (h : SetRep aw M A) {v : Nat}
    (hv : v < n) :
    SetRep (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) M (A.insert v) := by
  have e : (fun w => if w = v / 64 then aw (v / 64) ||| bitAt (v % 64) else aw w) =
      (fun w => if w = v / 64 then aw w ||| bitAt (v % 64) else aw w) :=
    funext fun w => by by_cases hw : w = v / 64 <;> simp [hw]
  rw [e]; exact NautyVerified.Spec.setRep_insert h hv

theorem lt_mul4 (l : Nat) : BitVec.ofNat 64 l * BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 (4 * l) := by
  rw [show BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **1059-1066**. -/
theorem lt_1059 (t : MachineData) (P : RP) (T : Array Nat) (i first last : Nat) (s : RefineSt P.n)
    (lc q : Nat) (bp : Option Nat) (bs l : Nat) (V : BV) (m : MachineData) (hF : Fixed t P)
    (hA : F1 t P T i first last s lc q bp bs l V m) (hl : l < P.n) (hq : s.queue.size = q)
    (hqn : q < P.n) (hnc : s.numcells + 1 < 2 ^ 31) :
    Eventually (step1 refineSgProg.toExecutable)
      (fun m' => m'.pc = refineSgProg.toExecutable.addrOf (min 1067 1555) ∧
        ∃ V', F2 t P T i first last ({ s with numcells := s.numcells + 1 }.push l) lc q bp bs l
          V' m'.data)
      ⟨m, refineSgProg.toExecutable.addrOf 1059⟩ := by
  have hC := hA.tc
  have hm := hC.at_.mem
  have hrsp := hC.at_.mach.rsp
  have hab := hC.at_.mach.rom.2
  have hn1 := hF.nm.nlt
  have hN := nc_load hm
  have hr10 := hA.r10
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hN ?_
    kaddr; exact hr10.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq hN ?_
    (try kaddr); exact hr10.symm
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm1
  have hX' : dm1 = Mem.storeInt m.dmem P.pnc 4
      ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt) := by
    rw [← hX]; congr 1; (try kaddr); exact hr10
  clear hX
  have hm1 := nc_store hm ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt)
  rw [lt_body_nc (w := V.nc + 1) (by
    rw [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.add_comm]; exact lt_inc_bytes _), ← hX'] at hm1
  have hab1 := hab.store hN (Int.toBytes_length _ _)
    ((1#32 + BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 V.nc))).toInt)
  rw [← hX'] at hab1
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax1 : s1.regs.rax.toBitVec = BitVec.ofNat 64 (l / 64) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, pk_lo32, hA.rax,
      pk_sext (show l / 64 < 2147483648 by omega)]
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 (l % 64) := by subst hs1; exact hA.rsi
  have e1 : s1.regs.rsp = m.regs.rsp ∧ s1.df = m.df ∧ s1.rom = m.rom ∧ s1.dmem = dm1 ∧
      s1.regs.r15 = m.regs.r15 ∧ s1.regs.r12 = m.regs.r12 ∧ s1.regs.rbx = m.regs.rbx ∧
      s1.regs.rdi = m.regs.rdi ∧ s1.regs.r10 = m.regs.r10 ∧ s1.regs.r11 = m.regs.r11 ∧
      s1.regs.r13 = m.regs.r13 ∧ s1.regs.r8 = m.regs.r8 ∧ s1.regs.r14 = m.regs.r14 ∧
      s1.regs.rcx = m.regs.rcx ∧ s1.regs.rbp = m.regs.rbp ∧ s1.regs.r9 = m.regs.r9 := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e1
  rw [← e4] at hm1 hab1
  refine lt_rom1061 s1 (l % 64) (Nat.mod_lt _ (by decide)) (by rw [e3]; exact hC.at_.mach.rom.1)
    hab1 hrsi1 ?_
  -- 1062: active[l / 64] |= bit
  have hiM : l / 64 < P.M := by have := hF.nm.nM; omega
  obtain ⟨Fa, ha⟩ := aw_load hm1 hiM
  have hr12 : s1.regs.r12.toBitVec = P.pact := by rw [e6]; exact hA.r12
  have hAa : s1.regs.r12.toBitVec + BitVec.ofInt 64 (s1.regs.rax.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 P.pact (l / 64) := by
    rw [hr12, hrax1, pk_idx8 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hr12, hrax1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro _
  sym =>
  kstep 0
  case h_mem => tactic =>
    refine at_eq ha ?_
    kaddr
    rw [hr12, hrax1, pk_ca]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  have hV8 : (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (Track4.words V.aw (l / 64)))) |||
      bitAt (l % 64)) = V.aw (l / 64) ||| bitAt (l % 64) := by
    rw [Track4.words, pk_word]
  rw [hAa, hV8]
  have hm2 := aw_store hm1 hiM (V.aw (l / 64) ||| bitAt (l % 64))
  have hab2 := hab1.store ha (Int.toBytes_length _ _) (V.aw (l / 64) ||| bitAt (l % 64)).toInt
  generalize Mem.storeInt s1.dmem (cellAddr 8 P.pact (l / 64)) 8
    (V.aw (l / 64) ||| bitAt (l % 64)).toInt = dm2 at hm2 hab2 ⊢
  obtain ⟨V2, hV2, hm2'⟩ : ∃ V2, V2 = _ ∧ Body P V2 dm2 := ⟨_, rfl, hm2⟩
  clear hm2
  -- 1063-1064: slot 0x24 = q + 1
  have hdi := congrArg BitVec.toNat hA.rdi
  simp only [BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at hdi
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax2 : s2.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (q + 1) := by
    subst hs2
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv,
      ofNat_toNat_u64, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), e8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    simp only [UInt64.toNat_toBitVec] at *
    simp
    omega
  have f1 : s2.regs.rsp = m.regs.rsp ∧ s2.df = m.df ∧ s2.rom = m.rom ∧ s2.dmem = dm2 ∧
      s2.regs.r15 = m.regs.r15 ∧ s2.regs.r12 = m.regs.r12 ∧ s2.regs.rbx = m.regs.rbx ∧
      s2.regs.rdi = m.regs.rdi ∧ s2.regs.r10 = m.regs.r10 ∧ s2.regs.r11 = m.regs.r11 ∧
      s2.regs.r13 = m.regs.r13 ∧ s2.regs.r8 = m.regs.r8 ∧ s2.regs.r14 = m.regs.r14 ∧
      s2.regs.rcx = m.regs.rcx ∧ s2.regs.rbp = m.regs.rbp ∧ s2.regs.r9 = m.regs.r9 := by
    subst hs2; exact ⟨e1, e2, e3, rfl, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩ := f1
  rw [← f4] at hm2' hab2
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm2' .s24).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm3
  obtain ⟨hm3, hab3⟩ := bfr_st hm2' hab2 .s24 hX
    (by kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 36) = 36#64 from rfl]; rfl) rfl
  clear hX
  obtain ⟨V3, hV3, hm3'⟩ : ∃ V3, V3 = _ ∧ Body P V3 dm3 := ⟨_, rfl, hm3⟩
  clear hm3
  -- 1065-1066: ACTIVE[q] = l
  have h40 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes RSF.s40.width (V3.fr .s40))) = P.p2 := by
    rw [show RSF.s40.width = 8 from rfl, ofInt_ofBytes_toBytes 64 8 rfl]; subst hV3 hV2; lt_fs; exact hC.s40
  have hq2 : q < P.c2 := Nat.lt_of_lt_of_le hqn hF.c2
  have hrdi2 : s2.regs.rdi.toBitVec = BitVec.ofNat 64 q := by rw [f8]; exact hA.rdi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm3' .s40).choose_spec ?_
    kaddr; rw [f1, hrsp, show BitVec.ofInt 64 (Int64.toInt 64) = 64#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, h40]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (w2_load hm3' hq2).choose_spec ?_
    kaddr; rw [hrdi2, pk_ca, lt_mul4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 4 _ = dm4
  have hX' : dm4 = Mem.storeInt dm3 (cellAddr 4 P.p2 q) 4 (l : Int) := by
    rw [← hX]; congr 1
    · kaddr; rw [hrdi2, pk_ca, lt_mul4]
    · rw [f14]; exact lt_st32 (by omega) _ hA.rcx
  clear hX
  obtain ⟨hm4, hab4⟩ := bw2_st hm3' hab3 hq2 hX'.symm rfl
  have hV4 : ({ V3 with w2 := upd V3.w2 q (l : Int) } : BV) =
      ({ V with
        nc := V.nc + 1
        aw := fun w => if w = l / 64 then V.aw (l / 64) ||| bitAt (l % 64) else V.aw w
        fr := setF V.fr .s24 (BitVec.ofNat 32 s2.regs.rax.toNat).toInt
        w2 := upd V.w2 q (l : Int) } : BV) := by
    subst hV3 hV2; rfl
  rw [hV4] at hm4
  refine .done _ ⟨rfl, ({ V with
        nc := V.nc + 1
        aw := fun w => if w = l / 64 then V.aw (l / 64) ||| bitAt (l % 64) else V.aw w
        fr := setF V.fr .s24 (BitVec.ofNat 32 s2.regs.rax.toNat).toInt
        w2 := upd V.w2 q (l : Int) } : BV), ?_⟩
  have hq' : (({ s with numcells := s.numcells + 1 } : RefineSt P.n).push l).queue.size = q + 1 := by
    simp [RefineSt.push, hq]
  have hrq : RepQ P ({ V with
        nc := V.nc + 1
        aw := fun w => if w = l / 64 then V.aw (l / 64) ||| bitAt (l % 64) else V.aw w
        fr := setF V.fr .s24 (BitVec.ofNat 32 s2.regs.rax.toNat).toInt
        w2 := upd V.w2 q (l : Int) } : BV) (({ s with numcells := s.numcells + 1 } : RefineSt P.n).push l) := by
    refine ⟨hC.rq.lab, hC.rq.ptn, ?_, lt_aw_insert hC.rq.act hl, hC.rq.starts, ?_,
      ⟨hC.rq.marks.st1, hC.rq.marks.st2, hC.rq.marks.mk1, hC.rq.marks.mk2, hC.rq.marks.hits⟩,
      hC.rq.ptnSmall⟩
    · show V.nc + 1 = ((s.numcells + 1 : Nat) : Int); rw [hC.rq.nc]; push_cast; rfl
    · intro j hj
      rw [hq'] at hj
      show upd V.w2 q (l : Int) j = ((s.queue.push l)[j]! : Int)
      rw [push_getElem! _ _ _ (by omega), upd, hq]
      by_cases e : j = q
      · subst e; simp
      · rw [if_neg e, if_neg e]; exact hC.rq.queue j (by omega)
  have cne : ∀ g, g ≠ .s24 → setF V.fr .s24 (BitVec.ofNat 32 s2.regs.rax.toNat).toInt g = V.fr g :=
    fun g hg => by simp [setF, hg]
  exact
    { tc := ⟨⟨⟨by dsimp only; rw [f1]; exact hrsp, by dsimp only; rw [f2]; exact hC.at_.mach.df,
        ⟨by dsimp only; rw [f3]; exact hC.at_.mach.rom.1, hab4⟩⟩,
        lt_frOk hC.at_.fr fun g hg => cne g (by simp at hg; rcases hg with h|h|h|h|h|h|h|h|h|h <;> simp [h]),
        hm4⟩, hrq, hC.hits, hC.cells,
        by dsimp only; rw [cne _ (by decide)]; exact hC.s74, by dsimp only; rw [cne _ (by decide)]; exact hC.s18,
        by dsimp only; rw [cne _ (by decide)]; exact hC.s30, by dsimp only; rw [cne _ (by decide)]; exact hC.s40,
        by dsimp only; rw [cne _ (by decide)]; exact hC.s10, by dsimp only; rw [cne _ (by decide)]; exact hC.s70,
        by dsimp only; rw [f5]; exact hC.lab, by dsimp only; rw [f7]; exact hC.hitsp, by dsimp only; rw [f10]; exact hC.r11,
        by dsimp only; rw [f11]; exact hC.r13⟩
      r8 := by dsimp only; rw [f12]; exact hA.r8
      rdi := hrdi2
      r14 := by dsimp only; rw [f13]; exact hA.r14
      rcx := by dsimp only; rw [f14]; exact hA.rcx
      rbp := by dsimp only; rw [f15]; exact hA.rbp
      r9 := by dsimp only; rw [f16]; exact hA.r9
      s24 := by
        dsimp only; lt_fs; rw [BitVec.ofInt_toInt, pk_lo32]; exact hrax2
      s48 := by dsimp only; rw [cne _ (by decide)]; exact hA.s48
      s28 := by dsimp only; rw [cne _ (by decide)]; exact hA.s28
      s38 := by dsimp only; rw [cne _ (by decide)]; exact hA.s38
      r12 := by dsimp only; rw [f6]; exact hA.r12
      r10 := by dsimp only; rw [f9]; exact hA.r10 }

end
end Track4.Sp.Fn.RefineSg
