import Track4.Sp.Fn.RefineSg.TrivLG

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the partition's exits (875-882, 973-981)
-/

namespace Track4.Sp.Fn.RefineSg
open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph sortCells splitSingleton)
open NautyVerified.Proofs.Sparse.Refine.Trivial (markStep markScan partStep revStep cellT)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem tl_lea_m1 (r : UInt64) (c : Nat) (hr : r.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hc : c < 2 ^ 31) (h0 : 0 < c) :
    (r.toBitVec.toNat + (2 ^ 64 - 1)) % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = (c - 1) % 2 ^ 64 := by
  have := congrArg BitVec.toNat hr
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

theorem tl_i64m1 : Int64.toInt (-1) = -1 := rfl

theorem tl_m1mod : ((-1 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - 1 := rfl

theorem tl_m1bv : BitVec.ofInt 64 (Int64.toInt (-1)) = 18446744073709551615#64 := rfl

theorem tl_lea_m1' (r : BitVec 64) (c : Nat) (hr : r.setWidth 32 = BitVec.ofNat 32 c)
    (hc : c < 2 ^ 31) (h0 : 0 < c) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (r + 18446744073709551615#64)) =
      BitVec.ofNat 64 (c - 1) := by
  bv_omega

theorem tl_bz (c : Nat) (h : c < 2 ^ 32) : (BitVec.ofNat 32 c == BitVec.zero 32) = decide (c = 0) := by
  by_cases hc : c = 0
  · subst hc; rfl
  · rw [decide_eq_false hc]
    apply beq_false_of_ne
    intro he
    rw [show BitVec.zero 32 = 0#32 from rfl] at he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
    omega

theorem TLS.trh {a b c : MachineData} (h1 : TLS a b) (h2 : TLS b c) : TLS a c :=
  ⟨h1.rsp.trans h2.rsp, h1.df.trans h2.df, h1.rom.trans h2.rom, h1.r15.trans h2.r15,
    h1.r12.trans h2.r12, h1.r11.trans h2.r11, h1.r9.trans h2.r9, h1.r13.trans h2.r13,
    h1.r14.trans h2.r14, h1.rbp.trans h2.rbp⟩

/-- `TLC` for a model state agreeing on what `Rep` and the marks see. -/
theorem TLC.cg {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w w' : RefineSt P.n} {V : BV}
    {s : MachineData} (h : TLC t P L q w V s) (hl : w'.lab = w.lab)
    (hp : w'.ptn = w.ptn) (hn : w'.numcells = w.numcells) (ha : w'.active = w.active)
    (hs : w'.cellstart = w.cellstart) (hq : w'.queue = w.queue) (hvm : w'.vmarks = w.vmarks) :
    TLC t P L q w' V s :=
  ⟨h.at_, tl_rep_congr h.rep hl hp hn ha hs hq, h.regs, h.s10, h.s30, h.s38, h.s48, h.r9, h.r13,
    h.r14, h.rbp, by rw [hvm]; exact h.mk2, h.w4, h.hq⟩

/-- A touched cell without hits: the partition and the hashes only. -/
theorem tl_cell_nohit {n : Nat} (level first : Nat) (u : RefineSt n)
    (h : (tlpz u first).2.2.size = 0) :
    cellT level 1 first u = { u with
      lab := (tlpz u first).1
      longcode := Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) 0 } := by
  rw [tl_cell_eq]
  have h' : (partAt u.vmarks 1 first u.lab (u.cellend[first]! + 1 - first)).2.2.size = 0 := h
  unfold fixRes
  rw [if_neg (by simp [h'])]
  simp only [midSt, h']
  rfl

variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **875-882**: the partition ended on an untouched vertex. -/
theorem tl_875 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hE : E1 t P L q u first V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 954 1555) ∧
        ∃ V', TLH t P L q (cellT P.level 1 first u) V' m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf 883 ∧ ∃ V', TLR0 t P L q u first V' m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 875⟩ := by
  have hC := hE.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hrsp := hC.at_.mach.rsp
  have hlc := mash_lt u.longcode first
  have hrdi := hE.pk.rdi
  sym =>
  kstep 3
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) (tlpz u first).2.2.size) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, hrdi, tb_xor _ hlc,
      BitVec.ofInt_toInt, Int.mul_one, show Int64.toInt 0 = 0 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, BitVec.setWidth_eq,
      ofNat_toNat_u64,
      show ((1 : Nat) : Int) = 1 from rfl]
    rw [BitVec.add_comm, te_mash2 _ _ _ hE.r8]
    apply BitVec.eq_of_toNat_eq
    have := mash_lt (Hex.GraphIso.Nauty.mash u.longcode first) (tlpz u first).2.2.size
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g1 : s1.dmem = s.dmem ∧ s1.regs.rdx = s.regs.rdx ∧ s1.regs.r8 = s.regs.r8 ∧
      s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3, g4⟩ := g1
  rw [← g1] at hm hab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [e1.rsp, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by kaddr; rw [e1.rsp, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  have hn1 := hF.nm.nlt
  have hfe := hCF.fe
  have hen := hCF.en
  obtain ⟨hzs, hzb, hzsum, hzh⟩ := tl_pa_inv u.vmarks 1 first u.lab hCF.labs hCF.labb
    (u.cellend[first]! + 1 - first) (by omega)
  change (tlpz u first).1.size = P.n at hzs
  change ∀ i < P.n, (tlpz u first).1[i]! < P.n at hzb
  change (tlpz u first).2.1 + (tlpz u first).2.2.size = first + (u.cellend[first]! + 1 - first) at hzsum
  change ∀ i < (tlpz u first).2.2.size, (tlpz u first).2.2[i]! < P.n at hzh
  have hr8 := hE.r8
  rw [← g3] at hr8
  generalize hZ : tlpz u first = Z at hE hzs hzb hzsum hzh hr8 ⊢
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, tl_m1bv]
  -- keep the kernel from unfolding `x + 2^64 - 1` when comparing register files
  generalize hw : (18446744073709551615#64 : BitVec 64) = w
  generalize hvv : BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.ofInt 64 (BitVec.ofNat 64 s1.regs.r8.toNat).toInt + BitVec.ofInt 64 0 + w)) = vv
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax2 : 0 < Z.2.2.size → s2.regs.rax.toBitVec = BitVec.ofNat 64 (Z.2.2.size - 1) := by
    intro h0
    subst hs2
    rw [← hvv, ← hw]
    simp only [ofNat_toNat_u64, BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact tl_lea_m1' _ _ hr8 (by omega) h0
  -- the register file as a whole: projecting `s2.regs` directly sends the kernel into the
  -- `lea` value
  have hreg : s2.regs = { s1.regs with rax := ⟨vv⟩ } := by subst hs2; rfl
  have e2 : TLS s2 s1 := by
    have hdf : s2.df = s1.df := by subst hs2; rfl
    have hrom : s2.rom = s1.rom := by subst hs2; rfl
    exact ⟨by rw [hreg], hdf, hrom, by rw [hreg], by rw [hreg], by rw [hreg], by rw [hreg],
      by rw [hreg], by rw [hreg], by rw [hreg]⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rdx = s1.regs.rdx ∧ s2.regs.r8 = s1.regs.r8 ∧
      s2.regs.rbx = s1.regs.rbx := by
    refine ⟨by subst hs2; rfl, by rw [hreg], by rw [hreg], by rw [hreg]⟩
  clear hs2
  obtain ⟨f1, f2, f3, f4⟩ := f2
  rw [← f3] at hr8
  sym =>
  kstep 1
  tactic =>
  refine pk_ckpt fun s3 hs3 => ?_
  have hz : s3.status.zf = decide (Z.2.2.size = 0) := by
    subst hs3
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, ofNat_toNat_bv, BitVec.ofNat_toNat,
      hr8, BitVec.and_self]
    exact tl_bz _ (by omega)
  have e3 : TLS s3 s2 := by subst hs3; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hreg3 : s3.regs = s2.regs := by subst hs3; rfl
  have hmem3 : s3.dmem = s2.dmem := by subst hs3; rfl
  clear hs3
  have eS : TLS s3 s := e3.trh (e2.trh e1)
  rw [← f1, ← hmem3] at hm1 hab1
  have hfr := frOk_set hC.at_.fr (f := RSF.s08) (by decide) s1.regs.rax.toBitVec.toInt
  have h08 : BitVec.ofInt 64 (setF V.fr .s08 s1.regs.rax.toBitVec.toInt .s08) = BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) (tlpz u first).2.2.size) := by
    rw [setF_self, BitVec.ofInt_toInt]; exact hrax
  have h28 := hE.pk.s28
  rw [← setF_ne (f := RSF.s08) (g := RSF.s28) V.fr s1.regs.rax.toBitVec.toInt (by decide)] at h28
  have hrbx : s3.regs.rbx.toBitVec = BitVec.ofNat 64 first := by
    rw [hreg3, f4, g4]; exact hE.pk.rbx
  have hrdx : s3.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 Z.2.1 := by
    rw [hreg3, f2, g2]; rw [← hZ]; exact hE.rdx
  rw [← hreg3] at hr8
  have hC3 := hC.re (V' := { V with fr := setF V.fr .s08 s1.regs.rax.toBitVec.toInt })
    (w' := { u with lab := (tlpz u first).1 }) hm1 hab1 eS.rom eS.df eS.rsp eS.r15 eS.r12 eS.r11
    eS.r9 eS.r13 eS.r14 eS.rbp hfr (rep_fr hC.rep .s08 (by decide) _)
    (setF_ne (f := RSF.s08) (g := RSF.s10) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s30) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s38) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s48) V.fr s1.regs.rax.toBitVec.toInt (by decide)) rfl rfl rfl rfl
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases h0 : Z.2.2.size = 0
  · simp only [decide_eq_true h0, ↓reduceIte]
    subst hZ
    rw [tl_cell_nohit P.level first u h0]
    rw [h0] at h08
    refine .done _ (Or.inl ⟨rfl, _, ⟨hC3.cg rfl rfl rfl rfl rfl rfl rfl, h08, mash_lt _ _⟩⟩)
  · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte]
    have hrax3 : s3.regs.rax.toBitVec = BitVec.ofNat 64 (Z.2.2.size - 1) := by
      rw [hreg3]; exact hrax2 (by omega)
    subst hZ
    exact .done _ (Or.inr ⟨rfl, _, ⟨hC3, hE.w3, h08, h28, hrbx, hrdx, hr8, hrax3, Nat.pos_of_ne_zero h0⟩⟩)

set_option maxHeartbeats 8000000 in
/-- **973-981**: the partition ended on a touched vertex. -/
theorem tl_973 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hE : TLE2 t P L q u first V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      m.pc = refineSgProg.toExecutable.addrOf (min 883 1555) ∧ ∃ V', TLR0 t P L q u first V' m.data)
      ⟨s, refineSgProg.toExecutable.addrOf 973⟩ := by
  have hC := hE.c
  have hm := hC.at_.mem
  have hab := hC.at_.mach.rom.2
  have hrsp := hC.at_.mach.rsp
  have hlc := mash_lt u.longcode first
  have hrdi := hE.pk.rdi
  have hn1 := hF.nm.nlt
  have hfe := hCF.fe
  have hen := hCF.en
  obtain ⟨hzs, hzb, hzsum, hzh⟩ := tl_pa_inv u.vmarks 1 first u.lab hCF.labs hCF.labb
    (u.cellend[first]! + 1 - first) (by omega)
  change (tlpz u first).2.1 + (tlpz u first).2.2.size = first + (u.cellend[first]! + 1 - first) at hzsum
  have hr10 := hE.r10
  have hr8 := hE.r8
  have hrcx := hE.rcx
  have hpos := hE.pos
  generalize hZ : tlpz u first = Z at hE hzsum hr10 hr8 hrcx hpos ⊢
  sym =>
  kstep 4
  tactic =>
  refine pk_ckpt fun s1 hs1 => ?_
  have hrax : s1.regs.rax.toBitVec = BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) Z.2.2.size) := by
    subst hs1
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero, hrdi, tb_xor _ hlc,
      BitVec.ofInt_toInt, Int.mul_one, show Int64.toInt 0 = 0 from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, BitVec.setWidth_eq,
      ofNat_toNat_u64, show ((1 : Nat) : Int) = 1 from rfl]
    rw [BitVec.add_comm, te_mash2 _ _ _ hr10]
    apply BitVec.eq_of_toNat_eq
    have := mash_lt (Hex.GraphIso.Nauty.mash u.longcode first) Z.2.2.size
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hrdx : s1.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 Z.2.1 := by
    subst hs1
    have hc' := congrArg BitVec.toNat hrcx
    simp only [BitVec.toNat_ofNat] at hc'
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show s.regs.rcx.toNat = s.regs.rcx.toBitVec.toNat from rfl]
    omega
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g1 : s1.dmem = s.dmem ∧ s1.regs.r10 = s.regs.r10 ∧ s1.regs.r8 = s.regs.r8 ∧
      s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hs1
  obtain ⟨g1, g2, g3, g4⟩ := g1
  rw [← g1] at hm hab
  rw [← g2] at hr10
  rw [← g3] at hr8
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq (fr_load hm .s08).choose_spec ?_
    kaddr; rw [e1.rsp, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  generalize hX : Mem.storeInt _ _ 8 _ = dm1
  obtain ⟨hm1, hab1⟩ := bfr_st hm hab .s08 hX
    (by kaddr; rw [e1.rsp, hrsp, show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from rfl]; rfl) rfl
  clear hX
  have hzc : Z.2.2.size < 2 ^ 31 := by omega
  sym =>
  kstep 2
  tactic =>
  refine pk_ckpt fun s2 hs2 => ?_
  have hrax2 : s2.regs.rax.toBitVec = BitVec.ofNat 64 (Z.2.2.size - 1) := by
    have h' := congrArg BitVec.toNat hr8
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show s1.regs.r8.toNat = s1.regs.r8.toBitVec.toNat from rfl]
    omega
  have hr82 : s2.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 Z.2.2.size := by
    have h' := congrArg BitVec.toNat hr10
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
    subst hs2
    simp (config := { zetaDelta := true }) only [ofNat_toNat_bv, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show s1.regs.r10.toNat = s1.regs.r10.toBitVec.toNat from rfl]
    omega
  have e2 : TLS s2 s1 := by subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have f2 : s2.dmem = dm1 ∧ s2.regs.rdx = s1.regs.rdx ∧ s2.regs.rbx = s1.regs.rbx := by
    subst hs2; exact ⟨rfl, rfl, rfl⟩
  clear hs2
  obtain ⟨f1, f2, f4⟩ := f2
  have eS : TLS s2 s := e2.trh e1
  rw [← f1] at hm1 hab1
  have hfr := frOk_set hC.at_.fr (f := RSF.s08) (by decide) s1.regs.rax.toBitVec.toInt
  have h08 : BitVec.ofInt 64 (setF V.fr .s08 s1.regs.rax.toBitVec.toInt .s08) = BitVec.ofNat 64
      (Hex.GraphIso.Nauty.mash (Hex.GraphIso.Nauty.mash u.longcode first) Z.2.2.size) := by
    rw [setF_self, BitVec.ofInt_toInt]; exact hrax
  have h28 := hE.pk.s28
  rw [← setF_ne (f := RSF.s08) (g := RSF.s28) V.fr s1.regs.rax.toBitVec.toInt (by decide)] at h28
  have hrbx : s2.regs.rbx.toBitVec = BitVec.ofNat 64 first := by
    rw [f4, g4]; exact hE.pk.rbx
  rw [← f2] at hrdx
  have hC3 := hC.re (V' := { V with fr := setF V.fr .s08 s1.regs.rax.toBitVec.toInt })
    (w' := { u with lab := (tlpz u first).1 }) hm1 hab1 eS.rom eS.df eS.rsp eS.r15 eS.r12 eS.r11
    eS.r9 eS.r13 eS.r14 eS.rbp hfr (rep_fr hC.rep .s08 (by decide) _)
    (setF_ne (f := RSF.s08) (g := RSF.s10) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s30) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s38) V.fr s1.regs.rax.toBitVec.toInt (by decide))
    (setF_ne (f := RSF.s08) (g := RSF.s48) V.fr s1.regs.rax.toBitVec.toInt (by decide)) rfl rfl rfl rfl
  sym =>
  kstep 1
  tactic =>
  subst hZ
  exact .done _ ⟨rfl, _, ⟨hC3, hE.w3, h08, h28, hrbx, hrdx, hr82, hrax2, hpos⟩⟩

end Track4.Sp.Fn.RefineSg
