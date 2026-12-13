import Track4.Sp.Fn.RefineSg.TrivLC

/-!
# `refine_sg`'s trivial pass, the touched-cell loop: the partition's load (849-853)

`TLV`: `lab[first + k]` loaded into `rsi` (854: untouched, 865: touched). `tl_849`.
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

/-- The registers a cell step keeps (and the memory). -/
structure TLS (s' s : MachineData) : Prop where
  rsp : s'.regs.rsp = s.regs.rsp
  df : s'.df = s.df
  rom : s'.rom = s.rom
  r15 : s'.regs.r15 = s.regs.r15
  r12 : s'.regs.r12 = s.regs.r12
  r11 : s'.regs.r11 = s.regs.r11
  r9 : s'.regs.r9 = s.regs.r9
  r13 : s'.regs.r13 = s.regs.r13
  r14 : s'.regs.r14 = s.regs.r14
  rbp : s'.regs.rbp = s.regs.rbp

theorem TLC.cs {t : MachineData} {P : RP} {L : Array Nat} {q : Nat} {w : RefineSt P.n} {V : BV}
    {s s' : MachineData} (h : TLC t P L q w V s) (hmem : s'.dmem = s.dmem) (e : TLS s' s) :
    TLC t P L q w V s' :=
  h.mv hmem e.rom e.df e.rsp e.r15 e.r12 e.r11 e.r9 e.r13 e.r14 e.rbp

/-- The cell's length. -/
abbrev tlln {n : Nat} (u : RefineSt n) (first : Nat) : Nat := u.cellend[first]! + 1 - first

/-- **854 / 865**: `rsi = lab[first + k]`. -/
structure TLV (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) : Prop where
  l : TLP t P L q u first k V s
  rsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 (tlpa u first k).1[first + k]!

/-- The touched test of position `first + k`. -/
abbrev tlhit {n : Nat} (u : RefineSt n) (first k : Nat) : Prop :=
  u.vmarks[(tlpa u first k).1[first + k]!]! = 1

theorem tl_pa_bounds {P : RP} {u : RefineSt P.n} {first k : Nat} (hCF : TLF P u first)
    (hk : k < u.cellend[first]! + 1 - first) :
    first + k < P.n ∧ (tlpa u first k).1[first + k]! < P.n ∧ (tlpa u first k).1.size = P.n ∧
      (∀ i < P.n, (tlpa u first k).1[i]! < P.n) ∧
      (tlpa u first k).2.1 + (tlpa u first k).2.2.size = first + k ∧
      (∀ i < (tlpa u first k).2.2.size, (tlpa u first k).2.2[i]! < P.n) := by
  have he := hCF.en
  have hj : first + k < P.n := by omega
  obtain ⟨h1, h2, h3, h4⟩ := tl_pa_inv u.vmarks 1 first u.lab hCF.labs hCF.labb k (by omega)
  exact ⟨hj, h2 _ hj, h1, h2, h3, h4⟩

/-- `movsx` of a loaded `lab` entry. -/
theorem tl_ldsx {v : Int} {x : Nat} (hv : v = (x : Int)) (hx : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v))) = BitVec.ofNat 64 x := by
  rw [ofInt_ofBytes_toBytes 32 4 rfl, hv, BitVec.ofInt_natCast]
  exact pk_sext hx

theorem tl_pa_succ_n {n : Nat} {u : RefineSt n} {first k : Nat} (h : ¬ tlhit u first k) :
    tlpa u first (k + 1) = ((tlpa u first k).1.set! (tlpa u first k).2.1 (tlpa u first k).1[first + k]!,
      (tlpa u first k).2.1 + 1, (tlpa u first k).2.2) := by
  show partAt u.vmarks 1 first u.lab (k + 1) = _
  rw [partAt_succ]; unfold partStep; rw [if_neg]; simpa using h

theorem tl_pa_succ_h {n : Nat} {u : RefineSt n} {first k : Nat} (h : tlhit u first k) :
    tlpa u first (k + 1) = ((tlpa u first k).1, (tlpa u first k).2.1,
      (tlpa u first k).2.2.push (tlpa u first k).1[first + k]!) := by
  show partAt u.vmarks 1 first u.lab (k + 1) = _
  rw [partAt_succ]; unfold partStep; rw [if_pos]; simpa using h

section St
variable {P : RP} {V : BV} {m m' : Mem 64}

theorem tl_lab_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.n)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.pl i) :
    (m' =⋆ Body P { V with lab := upd V.lab i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := lab_load h hi
  exact ⟨lab_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem tl_ptn_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.n)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.pp i) :
    (m' =⋆ Body P { V with ptn := upd V.ptn i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := ptn_load h hi
  exact ⟨ptn_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem tl_w3_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.c3)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.p3 i) :
    (m' =⋆ Body P { V with w3 := upd V.w3 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := w3_load h hi
  exact ⟨w3_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

theorem tl_w1_st (h : m =⋆ Body P V) (hab : Absent sparseBit 512 m) {i : Nat} (hi : i < P.c1)
    {x : BitVec 64} {v : Int} (hm' : m.storeInt x 4 v = m') (hx : x = cellAddr 4 P.p1 i) :
    (m' =⋆ Body P { V with w1 := upd V.w1 i v }) ∧ Absent sparseBit 512 m' := by
  subst hm' hx
  obtain ⟨F, hF⟩ := w1_load h hi
  exact ⟨w1_store h hi v, hab.store hF (Int.toBytes_length _ _) v⟩

end St

section
variable [WellFormedLayout refineSgProg]

set_option maxHeartbeats 8000000 in
/-- **849-853**: `rsi = rdx = lab[j]`, `vmark2[lab[j]] == vmark2_val`? -/
theorem tl_849 (t : MachineData) (P : RP) (L : Array Nat) (q : Nat) (u : RefineSt P.n)
    (first k : Nat) (V : BV) (s : MachineData) (hF : Fixed t P) (hCF : TLF P u first)
    (hS : TLP t P L q u first k V s) :
    Eventually (step1 refineSgProg.toExecutable) (fun m =>
      (m.pc = refineSgProg.toExecutable.addrOf (min 854 1555) ∧ ¬ tlhit u first k ∧
        TLV t P L q u first k V m.data) ∨
      (m.pc = refineSgProg.toExecutable.addrOf (min 865 1555) ∧ tlhit u first k ∧
        TLV t P L q u first k V m.data))
      ⟨s, refineSgProg.toExecutable.addrOf 849⟩ := by
  have hC := hS.c
  have hm := hC.at_.mem
  have hn1 := hF.nm.nlt
  obtain ⟨hj, hv, -, -, -, -⟩ := tl_pa_bounds hCF hS.hk
  have hlab : V.lab (first + k) = ((tlpa u first k).1[first + k]! : Int) := hC.rep.lab (first + k) hj
  have hmk := mkRel_get hC.mk2 hF.mc2 hv
  have hrsi := hS.pk
  generalize hx : (tlpa u first k).1[first + k]! = x at hlab hv hmk
  obtain ⟨Fl, hFl⟩ := lab_load hm hj
  obtain ⟨Fm, hFm⟩ := mk2_load hm (Nat.lt_of_lt_of_le hv hF.mc2)
  have el := tl_ldsx hlab (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFl ?_
    kaddr; simp only [cellAddr, hC.regs.lab, hS.rax, show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, el]
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    refine at_eq hFm ?_
    kaddr; simp only [cellAddr, hC.r14, RP.pm2, show BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 from rfl]
    try bv_omega
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  have hb16 : BitVec.ofNat 16 s.regs.r13.toNat = BitVec.ofInt 16 V.st2 := by
    show BitVec.ofNat 16 s.regs.r13.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]; exact hC.r13
  have hst2 := hC.rep.marks.st2
  have hmk2 := hC.rep.marks.mk2 _ (Nat.lt_of_lt_of_le hv hF.mc2)
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 16 2 rfl,
    hb16, tc_eq16 _ _ ⟨hmk2.1, Int.le_trans hmk2.2 hst2.2⟩ ⟨by omega, hst2.2⟩]
  refine pk_ckpt fun s1 hs1 => ?_
  have hrsi1 : s1.regs.rsi.toBitVec = BitVec.ofNat 64 x := by
    subst hs1; simp only [ofNat_toNat_bv]
  have e1 : TLS s1 s := by subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm1 : s1.dmem = s.dmem := by subst hs1; rfl
  have g1 : s1.regs.rax = s.regs.rax ∧ s1.regs.rcx = s.regs.rcx ∧ s1.regs.r8 = s.regs.r8 ∧
      s1.regs.rdi = s.regs.rdi ∧ s1.regs.rbx = s.regs.rbx := by
    subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := g1
  have hPV : TLV t P L q u first k V s1 :=
    ⟨⟨hC.cs hm1 e1, hS.w3, hS.pk.mv g4 g5, by rw [g1]; exact hS.rax, by rw [g2]; exact hS.rcx,
      by rw [g3]; exact hS.r8, hS.hk⟩, by rw [hrsi1, hx]⟩
  have hz : s1.status.zf = decide (V.mk2 x = V.st2) := by subst hs1; rfl
  clear hs1
  sym =>
  kstep 1
  tactic =>
  simp only [Kraken.Effects.All, hz]
  by_cases hh : V.mk2 x = V.st2
  · simp only [decide_eq_true hh, ↓reduceIte]
    exact .done _ (Or.inr ⟨rfl, by show u.vmarks[(tlpa u first k).1[first + k]!]! = 1; rw [hx]; exact hmk.1 hh, hPV⟩)
  · simp only [decide_eq_false hh, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨rfl, by show ¬ u.vmarks[(tlpa u first k).1[first + k]!]! = 1; rw [hx]; exact fun h => hh (hmk.2 h), hPV⟩)

end

end Track4.Sp.Fn.RefineSg
