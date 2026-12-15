import Track4.Fn.T3Isautom.ExLoop

/-!
# `t3_iaex`: phase 2's word loop and mask (indices 77..110, 135..138) (Tier A, any layout)

`.Lex_p2` (77): `r11 = 8 m; w = 0; pw = perm`. `.Lex_w` (81): `w ≥ m` → `.Lex_true`; else
`jj = 64 w; r15 = min(n, 64 w + 64); M = 0`. `.Lex_m` (90): `M |= bit jj` for each moved
`jj < r15` (`mloop`). `.Lex_md` (103): `M = 0` → `.Lex_wnext` (135: `++w; pw += 256`);
else `rbp = &g[0][w]; i = 0; (rsp) = 64 w` and on to `.Lex_iA` (111).
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-- `cmovg` after `cmp %b, %a` (`a - b`), small values: `b < a`. -/
theorem jg_cond (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (!(BitVec.ofNat 64 a - BitVec.ofNat 64 b == BitVec.zero 64) &&
      ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).msb ==
        ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).toInt !=
          (BitVec.ofNat 64 a).toInt - (BitVec.ofNat 64 b).toInt))) = decide (b < a) := by
  rw [cond_z64]
  have e : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · intro h; rw [h]
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_decide, BitVec.toNat_sub,
    BitVec.toNat_ofNat, e, ha', hb']
  by_cases h : b < a
  · have h2 : (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by omega
    have h1 : ¬ a = b := by omega
    have h3 : ¬ 2 ^ (64 - 1) ≤ a - b := by omega
    have h4 : 2 * (a - b) < 2 ^ 64 := by omega
    have h5 : 2 * a < 2 ^ 64 := by omega
    have h6 : 2 * b < 2 ^ 64 := by omega
    have h7 : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
    simp only [h2, h1, h, h3, h4, h5, h6, h7, ↓reduceIte]
    simp
  · by_cases he : a = b
    · subst he; simp
    · have h2 : (2 ^ 64 - b + a) % 2 ^ 64 = 2 ^ 64 - (b - a) := by omega
      have h3 : 2 ^ (64 - 1) ≤ 2 ^ 64 - (b - a) := by omega
      have h4 : ¬ 2 * (2 ^ 64 - (b - a)) < 2 ^ 64 := by omega
      have h5 : 2 * a < 2 ^ 64 := by omega
      have h6 : 2 * b < 2 ^ 64 := by omega
      have h7 : ((2 ^ 64 - (b - a) : Nat) : Int) - ((2 ^ 64 : Nat) : Int) = (a : Int) - (b : Int) := by
        omega
      simp only [h2, he, h, h3, h4, h5, h6, h7, ↓reduceIte]
      simp

theorem cell_step (g : BitVec 64) (M i w : Nat) :
    cellAddr 8 g (M * i + w) + BitVec.ofNat 64 (8 * M) = cellAddr 8 g (M * (i + 1) + w) := by
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  rw [Nat.mul_succ]; omega

/-- The frame's slot `S`, weakened. -/
theorem FrS_slot {m : Mem 64} {r : BitVec 64} {b0 b1 b2 b3 b4 b5 : Int} {S S' : Mem 64 → Prop}
    {ra : Int64} {Rest : Mem 64 → Prop} (hS : ∀ m', S m' → S' m')
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S' ra Rest := by
  unfold FrS at h ⊢
  exact sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
    sep_mono hS (fun _ h => h) h) h) h) h) h) h) h

/-- Map W (`.Lex_w`, index 81): word `w`, slot `S` (8 owned bytes). -/
structure MapW (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (w : Nat) (s : MachineData) : Prop where
  fx : Fix2 t ra Rest S s
  slot : ∀ m', S m' → Owned 8 (t.regs.rsp.toBitVec - 56#64) m'
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = pp
  r8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M
  r11 : s.regs.r11.toBitVec = BitVec.ofNat 64 (8 * M)
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 w
  r14 : s.regs.r14.toBitVec = cellAddr 4 pp (64 * w)

/-- Map M (`.Lex_m`, index 90): Map W, `rbx = jj`, `r15 = lim`, `r13 = acc`. -/
structure MapM (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (w lim jj : Nat) (acc : BitVec 64) (s : MachineData) :
    Prop where
  mw : MapW t ra Rest S n M g pp w s
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 jj
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 lim
  r13 : s.regs.r13.toBitVec = acc

/-- The slot of phase 2's row loops: `64 w`. -/
abbrev Sl (t : MachineData) (w : Nat) : Mem 64 → Prop :=
  cell 8 (t.regs.rsp.toBitVec - 56#64) (BitVec.ofNat 64 (64 * w)).toInt

/-- Map I (`.Lex_iA` 111 / `.Lex_iB` 121): row `i` of word `w`, mask `Mw`, limit `lim`. -/
structure MapI (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (w lim : Nat) (Mw : BitVec 64) (i : Nat) (s : MachineData) : Prop where
  mw : MapW t ra Rest (Sl t w) n M g pp w s
  r13 : s.regs.r13.toBitVec = Mw
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 lim
  rbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 i
  rbp : s.regs.rbp.toBitVec = cellAddr 8 g (M * i + w)

section
variable [WellFormedLayout iaexProg]

set_option maxHeartbeats 4000000 in
/-- `.Lex_p2: lea (,%r9,8), %r11; xor %r12d, %r12d; mov %rsi, %r14` (77..80). -/
theorem p2_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (n M : Nat)
    (g pp : BitVec 64) (Q : MachineState → Prop) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrdi : s.regs.rdi.toBitVec = g) (hrsi : s.regs.rsi.toBitVec = pp)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 n) (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 M)
    (hK : Hid <| ∀ s', MapW t ra Rest (Owned 8 (t.regs.rsp.toBitVec - 56#64)) n M g pp 0 s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 81⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 77⟩ := by
  sym =>
  kstep 3
  tactic =>
  rename_i v12 _
  have h12 : v12 = 0#32 := by simp (config := { zetaDelta := true })
  clear_value v12; subst h12
  refine hK.out _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, fun _ h => h, hrdi, hrsi, hr8, hr9, ?_, rfl, ?_⟩
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_toInt_mul, Track4.Fn.ofInt_zero64,
      Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hr9]
    rw [addr_mul]; simp [cellAddr]
  · simp (config := { zetaDelta := true }) only [hrsi, cellAddr]
    simp

set_option maxHeartbeats 4000000 in
/-- `.Lex_w` (81..89): `w ≥ m` → `.Lex_true`; else `jj = 64 w; r15 = min(n, 64 w + 64); M = 0`. -/
theorem w_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (hb : Bnd n M) (w : Nat) (hwM : w ≤ M)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapW t ra Rest S n M g pp w s)
    (hT : Hid <| M ≤ w → ∀ st, Done t Rest ra true st → Q st)
    (hK : Hid <| w < M → ∀ s', MapM t ra Rest S n M g pp w (min n (64 * w + 64)) (64 * w) 0#64 s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 90⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 81⟩ := by
  obtain ⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hs
  have hM : M < 2 ^ 26 := by unfold Bnd at hb; omega
  have hn : n < 2 ^ 31 := by unfold Bnd at hb; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (w < M) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr12, hr9, jb_cond,
      BitVec.toNat_ofNat]
    congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hwm : M ≤ w
  · have hc : st0.cf = false := by rw [hcf]; simp; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact eventually_trans _ _ _ _ (true_spec t ra Rest S _ ⟨hfx.rsp, hfx.df, hfx.mem⟩ hS)
      fun st hst => .done _ (hT.out hwm st hst)
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hw : w < M := by omega
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have hv6 : s.regs.r12.toBitVec <<< 6 = BitVec.ofNat 64 (64 * w) := by
    rw [hr12]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  sym =>
  kstep 4
  tactic =>
  refine hK.out hw _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    ?_, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [shr0_bv, hv6]
  · simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64,
      Track4.Fn.ofNat_toNat_bv, Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hv6, shr0_bv, hr8]
    rw [show BitVec.ofNat 64 (64 * w) + BitVec.ofInt 64 (Int64.toInt 64) =
      BitVec.ofNat 64 (64 * w + 64) by rw [BitVec.ofNat_add]; rfl,
      jg_cond _ _ (by omega) (by omega)]
    by_cases h : n < 64 * w + 64
    · simp only [h, decide_true, ↓reduceIte]; congr 1; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
  · simp (config := { zetaDelta := true })

set_option maxHeartbeats 4000000 in
/-- `xor %edx, %edx; cmp %rbx, %rax; cmovne %r10, %rdx; or %rdx, %r13; inc %rbx; jmp .Lex_m`
(97..102), `r10 = bit jj`, `rax = perm[jj]`. -/
theorem m_tail (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (w lim jj : Nat) (acc : BitVec 64) (pj : Nat)
    (hjj : jj < 2 ^ 31) (hpj : pj < 2 ^ 31) (Q : MachineState → Prop) (s : MachineData)
    (hs : MapW t ra Rest S n M g pp w s)
    (hrbx : s.regs.rbx.toBitVec = BitVec.ofNat 64 jj)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 lim) (hr13 : s.regs.r13.toBitVec = acc)
    (hr10 : s.regs.r10.toBitVec = bit jj) (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 pj)
    (hK : Hid <| ∀ s', MapM t ra Rest S n M g pp w lim (jj + 1)
      (acc ||| (if pj = jj then 0#64 else bit jj)) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 90⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 97⟩ := by
  obtain ⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hs
  sym =>
  kstep 6
  tactic =>
  refine hK.out _ ⟨⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩,
    ?_, hr15, ?_⟩
  · simp (config := { zetaDelta := true }) only [hrbx, shr0_bv, ofNat_succ, inc_ofNat]
  · simp (config := { zetaDelta := true }) only [shr0_bv, hr13, hr10, hrax, hrbx, cond_z64,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_self,
      Track4.Fn.ofNat_toNat_bv]
    by_cases h : pj = jj
    · simp [h]
    · have h' : ¬ BitVec.ofNat 64 pj = BitVec.ofNat 64 jj := by
        intro e; apply h
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      simp [h, h']

set_option maxHeartbeats 4000000 in
/-- `.Lex_m` (90..96): `jj ≥ lim` → `.Lex_md` (103); else `rax = perm[jj]`, `r10 = bit jj`,
then `m_tail`. -/
theorem m_head (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (w lim jj : Nat) (hlim : lim ≤ n) (hjj : jj ≤ 64 * M) (acc : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData)
    (hs : MapM t ra (IRest R n M g gw pp perm) S n M g pp w lim jj acc s)
    (hE : Hid <| lim ≤ jj → ∀ s', MapW t ra (IRest R n M g gw pp perm) S n M g pp w s' →
      s'.regs.r13.toBitVec = acc → s'.regs.r15.toBitVec = BitVec.ofNat 64 lim →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 103⟩)
    (hK : Hid <| jj < lim → ∀ s', MapM t ra (IRest R n M g gw pp perm) S n M g pp w lim (jj + 1)
      (acc ||| (if perm[jj]! = jj then 0#64 else bit jj)) s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 90⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 90⟩ := by
  obtain ⟨hmw, hrbx, hr15, hr13⟩ := hs
  have hmw' := hmw
  obtain ⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hmw'
  have hn : n < 2 ^ 31 := by unfold Bnd at hb; omega
  have hM31 : 64 * M < 2 ^ 31 := hb.2
  sym =>
  kstep 1
  tactic =>
  rename_i v0 st0
  have hcf : st0.cf = decide (jj < lim) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hrbx, hr15, jb_cond,
      BitVec.toNat_ofNat]
    congr 1; apply propext; constructor <;> intro h <;> omega
  clear_value v0 st0
  sym =>
  kstep 1
  tactic =>
  by_cases hjm : lim ≤ jj
  · have hc : st0.cf = false := by rw [hcf]; simp; omega
    simp only [hc, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hE.out hjm _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩
      hr13 hr15
  have hc : st0.cf = true := by rw [hcf]; simp; omega
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hjn : jj < n := by omega
  obtain ⟨Fp, hp⟩ := ld_p hfx.mem hjn
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hp ?_
    kaddr
    rw [hrsi, hrbx, addr_mul]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hpj : perm[jj]! < n := hperm jj hjn
  simp only [sx_nat (show perm[jj]! < 2 ^ 31 by omega)]
  have hrbxn : s.regs.rbx.toNat = jj := by
    rw [← UInt64.toNat_toBitVec, hrbx, BitVec.toNat_ofNat]; omega
  sym =>
  kstep 3
  tactic =>
  rename_i cnt
  have hcnt : cnt = jj % 64 := by
    simp (config := { zetaDelta := true }) only [hrbxn, Nat.shiftRight_zero, BitVec.toNat_ofNat,
      BitVec.toNat_setWidth]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  clear_value cnt; subst hcnt
  have K := fun (s' : MachineData) (hs' : MapW t ra (IRest R n M g gw pp perm) S n M g pp w s')
      (h1 : s'.regs.rbx.toBitVec = BitVec.ofNat 64 jj)
      (h2 : s'.regs.r15.toBitVec = BitVec.ofNat 64 lim) (h3 : s'.regs.r13.toBitVec = acc)
      (h4 : s'.regs.r10.toBitVec = bit jj)
      (h5 : s'.regs.rax.toBitVec = BitVec.ofNat 64 perm[jj]!) =>
    m_tail t ra _ S n M g pp w lim jj acc perm[jj]! (by omega) (by omega) Q s' hs' h1 h2 h3 h4 h5
      ⟨hK.out (by omega)⟩
  by_cases h0 : jj % 64 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact K _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ hrbx hr15 hr13 (by simp [bit, h0]) rfl
  · have h1 : (jj % 64 == 0) = false := by simp [h0]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, show jj % 64 < 64 from Nat.mod_lt _ (by omega)]
    sym => kstep 0; tactic =>
    split
    · sym => kstep 0; tactic =>
      exact K _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ hrbx hr15 hr13 rfl rfl
    · sym => kstep 0; tactic =>
      exact K _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ hrbx hr15 hr13 rfl rfl

theorem mloop_zero (P : Par) (lim jj : Nat) (acc : BitVec 64) : mloop P lim jj acc 0 = acc := by
  rw [mloop]

theorem mloop_succ (P : Par) (lim jj : Nat) (acc : BitVec 64) (f : Nat) :
    mloop P lim jj acc (f + 1) = if lim ≤ jj then acc
      else mloop P lim (jj + 1) (acc ||| (if moved P jj then bit jj else 0#64)) f := by
  rw [mloop]

/-- `.Lex_m`, by induction on `mloop`'s fuel. -/
theorem m_loop (t : MachineData) (ra : Int64) (R : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g : BitVec 64) (gw : Nat → BitVec 64) (pp : BitVec 64) (perm : Array Nat)
    (hb : Bnd n M) (hperm : ∀ x < n, perm[x]! < n)
    (w lim : Nat) (hlim : lim ≤ n) (Q : MachineState → Prop) :
    ∀ f jj acc s, lim - jj ≤ f → jj ≤ 64 * M →
      MapM t ra (IRest R n M g gw pp perm) S n M g pp w lim jj acc s →
      Hid (∀ s', MapW t ra (IRest R n M g gw pp perm) S n M g pp w s' →
        s'.regs.r13.toBitVec = mloop (par n M gw perm) lim jj acc f →
        s'.regs.r15.toBitVec = BitVec.ofNat 64 lim →
        Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 103⟩) →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 90⟩ := by
  intro f
  induction f with
  | zero =>
    intro jj acc s hf hjj hs hE
    refine m_head t ra R S n M g gw pp perm hb hperm w lim jj hlim hjj acc Q s hs ⟨?_⟩ ⟨?_⟩
    · intro _ s' h1 h2 h3; exact hE.out s' h1 (by rw [h2, mloop_zero]) h3
    · intro h; omega
  | succ f ih =>
    intro jj acc s hf hjj hs hE
    have hb1 := hb.1
    refine m_head t ra R S n M g gw pp perm hb hperm w lim jj hlim hjj acc Q s hs ⟨?_⟩ ⟨?_⟩
    · intro hl s' h1 h2 h3; exact hE.out s' h1 (by rw [h2, mloop_succ, if_pos hl]) h3
    · intro hl s' hs'
      have hnl : ¬ lim ≤ jj := by omega
      refine ih (jj + 1) _ s' (by omega) (by omega) hs' ⟨fun s'' h1 h2 h3 => hE.out s'' h1 ?_ h3⟩
      rw [h2, mloop_succ, if_neg hnl, moved_par]
      by_cases h : perm[jj]! = jj <;> simp [h]

theorem slot_own {m : Mem 64} {r a : BitVec 64} {b0 b1 b2 b3 b4 b5 : Int} {S : Mem 64 → Prop}
    {ra : Int64} {Rest : Mem 64 → Prop} (hS : ∀ m', S m' → Owned 8 a m')
    (h : m =⋆ FrS r b0 b1 b2 b3 b4 b5 S ra Rest) :
    ∃ bs : List UInt8, bs.length = 8 ∧ ∃ F, m =⋆ Eq (bs.At a) ⋆ F := by
  have h' := FrS_slot hS h
  unfold FrS at h'
  obtain ⟨bs, hl, h2⟩ := Owned.elim (rot7 h')
  exact ⟨bs, hl, _, h2⟩

set_option maxHeartbeats 4000000 in
/-- `.Lex_md` (103..110): `M = 0` → `.Lex_wnext` (135); else `rbp = &g[0][w]; i = 0;
(rsp) = 64 w`, on to `.Lex_iA` (111). -/
theorem md_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (n M : Nat) (g pp : BitVec 64) (hb : Bnd n M) (w lim : Nat) (hw : w < M) (Mw : BitVec 64)
    (Q : MachineState → Prop) (s : MachineData) (hs : MapW t ra Rest S n M g pp w s)
    (hr13 : s.regs.r13.toBitVec = Mw) (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 lim)
    (hZ : Hid <| Mw = 0#64 → ∀ s', MapW t ra Rest S n M g pp w s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 135⟩)
    (hN : Hid <| Mw ≠ 0#64 → ∀ s', MapI t ra Rest n M g pp w lim Mw 0 s' →
      Eventually (step1 iaexProg.toExecutable) Q ⟨s', iaexProg.toExecutable.addrOf 111⟩) :
    Eventually (step1 iaexProg.toExecutable) Q ⟨s, iaexProg.toExecutable.addrOf 103⟩ := by
  obtain ⟨hfx, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩ := hs
  have hM : M < 2 ^ 26 := by unfold Bnd at hb; omega
  sym =>
  kstep 1
  tactic =>
  rename_i v0 _
  have hzf : (v0 == BitVec.zero 64) = decide (Mw = 0#64) := by
    simp (config := { zetaDelta := true }) only [shr0_bv, hr13, BitVec.and_self]
    by_cases h : Mw = 0#64 <;> simp [h, BitVec.zero]
  clear_value v0
  sym =>
  kstep 1
  tactic =>
  by_cases hm : Mw = 0#64
  · simp only [hzf, hm, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hZ.out hm _ ⟨⟨hfx.rsp, hfx.df, hfx.mem⟩, hS, hrdi, hrsi, hr8, hr9, hr11, hr12, hr14⟩
  simp only [hzf, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 4
  tactic =>
  rename_i vb _ cnt
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  have hvb : vb = 0#32 := by simp (config := { zetaDelta := true })
  clear_value cnt vb; subst hcnt hvb
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [show (6 : Nat) < 64 from by decide, show ((6 : Nat) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  have hv6 : s.regs.r12.toBitVec <<< 6 = BitVec.ofNat 64 (64 * w) := by
    rw [hr12]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  obtain ⟨bs, hl, F, hsl⟩ := slot_own hS hfx.mem
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine Track4.sep_at_eq hsl ?_
    kaddr
    rw [hfx.rsp]
  case h_len => exact hl
  tactic =>
  simp (config := { zetaDelta := true }) only [address_size, Track4.Fn.ofNat_toNat_u64,
    BitVec.ofInt_toInt, BitVec.setWidth_eq, Track4.Fn.ofInt_zero64, Track4.Fn.ofNat_toNat_bv,
    Track4.Fn.ofInt_disp_zero, BitVec.add_zero, hfx.rsp, hv6]
  have hmm := st_slot hS hfx.mem (BitVec.ofNat 64 (64 * w)).toInt
  generalize Mem.storeInt s.dmem _ 8 _ = dm at hmm ⊢
  sym => kstep 0; tactic =>
  refine hN.out hm _ ?_
  refine ⟨⟨⟨hfx.rsp, hfx.df, hmm⟩, fun _ h => owned_of_cell h, hrdi, hrsi, hr8, hr9,
    hr11, hr12, hr14⟩, hr13, hr15, rfl, ?_⟩
  show s.regs.rdi.toBitVec + BitVec.ofInt 64 (s.regs.r12.toBitVec.toInt * ((8 : Nat) : Int)) = _
  rw [Track4.Fn.ofInt_toInt_mul, hrdi, hr12, addr_mul]; simp

end

end Track3.Isautom.Ex