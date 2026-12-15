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

end

end Track3.Isautom.Ex
