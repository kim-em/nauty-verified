import Track4.Fn.Refine1.Access

/-!
# Helpers for the loop test of `refine1`
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-! ## Helpers -/

theorem act_mem {n : Nat} {w : BitVec 64} {A : VSet n} (h : SetRep (fun _ => w) 1 A) {v : Nat}
    (hv : v < 64) : w.getMsbD v = A.mem v := by
  have := h.2 v (by omega)
  simp only [SetwordsMem, Nat.mod_eq_of_lt hv] at this
  exact this

theorem At.congr {n : Nat} {E : Env n} {st : RefineSt n} {w : BitVec 64} {b : FrameF → Int}
    {s s' : MachineData} (h : At E st w b s) (hm : s'.dmem = s.dmem)
    (hr : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = s.df) (hrom : s'.rom = s.rom) :
    At E st w b s' where
  base := ⟨by rw [hr]; exact h.base.rsp, by rw [hdf]; exact h.base.df,
    by rw [RomInv, hrom, hm]; exact h.base.rom⟩
  slots := h.slots
  scal := h.scal
  act := h.act
  mem := by unfold MemAt; rw [hm]; exact h.mem

theorem LevelR15.congr {n : Nat} {E : Env n} {s s' : MachineData} (h : LevelR15 E s)
    (hr : s'.regs.r15 = s.regs.r15) : LevelR15 E s' := by
  unfold LevelR15; rw [hr]; exact h

theorem ofInt32_hint {n : Nat} {b : FrameF → Int} {st : RefineSt n} (h : Scal b st)
    (hh : st.hint < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes FrameF.hint.width
      (b FrameF.hint)))) = BitVec.ofNat 64 st.hint := by
  rw [show FrameF.hint.width = 4 from rfl, Track4.ofInt_ofBytes_toBytes 32 4 rfl, h.hint,
    signExtend_ofNat32 hh]

theorem sub_flags (L P : Nat) (hL : L < 2^31) (hP : P < 2^31) :
    (BitVec.ofNat 32 L - BitVec.ofNat 32 P).msb = decide (L < P) ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P).toInt !=
      (BitVec.ofNat 32 L).toInt - (BitVec.ofNat 32 P).toInt) = false ∧
    ((BitVec.ofNat 32 L - BitVec.ofNat 32 P) == BitVec.zero 32) = decide (L = P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    by_cases h : L < P
    · simp only [h, decide_true, decide_eq_true_eq]; omega
    · simp only [h, decide_false, decide_eq_false_iff_not]; omega
  · rw [bne_eq_false_iff_eq]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat]
    split <;> split <;> split <;> omega
  · by_cases h : L = P
    · subst h; simp
    · have : BitVec.ofNat 32 L - BitVec.ofNat 32 P ≠ 0#32 := by
        intro h0; apply h
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        omega
      simp [h, BitVec.zero, this]

theorem mash_bv (l i : Nat) (hl : l < 2^31) (hi : i < 2^31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((BitVec.ofNat 64 l ^^^ 0x6b1d#64) + BitVec.ofNat 64 i)
      &&& 0x7fff#32) = BitVec.ofNat 64 (Hex.GraphIso.Nauty.mash l i) := by
  have hx : l ^^^ 27421 < 2 ^ 31 := Nat.xor_lt_two_pow hl (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_xor,
    BitVec.toNat_ofNat, Hex.GraphIso.Nauty.mash]
  rw [show (32767 : Nat) = 2 ^ 15 - 1 from rfl]
  rw [Nat.mod_eq_of_lt (show l < 2^64 by omega), show 27421 % 2 ^ 64 = 27421 from rfl,
    Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  generalize hy : (l ^^^ 27421) + i = y
  have hy' : y < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (show y < 2^64 by omega), Nat.mod_eq_of_lt hy',
    show (2 ^ 15 - 1) % 2 ^ 32 = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem setRep_erase {n : Nat} {w : BitVec 64} {A : VSet n} (h : SetRep (fun _ => w) 1 A) {v : Nat}
    (hv : v < 64) : SetRep (fun _ => w &&& ~~~bitAt v) 1 (A.erase v) := by
  refine ⟨h.1, fun u hu => ?_⟩
  have := h.2 u hu
  simp only [SetwordsMem, Nat.mod_eq_of_lt (show u < 64 by omega)] at this ⊢
  rw [VSet.mem_erase, ← this, BitVec.getMsbD_and, BitVec.getMsbD_not,
    NautyVerified.Spec.getMsbD_bitAt hv (by omega)]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv, show u < 64 by omega]

theorem cellEnd_go_eq {ptn : Array Nat} {level j : Nat} (hj : ptn[j]! ≤ level) :
    ∀ fuel i, i ≤ j → j < i + fuel → (∀ k, i ≤ k → k < j → level < ptn[k]!) →
      Hex.GraphIso.Nauty.cellEnd.go ptn level fuel i = j
  | 0, i, h1, h2, _ => by omega
  | fuel + 1, i, h1, h2, h3 => by
    rw [Hex.GraphIso.Nauty.cellEnd.go]
    by_cases hij : i = j
    · subst hij; rw [if_neg (by omega)]
    · rw [if_pos (h3 i (Nat.le_refl _) (by omega))]
      exact cellEnd_go_eq hj fuel (i + 1) (by omega) (by omega) fun k hk1 hk2 => h3 k (by omega) hk2

theorem cellEnd_eq {ptn : Array Nat} {level v j : Nat} (hvj : v ≤ j) (hjs : j < ptn.size)
    (hj : ptn[j]! ≤ level) (hlt : ∀ k, v ≤ k → k < j → level < ptn[k]!) :
    Hex.GraphIso.Nauty.cellEnd ptn level v = j :=
  cellEnd_go_eq hj _ v hvj (by omega) hlt

/-- The state the passes start from: `split1` left `active`, the code took `split1 + split2`. -/
def stS {n : Nat} (st : RefineSt n) (split1 split2 : Nat) : RefineSt n :=
  { st with active := st.active.erase split1,
            longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) }

theorem mash_lt (l i : Nat) : Hex.GraphIso.Nauty.mash l i < 2 ^ 15 := by
  unfold Hex.GraphIso.Nauty.mash
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem StInv.stS {n level : Nat} {st : RefineSt n} (h : StInv n level st) (a c : Nat) :
    StInv n level (stS st a c) :=
  ⟨⟨h.ok.labSize, h.ok.labOk, h.ok.ptnSize, h.ok.ptnEnd⟩, h.ptnSmall, h.ncSmall, h.hint, h.maxpos, by
    show Hex.GraphIso.Nauty.mash _ _ < _
    exact Nat.lt_trans (mash_lt _ _) (by decide)⟩

/-- Name the current state (to state facts about it and continue from a variable). -/
theorem ckpt {exe : Kraken.Executable Instr ConstExpr} {P : MachineState → Prop} {d : MachineData}
    {pc : Int64} (h : ∀ s', s' = d → Eventually (step1 exe) P ⟨s', pc⟩) :
    Eventually (step1 exe) P ⟨d, pc⟩ := h d rfl

/-- Register facts at `L4088da` (index 54) for the splitter `v`. -/
structure PickR (w : BitVec 64) (v : Nat) (d : MachineData) : Prop where
  rcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 v
  rdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 v
  rax : d.regs.rax.toBitVec = bitAt v
  rdx : d.regs.rdx.toBitVec = w

end Track4.Fn.Refine1
