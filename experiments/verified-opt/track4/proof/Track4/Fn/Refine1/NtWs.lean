import Track4.Fn.Refine1.HeadDense
import Track4.Fn.Refine1.NtPure
import Track4.Fn.Refine1.TrivialPure
import Track4.Fn.Refine1.Trivial

/-!
# The nontrivial pass's splitter set (`0x408948`, indices 81 to 91)

`workset[0] = 0; for (i = split1; i <= split2; ++i) workset[0] |= bit[lab[i]]`: the word
`rdx` represents `worksetOf n lab split1 split2` at index 91. One iteration is three blocks,
since the `bit[]` load (index 87, from `.rodata`) is a read-only-memory load.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep SetwordsMem bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

namespace Track4.Fn.Refine1

open Track4.NautyState Track4.Dense Track4.RefineC Track4.Fn

/-- The splitter set after its first `k` members (Clight `wsPre`). -/
def wsPre {n : Nat} (lab : Array Nat) (split1 k : Nat) : VSet n :=
  (List.range k).foldl (fun w o => w.insert lab[split1 + o]!) .empty

theorem wsPre_succ {n : Nat} (lab : Array Nat) (split1 k : Nat) :
    (wsPre lab split1 (k + 1) : VSet n) = (wsPre lab split1 k : VSet n).insert lab[split1 + k]! := by
  simp [wsPre, List.range_succ]

theorem worksetOf_eq {n : Nat} (lab : Array Nat) (lo hi : Nat) :
    Hex.GraphIso.Nauty.worksetOf n lab lo hi = wsPre lab lo (hi + 1 - lo) := rfl

/-- What the splitter-set loop keeps. -/
structure WsF {n : Nat} (E : Env n) (s0 s : MachineData) : Prop where
  dmem : s.dmem = s0.dmem
  rsp : s.regs.rsp = s0.regs.rsp
  df : s.df = s0.df
  rom : s.rom = s0.rom
  r15 : s.regs.r15 = s0.regs.r15
  rdi : s.regs.rdi = s0.regs.rdi
  rax : s.regs.rax = s0.regs.rax
  rsi : s.regs.rsi = s0.regs.rsi
  r9 : s.regs.r9.toBitVec = E.pl

section G
variable [WellFormedLayout refine1Prog]

set_option maxHeartbeats 10000000 in
/-- `mov 0x48(%rsp),%r9; xor %edx,%edx`: `r9 = lab`, `rdx = 0`. -/
theorem blkW0 {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s : MachineData) (hat : At E st w b s) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 84 ∧ WsF E s t.data ∧
        t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx.toBitVec = 0#64)
      ⟨s, refine1Prog.toExecutable.addrOf 81⟩ := by
  obtain ⟨F1, h1⟩ := hat.mem.slot .lab
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    simp only [Int64.reduceToInt, FrameF.off]
    rw [hat.base.rsp]; bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.dmem = s.dmem ∧ s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.regs.r15 = s.regs.r15 ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rax = s.regs.rax ∧
      s'.regs.rsi = s.regs.rsi ∧ s'.regs.rcx = s.regs.rcx := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hr9 : s'.regs.r9.toBitVec = E.pl := by
    subst hs'
    show BitVec.ofInt 64 (Int.ofBytes (Int.toBytes FrameF.lab.width (b .lab))) = _
    simp only [FrameF.width]
    rw [Track4.ofInt_ofBytes_toBytes 64 8 rfl]; exact hat.slots.lab
  have hrdx : s'.regs.rdx.toBitVec = 0#64 := by
    subst hs'; simp (config := { zetaDelta := true }) [BitVec.xor_self]
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1,
    e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1, hr9⟩, e.2.2.2.2.2.2.2.2, hrdx⟩

set_option maxHeartbeats 10000000 in
/-- `movslq (%r9,%rcx,4),%r8; add $1,%rcx`: `r8 = lab[i]`. -/
theorem wsA {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s0 s : MachineData) (i : Nat) (hm : MemAt E b (Body E st w) s0) (hw : WsF E s0 s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 i) (hi : i < n) (hn : n ≤ 64)
    (hlab : st.lab[i]! < 2 ^ 31) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 87 ∧ WsF E s0 t.data ∧
        t.data.regs.r8.toBitVec = BitVec.ofNat 64 st.lab[i]! ∧
        t.data.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1) ∧ t.data.regs.rdx = s.regs.rdx)
      ⟨s, refine1Prog.toExecutable.addrOf 84⟩ := by
  have hm' : MemAt E b (Body E st w) s := by unfold MemAt; rw [hw.dmem]; exact hm
  obtain ⟨F1, h1⟩ := hm'.lab hi
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq h1 ?_
    kaddr
    rw [hw.r9, hrcx, cellAddr, show BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 from rfl]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.dmem = s.dmem ∧ s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.regs.r15 = s.regs.r15 ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rax = s.regs.rax ∧
      s'.regs.rsi = s.regs.rsi ∧ s'.regs.r9 = s.regs.r9 ∧ s'.regs.rdx = s.regs.rdx := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hr8 : s'.regs.r8.toBitVec = BitVec.ofNat 64 st.lab[i]! := by
    subst hs'
    show BitVec.signExtend 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 (arrInt st.lab i)))) = _
    rw [Track4.ofInt_ofBytes_toBytes 32 4 rfl, arrInt, BitVec.ofInt_natCast,
      signExtend_ofNat32 hlab]
  have hrc : s'.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1) := by
    subst hs'
    simp (config := { zetaDelta := true }) only [hrcx, ofNat_toNat_shr0, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, ⟨by rw [e.1, hw.dmem], by rw [e.2.1, hw.rsp],
    by rw [e.2.2.1, hw.df], by rw [e.2.2.2.1, hw.rom], by rw [e.2.2.2.2.1, hw.r15],
    by rw [e.2.2.2.2.2.1, hw.rdi], by rw [e.2.2.2.2.2.2.1, hw.rax],
    by rw [e.2.2.2.2.2.2.2.1, hw.rsi], by rw [e.2.2.2.2.2.2.2.2.1, hw.r9]⟩, hr8, hrc,
    e.2.2.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 10000000 in
/-- `lea -1(%rcx),%r8d; cmp %r8d,%esi; jge L408950`. -/
theorem wsC {n : Nat} (E : Env n) (s0 s : MachineData) (i j : Nat) (hw : WsF E s0 s)
    (hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (i + 1))
    (hrsi : s.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (j - 1))
    (hi : i < 64) (hj : j < 64) (hj1 : 1 ≤ j) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => (i < j ∧ t.pc = refine1Prog.toExecutable.addrOf 84 ∧ WsF E s0 t.data ∧
          t.data.regs.rcx = s.regs.rcx ∧ t.data.regs.rdx = s.regs.rdx) ∨
        (j ≤ i ∧ t.pc = refine1Prog.toExecutable.addrOf 91 ∧ WsF E s0 t.data ∧
          t.data.regs.rdx = s.regs.rdx))
      ⟨s, refine1Prog.toExecutable.addrOf 88⟩ := by
  have hlea : BitVec.setWidth 32 (BitVec.ofInt 64 (BitVec.ofNat 64 s.regs.rcx.toNat).toInt +
      BitVec.ofInt 64 0 + BitVec.ofInt 64 (Int64.toInt (-1))) = BitVec.ofNat 32 i := by
    rw [BitVec.ofInt_toInt, ofNat_toNat_u64, hrcx, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, show BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 from by decide,
      show BitVec.ofNat 64 (i + 1) + -1#64 = BitVec.ofNat 64 i from by bv_omega]
    apply BitVec.eq_of_toNat_eq; simp
  have hlea' : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofInt 64
      (BitVec.ofNat 64 s.regs.rcx.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt (-1)))) = BitVec.ofNat 64 i := by
    rw [hlea]; apply BitVec.eq_of_toNat_eq; simp; omega
  sym => kstep 1; tactic =>
  simp only [address_size]
  rw [hlea']
  sym => kstep 1; tactic =>
  rename_i vs
  have hcnd : (vs.sf == vs.of) = decide (i ≤ j - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      setWidth_setWidth32, ofNat32_toNat, hrsi, sw32r]
    rw [cond_ge32, toInt_ofNat32 (x := i) (by omega), toInt_ofNat32 (x := j - 1) (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value vs
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : i ≤ j - 1
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inl ⟨by omega, rfl, ⟨hw.dmem, hw.rsp, hw.df, hw.rom, hw.r15, hw.rdi, hw.rax,
      hw.rsi, hw.r9⟩, rfl, rfl⟩)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact .done _ (Or.inr ⟨by omega, rfl, ⟨hw.dmem, hw.rsp, hw.df, hw.rom, hw.r15, hw.rdi, hw.rax,
      hw.rsi, hw.r9⟩, rfl⟩)

end G

section Bit
variable [WellFormedLayout refine1Prog]
use_load_rom

set_option maxHeartbeats 10000000 in
/-- `or bit(,%r8,8),%rdx`. -/
theorem wsB {n : Nat} (E : Env n) (s0 s : MachineData) (x : Nat) (hw : WsF E s0 s)
    (hrom : s0.rom = denseImage.romMem) (habs : Absent bitTbl 512 s0.dmem)
    (hr8 : s.regs.r8.toBitVec = BitVec.ofNat 64 x) (hx : x < 64) (hok : E.Ok) :
    Eventually (step1 refine1Prog.toExecutable)
      (fun t => t.pc = refine1Prog.toExecutable.addrOf 88 ∧ WsF E s0 t.data ∧
        t.data.regs.rcx = s.regs.rcx ∧
        t.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec ||| bitAt x)
      ⟨s, refine1Prog.toExecutable.addrOf 87⟩ := by
  sym =>
  kstep 1
  case h_none => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hr8, BitVec.setWidth_eq]
    rw [bit_addr' hx, hw.dmem]
    exact loadInt_none (by decide) (habs (8 * x) (by omega))
  case h_rom => tactic =>
    simp (config := { zetaDelta := true }) only [ofNat_toNat_u64', hr8, BitVec.setWidth_eq]
    rw [bit_addr' hx, hw.rom, hrom]
    exact hok.rom x hx
  kstep 0
  tactic =>
  refine ckpt fun s' hs' => ?_
  have e : s'.dmem = s.dmem ∧ s'.regs.rsp = s.regs.rsp ∧ s'.df = s.df ∧ s'.rom = s.rom ∧
      s'.regs.r15 = s.regs.r15 ∧ s'.regs.rdi = s.regs.rdi ∧ s'.regs.rax = s.regs.rax ∧
      s'.regs.rsi = s.regs.rsi ∧ s'.regs.r9 = s.regs.r9 ∧ s'.regs.rcx = s.regs.rcx := by
    subst hs'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrd : s'.regs.rdx.toBitVec = s.regs.rdx.toBitVec ||| bitAt x := by
    subst hs'
    simp (config := { zetaDelta := true }) only [bitsU, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  clear hs'
  exact .done _ ⟨by first | trivial | rfl, ⟨by rw [e.1, hw.dmem], by rw [e.2.1, hw.rsp],
    by rw [e.2.2.1, hw.df], by rw [e.2.2.2.1, hw.rom], by rw [e.2.2.2.2.1, hw.r15],
    by rw [e.2.2.2.2.2.1, hw.rdi], by rw [e.2.2.2.2.2.2.1, hw.rax],
    by rw [e.2.2.2.2.2.2.2.1, hw.rsi], by rw [e.2.2.2.2.2.2.2.2.1, hw.r9]⟩,
    e.2.2.2.2.2.2.2.2.2, hrd⟩

end Bit

section G2
variable [WellFormedLayout refine1Prog]

/-- The splitter-set loop from member `i`. -/
theorem ws_loop {n : Nat} (E : Env n) (st : RefineSt n) (w : BitVec 64) (b : FrameF → Int)
    (s0 : MachineData) (v j : Nat) (hat : At E st w b s0) (hinv : StInv n E.level st)
    (hok : E.Ok) (hvj : v ≤ j) (hjn : j < n) (hj1 : 1 ≤ j)
    (hrsi : s0.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 (j - 1)) :
    ∀ (N i : Nat) (s : MachineData), j + 1 - i = N → v ≤ i → i ≤ j → WsF E s0 s →
      s.regs.rcx.toBitVec = BitVec.ofNat 64 i →
      SetRep (fun _ => s.regs.rdx.toBitVec) 1 (wsPre st.lab v (i - v) : VSet n) →
      Eventually (step1 refine1Prog.toExecutable)
        (fun t => t.pc = refine1Prog.toExecutable.addrOf 91 ∧ WsF E s0 t.data ∧
          SetRep (fun _ => t.data.regs.rdx.toBitVec) 1
            (Hex.GraphIso.Nauty.worksetOf n st.lab v j))
        ⟨s, refine1Prog.toExecutable.addrOf 84⟩ := by
  have hn := hok.n64
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro i s hN hvi hij hw hrcx hrep
  have hin : i < n := by omega
  have hlab : st.lab[i]! < n := hinv.ok.labOk i (by rw [hinv.ok.labSize]; exact hin)
  refine eventually_trans _ _ _ _
    (wsA E st w b s0 s i hat.mem hw hrcx hin hn (by omega)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hw1, hr8, hrc1, hrd1⟩
  simp only at hpc; subst hpc
  refine eventually_trans _ _ _ _
    (wsB E s0 d1 st.lab[i]! hw1 hat.base.rom.1 hat.base.rom.2 hr8 (by omega) hok) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, hw2, hrc2, hrd2⟩
  simp only at hpc; subst hpc
  have hrep' : SetRep (fun _ => d2.regs.rdx.toBitVec) 1 (wsPre st.lab v (i + 1 - v) : VSet n) := by
    rw [show i + 1 - v = (i - v) + 1 by omega, wsPre_succ, hrd2, hrd1,
      show v + (i - v) = i by omega]
    exact Triv.setRep1_insert hrep hlab hn
  refine eventually_trans _ _ _ _
    (wsC E s0 d2 i j hw2 (by rw [hrc2]; exact hrc1) (by rw [hw2.rsi]; exact hrsi)
      (by omega) (by omega) hj1) ?_
  rintro ⟨d3, pc3⟩ (⟨hlt, hpc, hw3, hrc3, hrd3⟩ | ⟨hge, hpc, hw3, hrd3⟩) <;>
    simp only at hpc <;> subst hpc
  · exact ih (j + 1 - (i + 1)) (by omega) (i + 1) d3 rfl (by omega) (by omega) hw3
      (by rw [hrc3, hrc2]; exact hrc1) (by rw [hrd3]; exact hrep')
  · have hij' : i = j := by omega
    subst hij'
    refine .done _ ⟨rfl, hw3, ?_⟩
    rw [hrd3, worksetOf_eq]; exact hrep'

end G2

end Track4.Fn.Refine1
