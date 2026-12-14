import Track4.Sp.Fn.Search.Firstpath.Epi
import Track4.Sp.Fn.NvWrite

/-!
# `firstpathnode0`: the hooks after the sweep (index 257 to 285)

`seg_t2`: `if (domarkers) writemarker(…)` is not taken (`bssOf .domarkers = 0`: the call at
`0x4035d1` is unreached), `if (userlevelproc) (*userlevelproc)(…)` is not taken
(`bssOf .userlevelproc = 0`: the call at `0x40344a` is unreached), then `eax = level - 1`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Hex.GraphIso.Nauty (VSet)
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section T2
attribute [local instance] chunk020_layout

theorem c20a259 : chunk020.toExecutable.addrOf 259 = 0x403400 := by decide
theorem c20a263 : chunk020.toExecutable.addrOf 263 = 0x40340f := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The two hook tests and `return level - 1`** (index 257 to 285). -/
theorem seg_t2 (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop) (level : Nat)
    (h1 : 1 ≤ level) (hl : level < 2 ^ 31)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf 285 ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (level - 1))
      ⟨s, chunk020.toExecutable.addrOf 257⟩ := by
  obtain ⟨fr1, F1, hd⟩ := NautyStatics.load hm .domarkers
  obtain ⟨fr2, F2, hu⟩ := NautyStatics.load hm .userlevelproc
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a259]
    exact sep_at hd (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z1 _
  have hz : z1 = 0#32 := by
    simp (config := { zetaDelta := true }) only [show bssOf S n st nsp (chainHead chain) fr1
      NautyF.domarkers = 0 from rfl]
    decide
  clear_value z1; subst hz
  simp only [show (!(0#32 == BitVec.zero 32)) = false by decide, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a263]
    exact sep_at hu (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv2 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .userlevelproc)
      (bssOf S n st nsp (chainHead chain) fr2 .userlevelproc))) = 0#64 := by
    rw [show nautyR.width .userlevelproc = 8 from rfl, ofInt_bytes8]; rfl
  simp only [hv2]
  sym =>
  kstep 2
  tactic =>
  rename_i z2 _
  have hz : z2 = 0#64 := by
    simp (config := { zetaDelta := true }) only
  clear_value z2; subst hz
  simp only [show (0#64 == BitVec.zero 64) = true by decide, ↓reduceIte]
  sym =>
  kstep 2
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero]
  rw [Track4.Sp.Fn.nvw_idx32 _ level 1 _ hrbx h1 hl (by decide)]
  exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

end T2

end Track4.Sp.Search.Firstpath
