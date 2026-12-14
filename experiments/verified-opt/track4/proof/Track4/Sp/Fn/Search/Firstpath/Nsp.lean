import Track4.Sp.Fn.Search.Firstpath.RetProc

/-!
# `firstpathnode0`: the short-prune test (index 196 to 199 or 345)

`seg_nsp`: `if (needshortprune)` jumps to the `shortprune` call (`L4034e8`, index 345), else
falls through to the `ptn` rescan (`L4032d4`, index 199). The flag is `bssOf .needshortprune`.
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

section N
attribute [local instance] chunk020_layout

theorem c20a197 : chunk020.toExecutable.addrOf 197 = 0x40331c := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Index 196 to 199 or 345**: the `needshortprune` test. -/
theorem seg_nsp (s : MachineData) {n : Nat} (S : SLoc) (ctx : Hex.SparseGraph n)
    (st : Search n) (pre nsp : Bool) (chain : List TcNode) (Y : Mem 64 → Prop)
    (hm : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ Y) :
    Eventually (step1 chunk020.toExecutable) (fun t =>
      t.pc = chunk020.toExecutable.addrOf (if nsp then 345 else 199) ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧ t.data.regs.rax = s.regs.rax ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15 ∧ t.data.dmem = s.dmem)
      ⟨s, chunk020.toExecutable.addrOf 196⟩ := by
  obtain ⟨fr, F, h1⟩ := NautyStatics.load hm .needshortprune
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a197]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 2
  tactic =>
  rename_i z1 _
  cases nsp
  · have hz : z1 = 0#32 := by
      simp (config := { zetaDelta := true }) only [show bssOf S n st false (chainHead chain) fr
        NautyF.needshortprune = 0 from rfl]
      decide
    clear_value z1; subst hz
    simp only [show (!(0#32 == BitVec.zero 32)) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hz : z1 = 1#32 := by
      simp (config := { zetaDelta := true }) only [show bssOf S n st true (chainHead chain) fr
        NautyF.needshortprune = 1 from rfl]
      decide
    clear_value z1; subst hz
    simp only [show (!(1#32 == BitVec.zero 32)) = true by decide, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end N

end Track4.Sp.Search.Firstpath
