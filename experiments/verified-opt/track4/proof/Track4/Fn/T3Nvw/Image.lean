import Track4.Fn.T3Nvw.Main

/-!
# `t3_nvw` in the dense image, at 0x40b700

`chunk082` is `nvwProg` (`chunk082_eq`) = `nvwProgK` at the immediates of `nvwProg_eq`. From
0x40b700 (`nvw_image`): `VDone` (returned with `decimal x ++ [10]` appended, every signed 64-bit
`x`) or `Old` at the old `nv_write` (`denseNvWrite`, 0x4013c0) when `outlen > 65504`.
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell)
open Track4.Dense Track4.IO
open Track4.Fn (denseNvWrite)
open Track3.NvWrite (Old)

theorem chunk082_eq : chunk082 = nvwProg := by decide

theorem nvw_entry : (letI := chunk082_layout; chunk082.toExecutable.addrOf 0) = Int64.ofInt 0x40b700 := by
  letI := chunk082_layout; decide

theorem nvw_old : (letI := chunk082_layout; chunk082.toExecutable.addrOf 129 + -42340) = denseNvWrite := by
  have h1 : (letI := chunk082_layout; chunk082.toExecutable.addrOf 129 + -42340) = Int64.ofInt 0x4013c0 := by
    letI := chunk082_layout; decide +kernel
  have h2 : denseNvWrite = Int64.ofInt 0x4013c0 := by
    unfold denseNvWrite
    rw [show denseProg.toExecutable.addrOf 258 = denseProg.toExecutable.addrOf (258 + 0) from rfl,
      ← chunk002_addrOf' 0 (by decide)]
    letI := chunk002_layout; decide
  rw [h1, h2]

theorem nvw_body_of_eq : ∀ (q : Program), q = nvwProg → ∀ [WellFormedLayout q] (s : MachineData) (x : Int)
    (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop),
    L ≤ 65536 → buf.length = 65536 → s.regs.rdi.toBitVec = BitVec.ofInt 64 x → -2 ^ 63 ≤ x → x < 2 ^ 63 →
    (s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) →
    (x ≠ 0 ∨ 65504 < L) →
    Eventually (step1 q.toExecutable)
      (fun st => VDone s x L buf ra G st ∨ Old s (q.toExecutable.addrOf 129 + -42340) st)
      ⟨s, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  rw [nvwProg_eq]
  intro _ s x L buf ra G hL hb hrdi hx1 hx2 hm hx0
  exact v_body s x L buf ra G hL hb hrdi hx1 hx2 hm hx0 rfl (by decide) KS.std (by decide)

/-- **`t3_nvw`** in the dense image, from 0x40b700. -/
theorem nvw_image (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64)
    (G : Mem 64 → Prop) (hL : L ≤ 65536) (hb : buf.length = 65536)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G)))
    (hx0 : x ≠ 0 ∨ 65504 < L) :
    Eventually (step1 denseImage.exe) (fun st => VDone s x L buf ra G st ∨ Old s denseNvWrite st)
      ⟨s, Int64.ofInt 0x40b700⟩ := by
  have h := @nvw_body_of_eq chunk082 chunk082_eq chunk082_layout s x L buf ra G hL hb hrdi hx1 hx2 hm hx0
  rw [nvw_entry, nvw_old] at h
  rw [denseImage_exe]
  exact chunk082_eventually' h

end Track3.Nvw
