import Track4.Fn.T3NvWrite.Body
import Track4.Fn.T3Nvw.Image

/-!
# `t3_nv_write` meets `nv_write`'s contract at 0x40a7c0

`chunk064` of the iteration-10 dense image is `nwProg` (`chunk064_eq`), which is
`nwProgK (-6553599) 983055 (-2559)` (`nwProg_eq`). The body (`w_body`) either returns with the
digits of `0 ≤ x ≤ 9999` and `'\n'` appended to `outbuf` (`Done`), or tail-jumps to `t3_nvw` at
0x40b700 with the entry state up to scratch registers (`Old`, never with `0 ≤ x ≤ 9999` and
`outlen ≤ 65528`). `t3_nvw` (`Track3.Nvw.nvw_image`) returns with `decimal x ++ [10]` appended
(`VDone`) or, when `outlen > 65504`, tail-jumps to the old `nv_write` at
`denseNvWrite = 0x4013c0`, where `Track4.Fn.dense_nv_write_spec` gives the post.
-/

namespace Track3.NvWrite

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell ProcSpec decimal)
open Track4.Dense Track4.IO
open Track4.Fn (denseNvWrite dense_nv_write_spec nvw_rot3 nvw_swap decimal_eq digitsOf lsd)

theorem chunk064_eq : chunk064 = nwProg := by decide

theorem nw_entry : (letI := chunk064_layout; chunk064.toExecutable.addrOf 0) = Int64.ofInt 0x40a7c0 := by
  letI := chunk064_layout; decide

theorem nw_old : (letI := chunk064_layout; chunk064.toExecutable.addrOf 36 + 3728) = Int64.ofInt 0x40b700 := by
  letI := chunk064_layout; decide +kernel

theorem body_of_eq : ∀ (q : Program), q = nwProg → ∀ [WellFormedLayout q] (s : MachineData) (x : Int)
    (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop),
    L ≤ 65536 → buf.length = 65536 → s.regs.rdi.toBitVec = BitVec.ofInt 64 x → -2 ^ 63 ≤ x → x < 2 ^ 63 →
    (s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) →
    Eventually (step1 q.toExecutable)
      (fun st => Done s x L buf ra G st ∨
        (¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528) ∧ Old s (q.toExecutable.addrOf 36 + 3728) st))
      ⟨s, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  rw [nwProg_eq]
  intro _ s x L buf ra G hL hb hrdi hx1 hx2 hm
  exact w_body s x L buf ra G hL hb hrdi hx1 hx2 hm rfl rfl rfl

/-- The body in the dense image, from 0x40a7c0. -/
theorem nw_image (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64)
    (G : Mem 64 → Prop) (hL : L ≤ 65536) (hb : buf.length = 65536)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 denseImage.exe) (fun st => Done s x L buf ra G st ∨
      (¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528) ∧ Old s (Int64.ofInt 0x40b700) st))
      ⟨s, Int64.ofInt 0x40a7c0⟩ := by
  have h := @body_of_eq chunk064 chunk064_eq chunk064_layout s x L buf ra G hL hb hrdi hx1 hx2 hm
  rw [nw_entry, nw_old] at h
  rw [denseImage_exe]
  exact chunk064_eventually' h

/-- The fallback edge's guard: `t3_nv_write` reaches `t3_nvw` only outside its own fast path, so
never with `x = 0` and `outlen ≤ 65504` (`t3_nvw`'s precondition). -/
theorem nw_fallback_pre (x : Int) (L : Nat) (h : ¬(0 ≤ x ∧ x ≤ 9999 ∧ L ≤ 65528)) :
    x ≠ 0 ∨ 65504 < L := by
  by_cases hx : x = 0
  · right; subst hx; omega
  · exact Or.inl hx

theorem fx_trans {a b c : MachineData} (h1 : Fx a b) (h2 : Fx b c) : Fx a c :=
  ⟨h2.rsp.trans h1.rsp, h2.rdi.trans h1.rdi, h2.df.trans h1.df, h2.dmem.trans h1.dmem,
    h2.rom.trans h1.rom, saved_trans h1.saved h2.saved⟩

theorem vdone_fx {s d : MachineData} {x : Int} {L : Nat} {buf : List UInt8} {ra : Int64}
    {G : Mem 64 → Prop} {st : MachineState} (hf : Fx s d) (h : Track3.Nvw.VDone d x L buf ra G st) :
    Track3.Nvw.VDone s x L buf ra G st := by
  obtain ⟨h0, p1, p2, p3, p4, p5, ⟨B, b1, b2, b3⟩, p6⟩ := h
  rw [hf.rsp] at p2 b3
  rw [hf.dmem] at p6
  exact ⟨h0, p1, p2, saved_trans hf.saved p3, p4.trans hf.df, p5.trans hf.rom, ⟨B, b1, b2, b3⟩, p6⟩

/-- `t3_nv_write`, then `t3_nvw` on its fallback edge, from 0x40a7c0. -/
theorem nw_image2 (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64)
    (G : Mem 64 → Prop) (hL : L ≤ 65536) (hb : buf.length = 65536)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 denseImage.exe) (fun st => Done s x L buf ra G st ∨
      Track3.Nvw.VDone s x L buf ra G st ∨ Old s denseNvWrite st)
      ⟨s, Int64.ofInt 0x40a7c0⟩ := by
  refine _root_.eventually_trans _ _ _ _ (nw_image s x L buf ra G hL hb hrdi hx1 hx2 hm) fun st h => ?_
  rcases h with h | ⟨hno, hpc, hfx⟩
  · exact .done _ (Or.inl h)
  · obtain ⟨d, pc⟩ := st
    simp only at hpc hfx
    subst hpc
    have hm' : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra d.regs.rsp.toBitVec ⋆ G)) := by
      rw [hfx.dmem, hfx.rsp]; exact hm
    refine _root_.eventually_weaken _ _ _ _ (fun st h => ?_)
      (Track3.Nvw.nvw_image d x L buf ra G hL hb (by rw [hfx.rdi]; exact hrdi) hx1 hx2 hm'
        (nw_fallback_pre x L hno))
    rcases h with h | ⟨hpc', hfx'⟩
    · exact Or.inr (Or.inl (vdone_fx hfx h))
    · exact Or.inr (Or.inr ⟨hpc', fx_trans hfx hfx'⟩)

/-- The new output: `decimal x ++ [10]` after the first `L` bytes. -/
theorem nw_take (x : Int) (hx0 : 0 ≤ x) (hx9 : x ≤ 9999) (L : Nat) (hL : L ≤ 65528)
    (buf : List UInt8) (hb : buf.length = 65536) :
    (buf2 buf L (aw x)).take (L + nd x + 1) = buf.take L ++ (decimal x ++ [10]) ∧
      (buf2 buf L (aw x)).length = 65536 ∧ nd x ≤ 4 := by
  have hx' : x.natAbs ≤ 9999 := by omega
  have hz := len_zc x.natAbs hx'
  have hnd : nd x ≤ 4 := by show (lsd x.natAbs).length ≤ 4; omega
  have hA : (Int.toBytes 8 (BitVec.ofNat 64 (aw x)).toInt).length = 8 := Int.toBytes_length _ _
  have haw : aw x < 2 ^ 64 := by
    have := WB_lt x.natAbs
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine ⟨?_, ?_, hnd⟩
  · unfold buf2 Track4.Fn.ovw
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega), List.length_take,
      Nat.min_eq_left (by omega), show L + nd x + 1 - L = nd x + 1 by omega, List.take_append_of_le_length
      (by rw [hA]; omega), ascii_take x.natAbs hx' _ (bv_ofNat_toNat _ haw), decimal_eq,
      ite_eq_right_iff.mpr (by omega), List.nil_append]
  · unfold buf2
    rw [Track4.Fn.ovw_length _ _ _ (by rw [hA]; omega), hb]

/-- **`t3_nv_write` meets `nv_write`'s contract** at 0x40a7c0. -/
theorem t3_nv_write_spec (x : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec denseImage (Int64.ofInt 0x40a7c0) ra
      (fun os t => SysV.Call 40 (OutState os.out O ⋆ R) ra t ∧ RomOk t ∧
        t.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧ -2 ^ 63 ≤ x ∧ x < 2 ^ 63)
      (fun os t os' s => os'.stdin = os.stdin ∧
        SysV.Ret 40 (OutState os'.out (O ++ decimal x ++ [10]) ⋆ R) ra t s ∧ s.rom = t.rom ∧
        SameKeys t.dmem s.dmem) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hrom, hrdi, hx1, hx2⟩
  have h1 : t.dmem =⋆ OutState os.out O ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 40 t.regs.rsp.toBitVec ⋆ R)) := nvw_rot3 hm
  obtain ⟨len, buf, hbl, hlen, hfd, hO, h2⟩ := OutState.elim h1
  have hb : buf.length = 65536 := hbl
  have hlen' : len ≤ 65536 := hlen
  have h2' : t.dmem =⋆ cell 8 outlenA len ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 40 t.regs.rsp.toBitVec ⋆ R))) := by ecancel
  refine Track4.lift (nw_image2 t x len buf ra _ hlen' hb hrdi hx1 hx2 h2') fun m hm => ?_
  rcases hm with ⟨hx0, hx8, hle, hpc, hrsp, hsv, hdf', hrom', hmem, hsk⟩ |
    ⟨hn, hpc, hrsp, hsv, hdf', hrom', ⟨B, hBl, hBt, hmem⟩, hsk⟩ | ⟨hpc, hfx⟩
  · obtain ⟨e1, e2, e3⟩ := nw_take x hx0 hx8 len hle buf hb
    have hmem' : m.data.dmem =⋆ cell 8 outlenA ↑(len + nd x + 1) ⋆
        Eq ((buf2 buf len (aw x)).At outbufA) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 40 t.regs.rsp.toBitVec ⋆ R)) := by ecancel
    have q1 := OutState.intro (out := os.out) (O := O ++ decimal x ++ [10]) (len + nd x + 1)
      (buf2 buf len (aw x)) e2 (by simp only [bufCap]; omega) hfd
      (by rw [e1, ← hO, List.append_assoc, List.append_assoc]) hmem'
    have q2 := Owned.intro (nvw_swap q1) (Int.toBytes_length _ _)
    refine .done _ ⟨rfl, hpc, rfl, ⟨hrsp, by rw [hdf', hdf], hsv, ?_⟩, hrom', hsk⟩
    show m.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 40 t.regs.rsp.toBitVec ⋆
      (OutState os.out (O ++ decimal x ++ [10]) ⋆ R))
    ecancel
  · have hmem' : m.data.dmem =⋆ cell 8 outlenA ↑(len + (decimal x).length + 1) ⋆
        Eq (B.At outbufA) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 40 t.regs.rsp.toBitVec ⋆ R)) := by ecancel
    have q1 := OutState.intro (out := os.out) (O := O ++ decimal x ++ [10]) (len + (decimal x).length + 1)
      B hBl (by simp only [bufCap]; omega) hfd
      (by rw [hBt, ← hO, List.append_assoc, List.append_assoc]) hmem'
    have q2 := Owned.intro (nvw_swap q1) (Int.toBytes_length _ _)
    refine .done _ ⟨rfl, hpc, rfl, ⟨hrsp, by rw [hdf', hdf], hsv, ?_⟩, hrom', hsk⟩
    show m.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 40 t.regs.rsp.toBitVec ⋆
      (OutState os.out (O ++ decimal x ++ [10]) ⋆ R))
    ecancel
  · obtain ⟨d, pc⟩ := m
    simp only at hpc hfx
    subst hpc
    have hpre : SysV.Call 40 (OutState os.out O ⋆ R) ra d ∧ RomOk d ∧
        d.regs.rdi.toBitVec = BitVec.ofInt 64 x ∧ -2 ^ 63 ≤ x ∧ x < 2 ^ 63 := by
      refine ⟨⟨?_, by rw [hfx.df]; exact hdf, ?_⟩, ?_, by rw [hfx.rdi]; exact hrdi, hx1, hx2⟩
      · show d.regs.rsp.toBitVec.toNat % 16 = 8
        rw [hfx.rsp]; exact hal
      · rw [hfx.dmem, hfx.rsp]; exact hm
      · unfold RomOk; rw [hfx.rom, hfx.dmem]; exact hrom
    refine Track4.ProcSpec.call (dense_nv_write_spec x O R ra) hpre ?_
    rintro os' s ⟨hst, ⟨r1, r2, ⟨e1, e2, e3, e4, e5, e6⟩, r4⟩, hrom2, hsk2⟩
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfx.saved
    refine .done _ ⟨rfl, rfl, hst, ⟨?_, r2, ⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4,
      e5.trans f5, e6.trans f6⟩, ?_⟩, by rw [hrom2, hfx.rom], by rw [← hfx.dmem]; exact hsk2⟩
    · rw [r1, hfx.rsp]
    · rw [← hfx.rsp]; exact r4

end Track3.NvWrite
