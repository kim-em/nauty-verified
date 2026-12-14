import Track4.Sp.Fn.T3NvWrite.Body

/-!
# `t3s_nv_write` meets `nv_write`'s contract at 0x40dc00

`chunk076` of the iteration-3 sparse image is `nwProg` (`chunk076_eq`). The body (`w_body`)
either returns with the digits of `0 ≤ x < 10 ^ 8` and `'\n'` appended to `outbuf` (`Done`), or
tail-jumps to the old `nv_write` at `sparseNvWrite = 0x401410` with the entry state up to
scratch registers (`Old`), where `Track4.Sp.Fn.sparse_nv_write_spec` gives the post.
-/

namespace Track3.SpNvWrite

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (cell ProcSpec decimal)
open Track4.Sparse Track4.Sp.IO
open Track4.Sp.Fn (sparseNvWrite sparse_nv_write_spec nvw_rot3 nvw_swap decimal_eq digitsOf)

theorem chunk076_eq : chunk076 = nwProg := by decide

theorem nw_entry : (letI := chunk076_layout; chunk076.toExecutable.addrOf 0) = Int64.ofInt 0x40dc00 := by
  letI := chunk076_layout; decide

theorem nw_old : (letI := chunk076_layout; chunk076.toExecutable.addrOf 49 + -51408) = sparseNvWrite := by
  have h1 : (letI := chunk076_layout; chunk076.toExecutable.addrOf 49 + -51408) = Int64.ofInt 0x401410 := by
    letI := chunk076_layout; decide +kernel
  have h2 : sparseNvWrite = Int64.ofInt 0x401410 := by
    unfold sparseNvWrite
    rw [show sparseProg.toExecutable.addrOf 256 = sparseProg.toExecutable.addrOf (256 + 0) from rfl,
      ← chunk002_addrOf' 0 (by decide)]
    letI := chunk002_layout; decide
  rw [h1, h2]

theorem body_of_eq : ∀ (q : Program), q = nwProg → ∀ [WellFormedLayout q] (s : MachineData) (x : Int)
    (L : Nat) (buf : List UInt8) (ra : Int64) (G : Mem 64 → Prop),
    L ≤ 65536 → buf.length = 65536 → s.regs.rdi.toBitVec = BitVec.ofInt 64 x → -2 ^ 63 ≤ x → x < 2 ^ 63 →
    (s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) →
    Eventually (step1 q.toExecutable)
      (fun st => Done s x L buf ra G st ∨ Old s (q.toExecutable.addrOf 49 + -51408) st)
      ⟨s, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ s x L buf ra G hL hb hrdi hx1 hx2 hm
  exact w_body s x L buf ra G hL hb hrdi hx1 hx2 hm

/-- The body in the sparse image, from 0x40dc00. -/
theorem nw_image (s : MachineData) (x : Int) (L : Nat) (buf : List UInt8) (ra : Int64)
    (G : Mem 64 → Prop) (hL : L ≤ 65536) (hb : buf.length = 65536)
    (hrdi : s.regs.rdi.toBitVec = BitVec.ofInt 64 x) (hx1 : -2 ^ 63 ≤ x) (hx2 : x < 2 ^ 63)
    (hm : s.dmem =⋆ cell 8 outlenA L ⋆ (Eq (buf.At outbufA) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 sparseImage.exe) (fun st => Done s x L buf ra G st ∨ Old s sparseNvWrite st)
      ⟨s, Int64.ofInt 0x40dc00⟩ := by
  have h := @body_of_eq chunk076 chunk076_eq chunk076_layout s x L buf ra G hL hb hrdi hx1 hx2 hm
  rw [nw_entry, nw_old] at h
  rw [sparseImage_exe]
  exact chunk076_eventually' h

/-- The new output: `decimal x ++ [10]` after the first `L` bytes. -/
theorem nw_take (x : Int) (hx0 : 0 ≤ x) (hx8 : x < 10 ^ 8) (L : Nat) (hL : L ≤ 65512)
    (buf : List UInt8) (hb : buf.length = 65536) :
    (buf2 buf L (nd x) (aw x)).take (L + nd x + 1) = buf.take L ++ (decimal x ++ [10]) ∧
      (buf2 buf L (nd x) (aw x)).length = 65536 ∧ nd x ≤ 8 := by
  have hx' : x.natAbs < 10 ^ 8 := by omega
  obtain ⟨hn1, hn8⟩ := lsd_len_le x.natAbs hx'
  have hnd : nd x ≤ 8 := hn8
  have hA : (Int.toBytes 8 (BitVec.ofNat 64 (aw x)).toInt).length = 8 := Int.toBytes_length _ _
  have haw : aw x < 2 ^ 64 := by
    have := W8_lt (fun j => 48 + D x.natAbs j) (fun j _ => by have := D_lt x.natAbs j; omega)
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine ⟨?_, ?_, hnd⟩
  · unfold buf2
    rw [ovw2_take _ _ _ _ (by rw [hA]; exact hn8) (by rw [hA]; omega),
      ascii_take x.natAbs hx' _ (bv_ofNat_toNat _ haw), decimal_eq, ite_eq_right_iff.mpr (by omega), List.nil_append,
      List.append_assoc]
  · unfold buf2
    rw [ovw2_length _ _ _ _ (by rw [hA]; exact hn8) (by rw [hA]; omega) (by omega), hb]

/-- **`t3s_nv_write` meets `nv_write`'s contract** at 0x40dc00. -/
theorem t3s_nv_write_spec (x : Int) (O : List UInt8) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage (Int64.ofInt 0x40dc00) ra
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
  refine Track4.lift (nw_image t x len buf ra _ hlen' hb hrdi hx1 hx2 h2') fun m hm => ?_
  rcases hm with ⟨hx0, hx8, hle, hpc, hrsp, hsv, hdf', hrom', hmem, hsk⟩ | ⟨hpc, hfx⟩
  · obtain ⟨e1, e2, e3⟩ := nw_take x hx0 hx8 len hle buf hb
    have hmem' : m.data.dmem =⋆ cell 8 outlenA ↑(len + nd x + 1) ⋆
        Eq ((buf2 buf len (nd x) (aw x)).At outbufA) ⋆
        (RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 40 t.regs.rsp.toBitVec ⋆ R)) := by ecancel
    have q1 := OutState.intro (out := os.out) (O := O ++ decimal x ++ [10]) (len + nd x + 1)
      (buf2 buf len (nd x) (aw x)) e2 (by simp only [bufCap]; omega) hfd
      (by rw [e1, ← hO, List.append_assoc, List.append_assoc]) hmem'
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
    refine Track4.ProcSpec.call (sparse_nv_write_spec x O R ra) hpre ?_
    rintro os' s ⟨hst, ⟨r1, r2, ⟨e1, e2, e3, e4, e5, e6⟩, r4⟩, hrom2, hsk2⟩
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfx.saved
    refine .done _ ⟨rfl, rfl, hst, ⟨?_, r2, ⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4,
      e5.trans f5, e6.trans f6⟩, ?_⟩, by rw [hrom2, hfx.rom], by rw [← hfx.dmem]; exact hsk2⟩
    · rw [r1, hfx.rsp]
    · rw [← hfx.rsp]; exact r4

end Track3.SpNvWrite
