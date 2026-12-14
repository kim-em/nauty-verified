import Track4.Sp.Fn.T3NvRead.Top
import Track4.Sparse.Chunks
import Track4.Sparse.Whole

/-!
# `t3s_nv_read` meets `nv_read`'s contract at 0x40dac0

`chunk074` of the iteration-3 sparse image is `nrProg` (`chunk074_eq`). The body (`nr_body`)
either returns on the fast path (`Fast`), where `fast_reads` turns the window's bytes into
`ReadsAs`'s `x` and `rest`, or tail-jumps to the old `nv_read` at 0x4016c0 (`sparseNvRead`) in the
entry's state up to `rax`, `rcx`, `rdx` and the flags, where `sparse_nv_read_spec` gives the post.
-/

namespace Track3.SpNvRead

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4 (ProcSpec cell OS)
open Track4.Sparse Track4.Sp.IO Track4.Sp.Fn

theorem chunk074_eq : chunk074 = nrProg := by decide

theorem nr_entry_addr : (letI := chunk074_layout; chunk074.toExecutable.addrOf 0) =
    Int64.ofInt 0x40dac0 := by
  letI := chunk074_layout; decide

theorem nr_old_addr : (letI := chunk074_layout; chunk074.toExecutable.addrOf 79 + -50491) =
    Int64.ofInt 0x4016c0 := by
  letI := chunk074_layout; decide +kernel

theorem nvread_addr : Int64.ofInt 0x4016c0 = sparseNvRead := by
  unfold sparseNvRead
  rw [← chunk003_addrOf 0 (by omega), Kraken.Executable.addrOf_zero]
  show _ = chunk003_WF.start
  rw [chunk003_start]; decide

theorem body_of_eq : ∀ (q : Program), q = nrProg → ∀ [WellFormedLayout q] {t : MachineData}
    {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat} {buf : List UInt8},
    In t ra R pos len eof buf →
    Eventually (step1 q.toExecutable)
      (Goal t ra R pos len eof buf (q.toExecutable.addrOf 79 + -50491))
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ t ra R pos len eof buf hin
  exact nr_body hin _ rfl

/-- The body in the sparse image, from 0x40dac0. -/
theorem nr_image {t : MachineData} {ra : Int64} {R : Mem 64 → Prop} {pos len eof : Nat}
    {buf : List UInt8} (hin : In t ra R pos len eof buf) :
    Eventually (step1 sparseImage.exe) (Goal t ra R pos len eof buf sparseNvRead)
      ⟨t, Int64.ofInt 0x40dac0⟩ := by
  have h := @body_of_eq chunk074 chunk074_eq chunk074_layout t ra R pos len eof buf hin
  rw [nr_entry_addr, nr_old_addr, nvread_addr] at h
  rw [sparseImage_exe]
  exact chunk074_eventually' h

theorem imem_cells {G : Mem 64 → Prop} {q len eof : Nat} {buf : List UInt8} {m : Mem 64}
    (h : m =⋆ IMem G q len eof buf) :
    m =⋆ cell 8 inposA q ⋆ cell 8 inlenA len ⋆ cell 4 ineofA eof ⋆ Eq (buf.At inbufA) ⋆ G := by
  unfold IMem at h; ecancel

/-- The old `nv_read`'s post, from the jump's state `d`, is the post from the entry's `t`. -/
theorem old_post {R : Mem 64 → Prop} {rest : List UInt8} {x : Int} {ra : Int64} {os os' : OS}
    {t d s : MachineData} (hfx : Fix t d) (h : NvReadPost R rest x ra os d os' s) :
    NvReadPost R rest x ra os t os' s := by
  obtain ⟨hout, ⟨r1, r2, r3, r4⟩, hrax, hrom, hkeys⟩ := h
  refine ⟨hout, ⟨?_, r2, saved_trans hfx.saved r3, ?_⟩, hrax, hrom.trans hfx.rom, ?_⟩
  · rw [r1, hfx.rsp]
  · rw [← hfx.rsp]; exact r4
  · rw [← hfx.dmem]; exact hkeys

/-- **`t3s_nv_read` meets `nv_read`'s contract** at 0x40dac0. -/
theorem t3s_nv_read_spec (I rest : List UInt8) (x : Int) (R : Mem 64 → Prop) (ra : Int64) :
    ProcSpec sparseImage (Int64.ofInt 0x40dac0) ra
      (fun os t => SysV.Call 0 (InState os.stdin I ⋆ R) ra t ∧ ReadsAs I x rest)
      (NvReadPost R rest x ra) := by
  rintro os t ⟨⟨hal, hdf, hm⟩, hR⟩
  have h1 : t.dmem =⋆ InState os.stdin I ⋆ RdG ra R t := by unfold RdG; ecancel
  obtain ⟨pos, len, eof, buf, hbl, hpl, hlc, he1, hee, hview, h2⟩ := InState.elim h1
  have h3 : t.dmem =⋆ IMem (RdG ra R t) pos len eof buf := by unfold IMem; ecancel
  have hin : In t ra R pos len eof buf := ⟨hdf, h3, hbl, hpl, hlc⟩
  refine Track4.lift (nr_image hin) fun m hm' => ?_
  rcases hm' with ⟨i, V, hi2, hi7, h8, hsp, hacc, hnd, hpc, hrsp, hdf', hsv, hrom, hrax, hmem,
    hkeys⟩ | ⟨hpc, hfx⟩
  · have hsp' : IsSpace (buf[pos]'(by omega)) := by rw [← getElem!_pos buf pos (by omega)]; exact hsp
    have hnd' : ¬ IsDigit (buf[pos + i]'(by omega)) := by
      rw [← getElem!_pos buf (pos + i) (by omega)]; exact hnd
    obtain ⟨hx, hrest⟩ := fast_reads (by omega) (by omega) hi2 hview hR hsp' hacc hnd'
    have h5 := InState.intro (pos + i) len eof buf hbl (by omega) hlc he1 hee hrest.symm
      (imem_cells hmem)
    refine .done _ ⟨rfl, hpc, rfl, ⟨hrsp, hdf', hsv, ?_⟩, ?_, hrom, hkeys⟩
    · ecancel
    · rw [hrax, hx]; exact (BitVec.ofInt_natCast _ _).symm
  · obtain ⟨d, pc⟩ := m
    simp only at hpc hfx
    subst hpc
    refine Track4.ProcSpec.call (sparse_nv_read_spec I rest x R ra)
      ⟨⟨?_, hfx.df.trans hdf, by rw [hfx.dmem, hfx.rsp]; exact hm⟩, hR⟩ ?_
    · show d.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hfx.rsp]; exact hal
    · intro os' s hpost
      exact .done _ ⟨rfl, rfl, old_post hfx hpost⟩

end Track3.SpNvRead
