import Track4.Sp.Fn.RefineSg.DistCTDefs

/-!
# `TailSeg`, part B: the `sortindirect(lab + v3, HITS, last - v3)` call (1382)

`dt_split`: the body at the call as `Reserve 720 ⋆ lab ⋆ HITS[0, n) ⋆ DLR` (`HITS` split at
`n`); `dt_si`: `sortindirect`'s contract (`SortindirectSpec`) from `DK` to `DR` (lab sorted).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet mash)
open Hex.GraphIso.Nauty.Sparse (RefineSt)
open Track4.Sp.Fn.SortStmt

set_option maxRecDepth 100000

/-- The body at the call but the stack, `lab` and `HITS[0, n)`. -/
def DLR (P : RP) (V : BV) : Mem 64 → Prop :=
  CellsAt 4 (cellAddr 4 P.p3 P.n) (fun x => V.w3 (P.n + x)) (P.c3 - P.n) ⋆
    sepList ((((items P V).eraseIdx 0).eraseIdx 3).eraseIdx 8)

theorem dlr_lab (P : RP) (V : BV) (x : Nat → Int) : DLR P { V with lab := x } = DLR P V := by
  simp only [DLR, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

theorem dt_split (P : RP) (V : BV) (X Y : Array Nat) (hX : X.size = P.n) (hY : Y.size = P.n)
    (hl : ∀ i < P.n, V.lab i = (X[i]! : Int)) (hh : ∀ v < P.n, V.w3 v = (Y[v]! : Int))
    (hc3 : P.n ≤ P.c3) :
    DSB P V = Reserve 720 (P.r - 192#64) ⋆ (CellsAt 4 P.pl (arrInt X) X.size ⋆
      (CellsAt 4 P.p3 (arrInt Y) Y.size ⋆ DLR P V)) := by
  have e1 : rest P V 0 = CellsAt 4 P.pl V.lab P.n ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 3) :=
    sgSepList_focus _ 3 (by simp [items])
  have e2 : sepList (((items P V).eraseIdx 0).eraseIdx 3) = CellsAt 4 P.p3 V.w3 P.c3 ⋆
      sepList ((((items P V).eraseIdx 0).eraseIdx 3).eraseIdx 8) :=
    sgSepList_focus _ 8 (by simp [items])
  have e3 : CellsAt 4 P.p3 V.w3 P.c3 = CellsAt 4 P.p3 V.w3 P.n ⋆
      CellsAt 4 (cellAddr 4 P.p3 P.n) (fun x => V.w3 (P.n + x)) (P.c3 - P.n) := by
    rw [← CellsAt.append]; congr 1; omega
  have e4 : CellsAt 4 P.pl V.lab P.n = CellsAt 4 P.pl (arrInt X) X.size := by
    rw [hX]; exact CellsAt.congr fun i hi => hl i hi
  have e5 : CellsAt 4 P.p3 V.w3 P.n = CellsAt 4 P.p3 (arrInt Y) Y.size := by
    rw [hY]; exact CellsAt.congr fun i hi => hh i hi
  have e6 : Reserve 720 (P.r - 192#64) = Owned 720 (P.r - 912#64) := by
    rw [Reserve]; congr 1; bv_omega
  rw [DSB, e1, e2, e3, e4, e5, e6, DLR]
  ac_rfl

theorem dt_sortindirect_bv : (Int64.ofInt sortindirectA).toBitVec = 0x4078f0#64 := by decide

theorem tS1382 : sA 1383 + -18060 = Int64.ofInt sortindirectA :=
  sA_tgt (by omega) (by rw [calls_sgA.c1382, dt_sortindirect_bv])

set_option maxHeartbeats 4000000 in
/-- **`sortindirect(lab + v3, HITS, last - v3)`** from 1382: back at `ret` with `lab` sorted. -/
theorem dt_si (hSI : SortindirectSpec) {t : MachineData} {P : RP}
    {σ : RefineSt P.n} {first v2 v3 last : Nat} {V : BV} {ret : Int64} {s : MachineData}
    {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : DK t P σ first v2 v3 last V ret s) (hp : TailPre P σ first v2 v3 last)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ V' s', DR t P σ first v2 v3 last V' s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Int64.ofInt sortindirectA⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hn := hF.nm.nlt
  have hlb := hF.labB
  have hb3 := hF.b3
  have hc3 := hF.c3
  have hv3 := hp.v3l
  have hln := hp.ln
  have hX := hp.labSz
  have hY := hp.hitsSz
  have hsplit := dt_split P V σ.lab σ.hits hX hY hK.rep.lab hK.hits hc3
  have hcall : SysV.Call sortD (CellsAt 4 P.pl (arrInt σ.lab) σ.lab.size ⋆
      (CellsAt 4 P.p3 (arrInt σ.hits) σ.hits.size ⋆ DLR P V)) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · rw [hK.rsp, show sortD = 720 from rfl, ← hsplit]; exact hK.mem
  have hYb : ∀ v < σ.hits.size, σ.hits[v]! < 2 ^ 31 := by
    intro v hv
    have h1 := hK.rep.marks.hits v (by omega)
    rw [hK.hits v (by omega)] at h1
    omega
  have hp3 : P.p3.toNat + 4 * σ.hits.size ≤ 2 ^ 47 := by
    rw [hY]
    show (BitVec.ofInt 64 (P.b .work3)).toNat + 4 * P.n ≤ 2 ^ 47
    rw [BitVec.toNat_ofInt]
    have : (P.b .work3) % (2 ^ 64 : Nat) = P.b .work3 := Int.emod_eq_of_lt hb3.1 (by omega)
    rw [this]
    have hc : ((P.c3 : Nat) : Int) = P.b .work3Sz := by
      have := hF.szs .work3Sz (by decide) (by decide)
      exact Int.toNat_of_nonneg this.2
    omega
  refine ProcSpec.call (ProcSpec.romInv (hSI P.pl σ.lab v3 (last - v3) P.p3 σ.hits (DLR P V) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx, by omega, by omega,
      fun q h1 h2 => by rw [hY]; exact hp.labLt q (by omega), by omega, hYb, hlb.1,
      by rw [hX]; exact hlb.2, hp3⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  have hLs := Hex.GraphIso.Nauty.Sparse.Sort.indirect_size σ.lab σ.hits v3 (last - v3)
  have hsp := hK.sp
  refine hk { V with lab := arrInt (dtL σ v3 last) } s'
    { at_ := ⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩
      rep := ⟨fun j _ => rfl, hK.rep.ptn, hK.rep.nc, hK.rep.act, hK.rep.starts, hK.rep.queue,
        hK.rep.nactive, ⟨hK.rep.marks.st1, hK.rep.marks.st2, hK.rep.marks.mk1, hK.rep.marks.mk2,
          hK.rep.marks.hits⟩, hK.rep.ptnSmall⟩
      hits := hK.hits, lc := hK.lc
      sp := ⟨hsp.s70, hsp.s48, hsp.s40, hsp.s28, hsp.s38, hsp.s10, hsp.s18, hsp.s30, hsp.code,
        by rw [sbx]; exact hsp.rbx, by rw [sbp]; exact hsp.rbp, by rw [s13]; exact hsp.r13,
        by rw [s14]; exact hsp.r14, by rw [s12]; exact hsp.lab, by rw [s15]; exact hsp.act⟩ }
  have hs2 := dt_split P { V with lab := arrInt (dtL σ v3 last) } (dtL σ v3 last) σ.hits
    (by rw [hLs, hX]) hY (fun _ _ => rfl) hK.hits hc3
  rw [dsb_body_eq, hs2, dlr_lab, hLs]
  rw [hK.rsp, show sortD = 720 from rfl] at hm'
  exact hm'

end Track4.Sp.Fn.RefineSg
