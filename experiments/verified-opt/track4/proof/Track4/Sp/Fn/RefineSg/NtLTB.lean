import Track4.Sp.Fn.RefineSg.NtLTPure

/-!
# `NtTailSeg`, part B: the `sortindirect(lab + v3, HITS, last - v3)` call (1013)

`lt_sb_split`: the body at the call as `Reserve 720 ⋆ lab ⋆ HITS[0, n) ⋆ LR` (`HITS` split at `n`);
`lt_si`: `sortindirect`'s contract (`SortindirectSpec`) from `LtTK` to `LtTR` (lab sorted).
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
def LR (P : RP) (V : BV) : Mem 64 → Prop :=
  CellsAt 4 (cellAddr 4 P.p3 P.n) (fun x => V.w3 (P.n + x)) (P.c3 - P.n) ⋆
    sepList ((((items P V).eraseIdx 0).eraseIdx 3).eraseIdx 8)

theorem lr_lab (P : RP) (V : BV) (x : Nat → Int) : LR P { V with lab := x } = LR P V := by
  simp only [LR, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

theorem lt_sb_split (P : RP) (V : BV) (X Y : Array Nat) (hX : X.size = P.n) (hY : Y.size = P.n)
    (hl : ∀ i < P.n, V.lab i = (X[i]! : Int)) (hh : ∀ v < P.n, V.w3 v = (Y[v]! : Int))
    (hc3 : P.n ≤ P.c3) :
    SB P V = Reserve 720 (P.r - 192#64) ⋆ (CellsAt 4 P.pl (arrInt X) X.size ⋆
      (CellsAt 4 P.p3 (arrInt Y) Y.size ⋆ LR P V)) := by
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
  rw [SB, e1, e2, e3, e4, e5, e6, LR]
  ac_rfl

theorem sortindirect_bv : (Int64.ofInt sortindirectA).toBitVec = 0x4078f0#64 := by decide

theorem tS1013 : sA 1014 + -16638 = Int64.ofInt sortindirectA :=
  sA_tgt (by omega) (by rw [calls_sgA.c1013, sortindirect_bv])

set_option maxHeartbeats 4000000 in
/-- **`sortindirect(lab + v3, HITS, last - v3)`** from 1013: back at `ret` with `lab` sorted. -/
theorem lt_si (hSI : SortindirectSpec) {t : MachineData} {P : RP} {T : Array Nat} {i : Nat}
    {σ : RefineSt P.n} {first v2 v3 last : Nat} {V : BV} {ret : Int64} {s : MachineData}
    {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : LtTK t P T i σ first v2 v3 last V ret s) (hp : NlTailPre P σ first v2 v3 last)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ V' s', LtTR t P T i σ first v2 v3 last V' s' →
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
  have hsplit := lt_sb_split P V σ.lab σ.hits hX hY hK.rep.lab hK.hits hc3
  have hcall : SysV.Call sortD (CellsAt 4 P.pl (arrInt σ.lab) σ.lab.size ⋆
      (CellsAt 4 P.p3 (arrInt σ.hits) σ.hits.size ⋆ LR P V)) ret s := by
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
  refine ProcSpec.call (ProcSpec.romInv (hSI P.pl σ.lab v3 (last - v3) P.p3 σ.hits (LR P V) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx, by omega, by omega,
      fun q h1 h2 => by rw [hY]; exact hp.labLt q (by omega), by omega, hYb, hlb.1,
      by rw [hX]; exact hlb.2, hp3⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  have hLs := Hex.GraphIso.Nauty.Sparse.Sort.indirect_size σ.lab σ.hits v3 (last - v3)
  refine hk { V with lab := arrInt (ltL σ v3 last) } s'
    { at_ := ⟨⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom'⟩, hK.fr, ?_⟩
      rep := ⟨fun j _ => rfl, hK.rep.ptn, hK.rep.nc, hK.rep.act, hK.rep.starts, hK.rep.queue,
        hK.rep.nactive, ⟨hK.rep.marks.st1, hK.rep.marks.st2, hK.rep.marks.mk1, hK.rep.marks.mk2,
          hK.rep.marks.hits⟩, hK.rep.ptnSmall⟩
      hits := hK.hits, code := hK.code, cells := hK.cells, s74 := hK.s74, s18 := hK.s18,
      s30 := hK.s30, s40 := hK.s40, s10 := hK.s10, s70 := hK.s70, s78 := hK.s78, s48 := hK.s48,
      s38 := hK.s38, s28 := hK.s28
      lab := by rw [s15]; exact hK.lab
      hitsp := by rw [sbx]; exact hK.hitsp
      level := by rw [s12]; exact hK.level
      rbp := by rw [sbp]; exact hK.rbp
      r14 := by rw [s14]; exact hK.r14
      r13 := by rw [s13]; exact hK.r13 }
  have hs2 := lt_sb_split P { V with lab := arrInt (ltL σ v3 last) } (ltL σ v3 last) σ.hits
    (by rw [hLs, hX]) hY (fun _ _ => rfl) hK.hits hc3
  rw [sb_body_eq, hs2, lr_lab, hLs]
  rw [hK.rsp, show sortD = 720 from rfl] at hm'
  exact hm'

end Track4.Sp.Fn.RefineSg
