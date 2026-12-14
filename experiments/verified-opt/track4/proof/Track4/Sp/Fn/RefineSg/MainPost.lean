import Track4.Sp.Fn.RefineSg.Iface

/-!
# `refine_sg`'s assembly: the memory of the post

`rm_post_mem`: the memory `Done` leaves (`*code` and the body's items from `lab` on) is
`RefineSgC`'s post memory: `CELLSTART`/`ACTIVE`/`HITCELL` as `DynBlock`s (`HITCELL` at `≥ 16`),
`HITS` as `HitsAt`, the marks with their stamps as `MarksAt`, the statics as `NausparseAt`.
-/

namespace Track4.Sp.Fn.RefineSg

open Std.ExtHashMap
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty (VSet)

theorem rm_pack {C D F : Mem 64 → Prop} {m : Mem 64} (h : m =⋆ C ⋆ F)
    (hCD : ∀ m, C m → D m) : m =⋆ D ⋆ F :=
  sep_mono hCD (fun _ h => h) h

theorem rm_dyn {k : Nat} {cap p : Int} {vs : Nat → Int} (h0 : 0 ≤ cap)
    (hb : 0 ≤ p ∧ p + k * cap.toNat ≤ 2 ^ 47) (m : Mem 64)
    (hm : CellsAt k (BitVec.ofInt 64 p) vs cap.toNat m) : DynBlock k cap p m := by
  refine ⟨h0, Or.inr hb, ?_⟩
  have hk : k * cap.toNat ≤ 2 ^ 64 := by omega
  exact CellsAt.owned k _ vs _ m hk hm

/-- **The post's memory** from `Done`'s. -/
theorem rm_post_mem (t : MachineData) (P : RP) (V : BV) (hF : Fixed t P) (hmk : MarksOk P V)
    {pcnt : BitVec 64} {R : Mem 64 → Prop} (hO : P.Other = HeapS ⋆ (Owned (4 * P.n) pcnt ⋆ R))
    {snSz sn : Int} (hb1 : P.b .snworkSz = snSz) (hb2 : P.b .snwork = sn)
    (lab ptn : Array Nat) (active : VSet P.n) (nc : Nat)
    (hl : ∀ i < P.n, V.lab i = (lab[i]! : Int)) (hp : ∀ i < P.n, V.ptn i = (ptn[i]! : Int))
    (hnc : V.nc = (nc : Int)) (hact : NautyVerified.Spec.SetRep V.aw P.M active)
    (code : Nat) (m : Mem 64)
    (h : m =⋆ cell 4 P.pcode code ⋆ sepList ((items P V).drop 4)) :
    m =⋆ StackArgs P.r P.pact P.pcode P.M P.n ⋆
      (RefineMemS P.G P.sg P.L P.M P.pl P.pp P.pnc pcnt P.pact lab ptn active nc snSz sn ⋆
        cell 4 P.pcode code ⋆ HeapS ⋆ R) := by
  simp only [items, List.drop, sepList, hO, sep_emp] at h
  rw [CellsAt.congr (ws := arrInt lab) hl, CellsAt.congr (ws := arrInt ptn) hp, hnc] at h
  have z1 := (hF.szs .work1Sz (by decide) (by decide)).2
  have z2 := (hF.szs .work2Sz (by decide) (by decide)).2
  have z3 := (hF.szs .work3Sz (by decide) (by decide)).2
  have z4 := (hF.szs .work4Sz (by decide) (by decide)).2
  have z5 := (hF.szs .vmark1Sz (by decide) (by decide)).2
  have z6 := (hF.szs .vmark2Sz (by decide) (by decide)).2
  have h := rm_pack (C := CellsAt 4 P.p1 V.w1 P.c1) (D := DynBlock 4 (P.b .work1Sz) (P.b .work1))
    (by ecancel) (rm_dyn z1 hF.b1)
  have h := rm_pack (C := CellsAt 4 P.p2 V.w2 P.c2) (D := DynBlock 4 (P.b .work2Sz) (P.b .work2))
    (by ecancel) (rm_dyn z2 hF.b2)
  have h := rm_pack (C := CellsAt 4 P.p4 V.w4 P.c4)
    (D := DynBlock16 4 (P.b .work4Sz) (P.b .work4))
    (by ecancel) (fun m hm => ⟨Or.inr hF.b4lo, rm_dyn z4 hF.b4 m hm⟩)
  have h := rm_pack (C := CellsAt 4 P.p3 V.w3 P.c3) (D := HitsAt (P.b .work3Sz) (P.b .work3))
    (by ecancel) (fun m hm => ⟨V.w3, hmk.hits, z3, Or.inr hF.b3, hm⟩)
  have h := rm_pack (C := cell 2 vmark1ValA V.st1 ⋆ CellsAt 2 P.pm1 V.mk1 P.mc1)
    (D := MarksAt vmark1ValA (P.b .vmark1Sz) (P.b .vmark1))
    (by ecancel) (fun m hm => ⟨V.st1, V.mk1, hmk.st1.1, hmk.st1.2, hmk.mk1, z5, Or.inr hF.bm1, hm⟩)
  have h := rm_pack (C := cell 2 vmark2ValA V.st2 ⋆ CellsAt 2 P.pm2 V.mk2 P.mc2)
    (D := MarksAt vmark2ValA (P.b .vmark2Sz) (P.b .vmark2))
    (by ecancel) (fun m hm => ⟨V.st2, V.mk2, hmk.st2.1, hmk.st2.2, hmk.mk2, z6, Or.inr hF.bm2, hm⟩)
  have h := rm_pack (C := nausparseR.At P.b ⋆ MarksAt vmark1ValA (P.b .vmark1Sz) (P.b .vmark1) ⋆
      MarksAt vmark2ValA (P.b .vmark2Sz) (P.b .vmark2) ⋆ DynBlock 4 (P.b .work1Sz) (P.b .work1) ⋆
      DynBlock 4 (P.b .work2Sz) (P.b .work2) ⋆ HitsAt (P.b .work3Sz) (P.b .work3) ⋆
      DynBlock16 4 (P.b .work4Sz) (P.b .work4)) (D := NausparseAt snSz sn)
    (by ecancel) (fun m hm => ⟨P.b, hb1, hb2, hm⟩)
  have h := rm_pack (C := CellsAt 8 P.pact (words V.aw) P.M) (D := SetAt P.pact P.M active)
    (by ecancel) (fun m hm => ⟨V.aw, hact, hm⟩)
  rw [sep_emp] at h
  simp only [RefineMemS]
  refine cast (congrFun ?_ m) h
  ac_rfl

end Track4.Sp.Fn.RefineSg
