import Track4.Sp.Fn.RefineSg.DistEA

/-!
# `EntrySeg`, part B: the `distvals(g, lab[ACTIVE[0]], HITS, n)` call (211)

`de_split`: the body at the call (but the return-address slot) as `distvals`' stack reservation,
the graph, `HITS`, the `work4` pair and block and the rest `DER`; `de_dv`: `distvals`' contract
(`DistvalsSpec`) from `EK` to `ER` (`HITS` holds the distances, `work4` arbitrary).
-/

namespace Track4.Sp.Fn.RefineSg

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4.Sparse Track4.NautyState Track4.RefineC Track4.SparseDispatch
open Hex.GraphIso.Nauty.Sparse (RefineSt)

set_option maxRecDepth 100000

/-- The body at the call but the callee stack, the graph, `HITS`, the `work4` pair and block. -/
def DER (P : RP) (V : BV) : Mem 64 → Prop :=
  Owned 616 (P.r - 912#64) ⋆
    (nausparseR.cells ((NausparseF.all.erase .work4Sz).erase .work4) P.b ⋆
      sepList ((((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9).eraseIdx 13).eraseIdx 13))

theorem der_w (P : RP) (V : BV) (x y : Nat → Int) :
    DER P { V with w3 := x, w4 := y } = DER P V := by
  simp only [DER, items, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]

theorem de_split (P : RP) (V : BV) :
    DEB P V = Owned 104 (P.r - 296#64) ⋆ (SgAt P.sg P.L P.G ⋆ (CellsAt 4 P.p3 V.w3 P.c3 ⋆
      (cell 8 (nausparseR.addr .work4Sz) (P.b .work4Sz) ⋆
        (cell 8 (nausparseR.addr .work4) (P.b .work4) ⋆ (CellsAt 4 P.p4 V.w4 P.c4 ⋆ DER P V))))) := by
  have e1 : rest P V 0 = CellsAt 4 P.p3 V.w3 P.c3 ⋆ sepList (((items P V).eraseIdx 0).eraseIdx 9) :=
    sgSepList_focus _ 9 (by simp [items])
  have e2 : sepList (((items P V).eraseIdx 0).eraseIdx 9) = CellsAt 4 P.p4 V.w4 P.c4 ⋆
      sepList ((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9) :=
    sgSepList_focus _ 9 (by simp [items])
  have e3 : sepList ((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9) = nausparseR.At P.b ⋆
      sepList (((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9).eraseIdx 13) :=
    sgSepList_focus _ 13 (by simp [items])
  have e4 : sepList (((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9).eraseIdx 13) =
      SgAt P.sg P.L P.G ⋆
        sepList ((((((items P V).eraseIdx 0).eraseIdx 9).eraseIdx 9).eraseIdx 13).eraseIdx 13) :=
    sgSepList_focus _ 13 (by simp [items])
  have e5 : nausparseR.At P.b = cell 8 (nausparseR.addr .work4Sz) (P.b .work4Sz) ⋆
      (cell 8 (nausparseR.addr .work4) (P.b .work4) ⋆
        nausparseR.cells ((NausparseF.all.erase .work4Sz).erase .work4) P.b) := by
    rw [nausparseR.focus P.b .work4Sz, Region.rest,
      nausparseR.cells_focus P.b (f := .work4) (by decide) (by decide)]
    rfl
  have e6 : Owned 720 (P.r - 912#64) = Owned 616 (P.r - 912#64) ⋆ Owned 104 (P.r - 296#64) := by
    rw [show (720 : Nat) = 616 + 104 from rfl, Owned.split 616 104 _ (by omega),
      show P.r - 912#64 + BitVec.ofNat 64 616 = P.r - 296#64 by bv_omega]
  rw [DEB, e6, e1, e2, e3, e4, e5, DER]
  ac_rfl

theorem de_split' (P : RP) (V : BV) (x y : Nat → Int) :
    DEB P { V with w3 := x, w4 := y } = Owned 104 (P.r - 296#64) ⋆ (SgAt P.sg P.L P.G ⋆
      (CellsAt 4 P.p3 x P.c3 ⋆ (cell 8 (nausparseR.addr .work4Sz) (P.b .work4Sz) ⋆
        (cell 8 (nausparseR.addr .work4) (P.b .work4) ⋆ (CellsAt 4 P.p4 y P.c4 ⋆ DER P V))))) := by
  rw [de_split, der_w]

theorem de_res (P : RP) : Reserve 104 (P.r - 192#64) = Owned 104 (P.r - 296#64) := by
  rw [Reserve]; congr 1; bv_omega

theorem de_distvals_bv : (Int64.ofInt Track4.Sp.Fn.t3sDistvalsA).toBitVec = 0x40f080#64 := by decide

theorem tD211 : sA 212 + 17114 = Int64.ofInt Track4.Sp.Fn.t3sDistvalsA :=
  sA_tgt (by omega) (by rw [calls_sgA.c211, de_distvals_bv])

/-- **Back from `distvals` (212)**: `HITS` holds the distances from `lab[ACTIVE[0]]`, `work4`
arbitrary. -/
structure ER (t : MachineData) (P : RP) (st : RefineSt P.n) (V : BV) (Z : Int) (w4 : Nat → Int)
    (m : MachineData) : Prop where
  rsp : m.regs.rsp.toBitVec = P.r - 184#64
  df : m.df = false
  rom : RomInv sparseImage.romMem sparseBit 512 m
  mem : m.dmem =⋆ Body P { deV V Z st.queue[0]! with
    w3 := Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3, w4 := w4 }
  hZ : BitVec.ofInt 64 Z = P.pl
  r12 : m.regs.r12.toBitVec = 0#64
  r13 : m.regs.r13.toBitVec = P.p3
  r14 : m.regs.r14.toBitVec = P.pp
  r15 : m.regs.r15.toBitVec.setWidth 32 = BitVec.ofNat 32 P.level

set_option maxHeartbeats 4000000 in
/-- **`distvals(g, lab[ACTIVE[0]], HITS, n)`** from 211: back at `ret`. -/
theorem de_dv (hDV : DistvalsSpec) {t : MachineData} {P : RP} {st : RefineSt P.n} {V : BV}
    {Z : Int} {ret : Int64} {s : MachineData} {os : OS} {Q : Proc → Prop} (hF : Fixed t P)
    (hK : EK t P st V Z ret s) (hlq : st.lab[st.queue[0]!]! < P.n)
    (hrom : RomInv sparseImage.romMem sparseBit 512 s)
    (hk : ∀ w4 s', ER t P st V Z w4 s' →
      Eventually (Proc.step sparseImage) Q ⟨⟨s', ret⟩, os, none⟩) :
    Eventually (Proc.step sparseImage) Q ⟨⟨s, Int64.ofInt Track4.Sp.Fn.t3sDistvalsA⟩, os, none⟩ := by
  have hal : P.r.toNat % 16 = 8 := by rw [hF.r]; exact hF.al
  have hn := hF.nm.nlt
  have hb3 := hF.b3
  have hb4 := hF.b4
  have hc3 := hF.c3
  have hc4 := hF.c4
  have hz4 := (hF.szs .work4Sz (by decide) (by decide)).2
  have hc4i : ((P.c4 : Nat) : Int) = P.b .work4Sz := Int.toNat_of_nonneg hz4
  have hdyn : ∀ m, CellsAt 4 P.p4 (deV V Z st.queue[0]!).w4 P.c4 m →
      DynBlock 4 (P.b .work4Sz) (P.b .work4) m := fun m h =>
    DynBlock.intro hz4 (Or.inr hb4) (CellsAt.owned 4 _ _ P.c4 m (by omega) h)
  have hcall : SysV.Call distvalsD (Track4.Sp.Fn.DistvalsMem P.G P.sg P.L P.p3 V.w3 P.c3
      (P.b .work4Sz) (P.b .work4) (DER P (deV V Z st.queue[0]!))) ret s := by
    refine ⟨?_, hK.df, ?_⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hK.rsp, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := P.r.isLt
      omega
    · have h := hK.mem
      rw [de_split] at h
      rw [hK.rsp, de_res]
      have k : ∀ {A B B' : Mem 64 → Prop}, (∀ m, B m → B' m) → ∀ m, (A ⋆ B) m → (A ⋆ B') m :=
        fun hB _ h => sep_mono (fun _ h => h) hB h
      exact k (k (k (k (k (k (fun _ h => sep_mono hdyn (fun _ h => h) h)))))) _ h
  have hp3 : P.p3.toNat + 4 * P.c3 ≤ 2 ^ 47 := by
    show (BitVec.ofInt 64 (P.b .work3)).toNat + 4 * P.c3 ≤ 2 ^ 47
    rw [BitVec.toNat_ofInt]
    have : (P.b .work3) % (2 ^ 64 : Nat) = P.b .work3 := Int.emod_eq_of_lt hb3.1 (by omega)
    rw [this]
    omega
  refine ProcSpec.call (ProcSpec.romInv (hDV P.G P.sg P.L st.lab[st.queue[0]!]! P.p3 V.w3 P.c3
    (P.b .work4Sz) (P.b .work4) (DER P (deV V Z st.queue[0]!)) ret)
    Track4.Sp.Search.sparse_sparseBit_inRom)
    ⟨⟨hcall, hK.rdi, hK.rsi, hK.rdx, hK.rcx, hlq, hc3, by omega, hp3⟩, hrom⟩ ?_
  rintro os' s' ⟨⟨rfl, ⟨hrsp', hdf', hsv, hm'⟩⟩, hrom'⟩
  obtain ⟨sbx, sbp, s12, s13, s14, s15⟩ := hsv
  rw [hK.rsp, de_res] at hm'
  have eq1 : (Owned 8 (P.r - 192#64) ⋆ (Owned 104 (P.r - 296#64) ⋆
      Track4.Sp.Fn.DistvalsMem P.G P.sg P.L P.p3
        (Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3) P.c3
        (P.b .work4Sz) (P.b .work4) (DER P (deV V Z st.queue[0]!)))) =
      DynBlock 4 (P.b .work4Sz) (P.b .work4) ⋆ (Owned 8 (P.r - 192#64) ⋆
        (Owned 104 (P.r - 296#64) ⋆ (SgAt P.sg P.L P.G ⋆
          (CellsAt 4 P.p3 (Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3) P.c3 ⋆
            (cell 8 (nausparseR.addr .work4Sz) (P.b .work4Sz) ⋆
              (cell 8 (nausparseR.addr .work4) (P.b .work4) ⋆
                DER P (deV V Z st.queue[0]!))))))) := by
    unfold Track4.Sp.Fn.DistvalsMem; ac_rfl
  rw [eq1] at hm'
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := hm'
  obtain ⟨w4, hw4⟩ := CellsAt.of_owned 4 P.p4 P.c4 m1 (by omega) h1.owned
  refine hk w4 s' ⟨by rw [hrsp', hK.rsp]; bv_omega, hdf', hrom', ?_, hK.hZ,
    by rw [s12]; exact hK.r12, by rw [s13]; exact hK.r13, by rw [s14]; exact hK.r14,
    by rw [s15]; exact hK.r15⟩
  have eq2 : Body P { deV V Z st.queue[0]! with
      w3 := Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3, w4 := w4 } =
      CellsAt 4 P.p4 w4 P.c4 ⋆ (Owned 8 (P.r - 192#64) ⋆
        (Owned 104 (P.r - 296#64) ⋆ (SgAt P.sg P.L P.G ⋆
          (CellsAt 4 P.p3 (Track4.Sp.Fn.distvalsOut P.G st.lab[st.queue[0]!]! V.w3) P.c3 ⋆
            (cell 8 (nausparseR.addr .work4Sz) (P.b .work4Sz) ⋆
              (cell 8 (nausparseR.addr .work4) (P.b .work4) ⋆
                DER P (deV V Z st.queue[0]!))))))) := by
    rw [deb_body_eq, de_split']; ac_rfl
  rw [eq2]
  exact ⟨m1, m2, hu, hd, hw4, h2⟩

end Track4.Sp.Fn.RefineSg
