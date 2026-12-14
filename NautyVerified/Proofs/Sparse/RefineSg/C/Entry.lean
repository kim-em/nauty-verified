import NautyVerified.Proofs.Sparse.RefineSg.C.EntryBytes

/-!
# From the footprint premises to the model state

`Start C s s2`: what the footprint premises (`loadFields`, `locate`, `readAll`, `callRun`,
`RegionsOk`, `WrittenBytes`) give the C proof: the memory holds the decoded state `s`,
the field loads, the model's run (`init`'s `CELLSTART`, then `mainLoop` ending in `s2`), and
the certificate for any exit memory that holds `s2`'s final state. `pre_entry` takes the
premises apart (the analogue of `RefineCells.pre_entry`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (fofs toMem)

/-- `CELLSTART` when `init` is set. -/
def initSt (P : Par) (s : St) : St :=
  if P.init then { s with cst := Sparse.RefineSg.starts P s.lab s.ptn P.n 0 s.cst } else s

/-- The final state: `longcode = MASH(longcode, numcells)`. -/
def finSt (s : St) : St := { s with longcode := Sparse.RefineSg.mash s.longcode s.numcells }

/-- The struct tail's bytes for the state `s`: `numcells`, `mv1`, `mv2`, `stk`. -/
def tailBytes (s : St) : List Nat :=
  Sparse.RefineSg.sBytes 4 s.numcells ++ Sparse.RefineSg.sBytes 4 s.mv1 ++
    Sparse.RefineSg.sBytes 4 s.mv2 ++ Sparse.RefineSg.arr 4 s.stk 80

/-- What the footprint premises give the C proof. -/
structure Start (C : Ctx) (s s2 : St) : Prop where
  memOk : MemOk C C.m0 s
  dims : Dims C.P
  /-- `Inv` after `CELLSTART` (only `cst` changes). -/
  inv : Inv C.P (initSt C.P s)
  main : Sparse.RefineSg.mainLoop C.P (s.nactive + C.P.n + 1) (initSt C.P s) = some s2
  f_lab : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 0)) = some (.Vptr C.blab C.olab)
  f_ptn : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 8)) = some (.Vptr C.bptn C.optn)
  f_as : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 16)) = some (.Vptr C.bas C.oas)
  f_v : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 24)) = some (.Vptr C.bv C.ov)
  f_d : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 32)) = some (.Vptr C.bd C.od)
  f_e : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 40)) = some (.Vptr C.be C.oe)
  f_cst : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 48)) = some (.Vptr C.bcst C.ocst)
  f_aq : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 56)) = some (.Vptr C.bact C.oact)
  f_hits : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 64)) = some (.Vptr C.bhits C.ohits)
  f_hcl : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 72)) = some (.Vptr C.bhcl C.ohcl)
  f_vm1 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 80)) = some (.Vptr C.bvm1 C.ovm1)
  f_vm2 : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 88)) = some (.Vptr C.bvm2 C.ovm2)
  f_vm1sz : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 96)) = some (.Vlong (lr C.P.vm1sz))
  f_vm2sz : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 104)) = some (.Vlong (lr C.P.vm2sz))
  f_longcode : Mem.loadv .Mint64 C.m0 (.Vptr C.bs (fofs 120)) = some (.Vlong (lr s.longcode))
  f_level : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 128)) = some (.Vint (ir C.P.level))
  f_n : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 132)) = some (.Vint (ir C.P.n))
  f_nactive : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 140)) = some (.Vint (ir s.nactive))
  /-- `init` is loaded as an `int`: zero iff the flag is clear. -/
  f_init : ∃ i : Lib.Integers.int, Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 144)) = some (.Vint i) ∧
    (C.P.init = !(Lib.Integers.Int.eq i Lib.Integers.Int.zero))
  f_numcells : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 148)) = some (.Vint (ir s.numcells))
  f_mv1 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 152)) = some (.Vint (ir s.mv1))
  f_mv2 : Mem.loadv .Mint32 C.m0 (.Vptr C.bs (fofs 156)) = some (.Vint (ir s.mv2))
  cert : ∀ (g : CompCert4Lean.Common.Globalenvs.Senv.t) (m' : mem), Agrees C.m0 C.locs m' →
    MemOk C m' s2 →
    Mem.loadbytes m' C.bs (zOfInt 148) (zOfInt 12) =
      some (toMem (Sparse.RefineSg.sBytes 4 s2.numcells ++ Sparse.RefineSg.sBytes 4 s2.mv1 ++
        Sparse.RefineSg.sBytes 4 s2.mv2)) →
    Sparse.RefineSg.Cert g [.Vptr C.bs Ptrofs.zero] C.m0 (.Vlong (lr (finSt s2).longcode)) m'

/-- `Inv` after `CELLSTART`, from `Dom` and the `int` ranges of the decoded arrays. -/
theorem inv_init {P : Par} {s : St} (hD : Sparse.RefineSg.Dom P s) (hptn : ∀ j, InInt (s.ptn j))
    (hlab : ∀ j, InInt (s.lab j)) (hcst : ∀ j, InInt (s.cst j)) (hhits : ∀ j, InInt (s.hits j))
    (hhcl : ∀ j, InInt (s.hcl j)) (hact : ∀ j, InInt (s.act j)) (hnc : InInt s.numcells)
    (hvm1 : ∀ i, -32768 ≤ s.vm1 i ∧ s.vm1 i ≤ 32767) (hvm2 : ∀ i, -32768 ≤ s.vm2 i ∧ s.vm2 i ≤ 32767)
    (hstk : ∀ j, InInt (s.stk j)) : Inv P (initSt P s) := by
  have hn : P.n < 2147483648 := by have := hD.n_le; have := hD.m_lt; omega
  have hcode := hD.longcode
  unfold initSt
  split
  · obtain ⟨c1, c2⟩ := starts_cst (P := P) (ptn := s.ptn) hn hD.lab hD.lab_inj hcst
    exact ⟨hptn, hD.last, hD.lab, hlab, c1, c2, hhits, hhcl, hD.act, hact, hD.nactive, hnc, hD.mv1, hD.mv2,
      hvm1, hvm2, hstk, by dsimp only; omega⟩
  · rename_i hini
    exact ⟨hptn, hD.last, hD.lab, hlab, hD.cst (by simpa using hini), hcst, hhits, hhcl, hD.act, hact,
      hD.nactive, hnc, hD.mv1, hD.mv2, hvm1, hvm2, hstk, by omega⟩

set_option maxHeartbeats 20000000 in
/-- The footprint premises give a `Start`. -/
theorem pre_entry {args : List val} {m₀ : mem} (h : Sparse.RefineSg.Pre args m₀)
    (hB : Sparse.RefineSg.WrittenBytes args m₀) :
    ∃ C s s2, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s s2 := by
  obtain ⟨b, ptrs, locs, ins, res, outs, rfl, hfld, hloc, hdist, hread, hrun, hok⟩ := h
  have hfld0 := hfld
  have hloc0 := hloc
  have hread0 := hread
  have hrun0 := hrun
  have hB' := hB ptrs locs hfld hloc
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.fields] at hfld
  obtain ⟨b0, o0, v0, p0, hb0, hv0, hf0, rfl⟩ := RefineCells.loadFields_cons hfld
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb0
  obtain ⟨rfl, rfl⟩ := hb0
  obtain ⟨b1, o1, v1, p1, hb1, hv1, hf1, rfl⟩ := RefineCells.loadFields_cons hf0
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb1
  obtain ⟨rfl, rfl⟩ := hb1
  obtain ⟨b2, o2, v2, p2, hb2, hv2, hf2, rfl⟩ := RefineCells.loadFields_cons hf1
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb2
  obtain ⟨rfl, rfl⟩ := hb2
  obtain ⟨b3, o3, v3, p3, hb3, hv3, hf3, rfl⟩ := RefineCells.loadFields_cons hf2
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb3
  obtain ⟨rfl, rfl⟩ := hb3
  obtain ⟨b4, o4, v4, p4, hb4, hv4, hf4, rfl⟩ := RefineCells.loadFields_cons hf3
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb4
  obtain ⟨rfl, rfl⟩ := hb4
  obtain ⟨b5, o5, v5, p5, hb5, hv5, hf5, rfl⟩ := RefineCells.loadFields_cons hf4
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb5
  obtain ⟨rfl, rfl⟩ := hb5
  obtain ⟨b6, o6, v6, p6, hb6, hv6, hf6, rfl⟩ := RefineCells.loadFields_cons hf5
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb6
  obtain ⟨rfl, rfl⟩ := hb6
  obtain ⟨b7, o7, v7, p7, hb7, hv7, hf7, rfl⟩ := RefineCells.loadFields_cons hf6
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb7
  obtain ⟨rfl, rfl⟩ := hb7
  obtain ⟨b8, o8, v8, p8, hb8, hv8, hf8, rfl⟩ := RefineCells.loadFields_cons hf7
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb8
  obtain ⟨rfl, rfl⟩ := hb8
  obtain ⟨b9, o9, v9, p9, hb9, hv9, hf9, rfl⟩ := RefineCells.loadFields_cons hf8
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb9
  obtain ⟨rfl, rfl⟩ := hb9
  obtain ⟨b10, o10, v10, p10, hb10, hv10, hf10, rfl⟩ := RefineCells.loadFields_cons hf9
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb10
  obtain ⟨rfl, rfl⟩ := hb10
  obtain ⟨b11, o11, v11, p11, hb11, hv11, hf11, rfl⟩ := RefineCells.loadFields_cons hf10
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb11
  obtain ⟨rfl, rfl⟩ := hb11
  obtain ⟨b12, o12, v12, p12, hb12, hv12, hf12, rfl⟩ := RefineCells.loadFields_cons hf11
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb12
  obtain ⟨rfl, rfl⟩ := hb12
  obtain ⟨b13, o13, v13, p13, hb13, hv13, hf13, rfl⟩ := RefineCells.loadFields_cons hf12
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb13
  obtain ⟨rfl, rfl⟩ := hb13
  obtain ⟨b14, o14, v14, p14, hb14, hv14, hf14, rfl⟩ := RefineCells.loadFields_cons hf13
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb14
  obtain ⟨rfl, rfl⟩ := hb14
  obtain ⟨b15, o15, v15, p15, hb15, hv15, hf15, rfl⟩ := RefineCells.loadFields_cons hf14
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb15
  obtain ⟨rfl, rfl⟩ := hb15
  obtain ⟨b16, o16, v16, p16, hb16, hv16, hf16, rfl⟩ := RefineCells.loadFields_cons hf15
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb16
  obtain ⟨rfl, rfl⟩ := hb16
  obtain ⟨b17, o17, v17, p17, hb17, hv17, hf17, rfl⟩ := RefineCells.loadFields_cons hf16
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb17
  obtain ⟨rfl, rfl⟩ := hb17
  obtain ⟨b18, o18, v18, p18, hb18, hv18, hf18, rfl⟩ := RefineCells.loadFields_cons hf17
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb18
  obtain ⟨rfl, rfl⟩ := hb18
  obtain ⟨b19, o19, v19, p19, hb19, hv19, hf19, rfl⟩ := RefineCells.loadFields_cons hf18
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb19
  obtain ⟨rfl, rfl⟩ := hb19
  obtain ⟨b20, o20, v20, p20, hb20, hv20, hf20, rfl⟩ := RefineCells.loadFields_cons hf19
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hb20
  obtain ⟨rfl, rfl⟩ := hb20
  simp only [loadFields, Option.some.injEq] at hf20
  subst hf20
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.regions, List.cons_append, List.nil_append] at hloc
  obtain ⟨Blab, Olab, L0, hx0, hl0, rfl⟩ := RefineCells.locate_cons hloc
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx0
  subst hx0
  obtain ⟨Bptn, Optn, L1, hx1, hl1, rfl⟩ := RefineCells.locate_cons hl0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx1
  subst hx1
  obtain ⟨Bas, Oas, L2, hx2, hl2, rfl⟩ := RefineCells.locate_cons hl1
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx2
  subst hx2
  obtain ⟨Bv, Ov, L3, hx3, hl3, rfl⟩ := RefineCells.locate_cons hl2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx3
  subst hx3
  obtain ⟨Bd, Od, L4, hx4, hl4, rfl⟩ := RefineCells.locate_cons hl3
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx4
  subst hx4
  obtain ⟨Be, Oe, L5, hx5, hl5, rfl⟩ := RefineCells.locate_cons hl4
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx5
  subst hx5
  obtain ⟨Bcst, Ocst, L6, hx6, hl6, rfl⟩ := RefineCells.locate_cons hl5
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx6
  subst hx6
  obtain ⟨Bact, Oact, L7, hx7, hl7, rfl⟩ := RefineCells.locate_cons hl6
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx7
  subst hx7
  obtain ⟨Bhits, Ohits, L8, hx8, hl8, rfl⟩ := RefineCells.locate_cons hl7
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx8
  subst hx8
  obtain ⟨Bhcl, Ohcl, L9, hx9, hl9, rfl⟩ := RefineCells.locate_cons hl8
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx9
  subst hx9
  obtain ⟨Bvm1, Ovm1, L10, hx10, hl10, rfl⟩ := RefineCells.locate_cons hl9
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx10
  subst hx10
  obtain ⟨Bvm2, Ovm2, L11, hx11, hl11, rfl⟩ := RefineCells.locate_cons hl10
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx11
  subst hx11
  obtain ⟨B12, O12, L12, hx12, hl12, rfl⟩ := RefineCells.locate_cons hl11
  simp only [List.getElem?_cons_zero, Option.some.injEq, val.Vptr.injEq] at hx12
  obtain ⟨rfl, rfl⟩ := hx12
  simp only [locate, Option.some.injEq] at hl12
  subst hl12
  simp only [List.map, List.getElem?_cons_succ, List.getElem?_cons_zero] at hloc hread hok hdist hB' ⊢
  simp only [Sparse.RefineSg.spec, Sparse.RefineSg.callRun, List.cons_append, List.nil_append, List.map,
    List.getElem?_cons_succ, List.getElem?_cons_zero] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i z1 z2 el lc lvl nI mI na ini e12 e13 e14 e15 e16 e17 e18 e19 e20
  obtain rfl := RefineCells.view_some e12 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e13 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e14 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e15 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e16 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e17 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e18 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e19 (fun _ _ => by simp) (by simp)
  obtain rfl := RefineCells.view_some e20 (fun _ _ => by simp) (by simp)
  clear hloc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19
  simp only [view, Sparse.RefineSg.len] at hB' hread hok hdist hrun ⊢
  obtain ⟨bs0, xs0, r0, hz0, ha0, hlb0, hrb0, hr0, rfl⟩ := RefineCells.readAll_cons hread
  obtain ⟨bs1, xs1, r1, hz1, ha1, hlb1, hrb1, hr1, rfl⟩ := RefineCells.readAll_cons hr0
  obtain ⟨bs2, xs2, r2, hz2, ha2, hlb2, hrb2, hr2, rfl⟩ := RefineCells.readAll_cons hr1
  obtain ⟨bs3, xs3, r3, hz3, ha3, hlb3, hrb3, hr3, rfl⟩ := RefineCells.readAll_cons hr2
  obtain ⟨bs4, xs4, r4, hz4, ha4, hlb4, hrb4, hr4, rfl⟩ := RefineCells.readAll_cons hr3
  obtain ⟨bs5, xs5, r5, hz5, ha5, hlb5, hrb5, hr5, rfl⟩ := RefineCells.readAll_cons hr4
  obtain ⟨bs6, xs6, r6, hz6, ha6, hlb6, hrb6, hr6, rfl⟩ := RefineCells.readAll_cons hr5
  obtain ⟨bs7, xs7, r7, hz7, ha7, hlb7, hrb7, hr7, rfl⟩ := RefineCells.readAll_cons hr6
  obtain ⟨bs8, xs8, r8, hz8, ha8, hlb8, hrb8, hr8, rfl⟩ := RefineCells.readAll_cons hr7
  obtain ⟨bs9, xs9, r9, hz9, ha9, hlb9, hrb9, hr9, rfl⟩ := RefineCells.readAll_cons hr8
  obtain ⟨bs10, xs10, r10, hz10, ha10, hlb10, hrb10, hr10, rfl⟩ := RefineCells.readAll_cons hr9
  obtain ⟨bs11, xs11, r11, hz11, ha11, hlb11, hrb11, hr11, rfl⟩ := RefineCells.readAll_cons hr10
  obtain ⟨bs12, xs12, r12, hz12, ha12, hlb12, hrb12, hr12, rfl⟩ := RefineCells.readAll_cons hr11
  simp only [readAll, Option.some.injEq] at hr12
  subst hr12
  simp only [RefineCells.add_repr0] at hB' hok hdist hlb0 hlb1 hlb2 hlb3 hlb4 hlb5 hlb6 hlb7 hlb8 hlb9 hlb10 hlb11 hlb12 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12
  simp only [Sparse.RefineSg.onBytes, Sparse.RefineSg.decode, List.map] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i hnn
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp, Prod.mk.injEq] at hrun
  obtain ⟨sF, hrunP, rfl, rfl⟩ := hrun
  split at hnn
  rotate_left
  · cases hnn
  rename_i hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at hnn
  obtain ⟨rfl, rfl⟩ := hnn
  have hdist' : [b, Blab, Bptn, Bas, Bv, Bd, Be, Bcst, Bact, Bhits, Bhcl, Bvm1, Bvm2].Pairwise (· ≠ ·) := by
    simpa using hdist
  generalize hPe : (Par.mk (intOfZ (Int.signed nI)).toNat (intOfZ (Int.signed mI)).toNat
      (intOfZ (Int.signed lvl)) (decide (intOfZ (Int.signed ini) ≠ 0))
      (intOfZ (Int64.signed z1)).toNat (intOfZ (Int64.signed z2)).toNat (intOfZ (Int64.signed el)).toNat
      (Sparse.RefineSg.uAt 8 (List.map Sparse.RefineSg.byteNat xs3))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs4))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs5))) = P at hrunP
  generalize hse : (St.mk (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs0))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs1))
      (Sparse.RefineSg.wordAt (List.map Sparse.RefineSg.byteNat xs2))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs6))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs7))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs8))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs9))
      (Sparse.RefineSg.sAt 2 (List.map Sparse.RefineSg.byteNat xs10))
      (Sparse.RefineSg.sAt 2 (List.map Sparse.RefineSg.byteNat xs11))
      (fun i => Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs12) (i + 3))
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs12) 0)
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs12) 1)
      (Sparse.RefineSg.sAt 4 (List.map Sparse.RefineSg.byteNat xs12) 2)
      (intOfZ (Int.signed na)).toNat (intOfZ (Int64.signed lc)).toNat) = s at hrunP
  unfold Sparse.RefineSg.run at hrunP
  split at hrunP
  rotate_left
  · cases hrunP
  rename_i hdom
  simp only [Option.map_eq_some_iff] at hrunP
  obtain ⟨s2, hmain, rfl⟩ := hrunP
  have hmain' : Sparse.RefineSg.mainLoop P (s.nactive + P.n + 1) (initSt P s) = some s2 := by
    have e : (initSt P s).nactive = s.nactive := by unfold initSt; split <;> rfl
    rw [← e]; exact hmain
  have hb := fun (xs : List byte) => sAt4_inInt (RefineCells.bytes_lt_of xs)
  have hb2 := fun (xs : List byte) => sAt2_range (RefineCells.bytes_lt_of xs)
  have hinv : Inv P (initSt P s) := by
    subst hse
    exact inv_init hdom (hb xs1) (hb xs0) (hb xs6) (hb xs8) (hb xs9) (hb xs7) (hb xs12 0) (hb2 xs10) (hb2 xs11)
      (fun i => hb xs12 (i + 3))
  refine ⟨⟨b, Blab, Bptn, Bas, Bv, Bd, Be, Bcst, Bact, Bhits, Bhcl, Bvm1, Bvm2, Olab, Optn, Oas, Ov, Od, Oe,
    Ocst, Oact, Ohits, Ohcl, Ovm1, Ovm2, P, m₀, hdist'⟩, s, s2, rfl, rfl, ?_⟩
  obtain ⟨hn0, hnm, hm31, hlast, hlab, hlabi, hrows, hcst, hvm1, hvm2, hmv1, hmv2, hna, hact, hcode⟩ := hdom
  subst hPe hse
  dsimp only at hn0 hnm hm31 hlast hlab hlabi hrows hcst hvm1 hvm2 hmv1 hmv2 hna hact hcode
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, -⟩ := hpos
  have k0 := hok 0 _ rfl
  have k1 := hok 1 _ rfl
  have k2 := hok 2 _ rfl
  have k3 := hok 3 _ rfl
  have k4 := hok 4 _ rfl
  have k5 := hok 5 _ rfl
  have k6 := hok 6 _ rfl
  have k7 := hok 7 _ rfl
  have k8 := hok 8 _ rfl
  have k9 := hok 9 _ rfl
  have k10 := hok 10 _ rfl
  have k11 := hok 11 _ rfl
  have k12 := hok 12 _ rfl
  simp only [Sparse.RefineSg.aligns, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, forall_const] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  obtain ⟨tS, tL, tW⟩ := tail_entry hlb12 hrb12 k12.2.2
  have hbm0 := bm_entry hlb12 hrb12
  have hl12 : xs12.length = 844 := by
    have := Mem.loadbytes_length _ _ _ _ _ hlb12
    rw [RefineCells.mapM_byteOf_some hrb12, List.length_map] at this
    rw [this]; rfl
  have hnI : (intOfZ (Int.signed nI)).toNat < 2147483648 := by omega
  refine { main := hmain', memOk := ?memOk, dims := ?dims, inv := ?inv, f_lab := ?f_lab, f_ptn := ?f_ptn,
             f_as := ?f_as, f_v := ?f_v, f_d := ?f_d, f_e := ?f_e, f_cst := ?f_cst, f_aq := ?f_aq,
             f_hits := ?f_hits, f_hcl := ?f_hcl, f_vm1 := ?f_vm1, f_vm2 := ?f_vm2, f_vm1sz := ?f_vm1sz,
             f_vm2sz := ?f_vm2sz, f_longcode := ?f_longcode, f_level := ?f_level, f_n := ?f_n,
             f_nactive := ?f_nactive, f_init := ?f_init, f_numcells := ?f_numcells, f_mv1 := ?f_mv1,
             f_mv2 := ?f_mv2, cert := ?cert }
  case memOk =>
    obtain ⟨ys, hys⟩ := hB' ⟨Bas, Oas, 8 * (intOfZ (Int.signed mI)).toNat, true, true⟩ (by simp) rfl
    obtain ⟨hA, hAB⟩ := act_entry' hlb2 hrb2 hys k2.1 k2.2.1 k2.2.2
    exact ⟨Agrees.refl _ _, arr32_entry' hlb0 hrb0 k0.1 k0.2.1 k0.2.2,
      arr32_entry' hlb1 hrb1 k1.1 k1.2.1 k1.2.2, hA, hAB, ro_entry' hlb3 hrb3 k3.1 k3.2.1,
      roi_entry hlb4 hrb4 k4.1 k4.2.1, roi_entry hlb5 hrb5 k5.1 k5.2.1,
      arr32_entry' hlb6 hrb6 k6.1 k6.2.1 k6.2.2, arr32_entry' hlb7 hrb7 k7.1 k7.2.1 k7.2.2,
      arr32_entry' hlb8 hrb8 k8.1 k8.2.1 k8.2.2, arr32_entry' hlb9 hrb9 k9.1 k9.2.1 k9.2.2,
      arr16_entry hlb10 hrb10 k10.1 k10.2.1 k10.2.2, arr16_entry hlb11 hrb11 k11.1 k11.2.1 k11.2.2, tS, tW, rfl⟩
  case dims =>
    have : 0 ≤ intOfZ (Ptrofs.unsigned Ovm1) := RefineCells.base_nonneg Ovm1
    have : 0 ≤ intOfZ (Ptrofs.unsigned Ovm2) := RefineCells.base_nonneg Ovm2
    have : 0 ≤ intOfZ (Ptrofs.unsigned Oe) := RefineCells.base_nonneg Oe
    have := k10.2.1
    have := k11.2.1
    have := k5.2.1
    exact ⟨hn0, hnm, hm31, hvm1, hvm2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by show InInt (intOfZ (Int.signed lvl))
         rw [intOfZ_Int_signed]
         exact ⟨by have := BitVec.le_toInt (bv32 lvl); simpa using this,
           by have := @BitVec.toInt_lt 32 (bv32 lvl); simpa using this⟩,
      hrows, sAt4_inInt (RefineCells.bytes_lt_of xs4), sAt4_inInt (RefineCells.bytes_lt_of xs5), v_lt⟩
  case inv => exact hinv
  case f_lab => exact RefineCells.bind_concrete hv0
  case f_ptn => exact RefineCells.bind_concrete hv1
  case f_as => exact RefineCells.bind_concrete hv2
  case f_v => exact RefineCells.bind_concrete hv3
  case f_d => exact RefineCells.bind_concrete hv4
  case f_e => exact RefineCells.bind_concrete hv5
  case f_cst => exact RefineCells.bind_concrete hv6
  case f_aq => exact RefineCells.bind_concrete hv7
  case f_hits => exact RefineCells.bind_concrete hv8
  case f_hcl => exact RefineCells.bind_concrete hv9
  case f_vm1 => exact RefineCells.bind_concrete hv10
  case f_vm2 => exact RefineCells.bind_concrete hv11
  case f_vm1sz =>
    show _ = some (val.Vlong (lr ((intOfZ (Int64.signed z1)).toNat : Int)))
    rw [Int.toNat_of_nonneg hp1, RefineCells.lr_signed]; exact RefineCells.bind_concrete hv12
  case f_vm2sz =>
    show _ = some (val.Vlong (lr ((intOfZ (Int64.signed z2)).toNat : Int)))
    rw [Int.toNat_of_nonneg hp2, RefineCells.lr_signed]; exact RefineCells.bind_concrete hv13
  case f_longcode =>
    show _ = some (val.Vlong (lr ((intOfZ (Int64.signed lc)).toNat : Int)))
    rw [Int.toNat_of_nonneg hp4, RefineCells.lr_signed]; exact RefineCells.bind_concrete hv15
  case f_level =>
    show _ = some (val.Vint (ir (intOfZ (Int.signed lvl))))
    rw [RefineCells.ir_signed]; exact RefineCells.bind_concrete hv16
  case f_n =>
    show _ = some (val.Vint (ir ((intOfZ (Int.signed nI)).toNat : Int)))
    rw [Int.toNat_of_nonneg hp5, RefineCells.ir_signed]; exact RefineCells.bind_concrete hv17
  case f_nactive =>
    show _ = some (val.Vint (ir ((intOfZ (Int.signed na)).toNat : Int)))
    rw [Int.toNat_of_nonneg hp7, RefineCells.ir_signed]; exact RefineCells.bind_concrete hv19
  case f_init =>
    exact ⟨ini, RefineCells.bind_concrete hv20, init_flag ini⟩
  case f_numcells => exact tL 0 (by decide)
  case f_mv1 => exact tL 1 (by decide)
  case f_mv2 => exact tL 2 (by decide)
  case cert =>
    intro g m' hag hM' hhm
    simp only [RefineCells.add_repr0] at hloc0 hread0
    refine sem_of_agrees (S := Sparse.RefineSg.spec) (fun a ha => by simp at ha; subst ha; trivial) hfld0 hloc0
      ?disj hread0 hrun0 ?len ?wr hag ?cont
    case disj =>
      have hd := hdist'
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, ne_eq] at hd
      obtain ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6, d0_7, d0_8, d0_9, d0_10, d0_11, d0_12⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6, d1_7, d1_8, d1_9, d1_10, d1_11, d1_12⟩, ⟨d2_3, d2_4, d2_5, d2_6, d2_7, d2_8, d2_9, d2_10, d2_11, d2_12⟩, ⟨d3_4, d3_5, d3_6, d3_7, d3_8, d3_9, d3_10, d3_11, d3_12⟩, ⟨d4_5, d4_6, d4_7, d4_8, d4_9, d4_10, d4_11, d4_12⟩, ⟨d5_6, d5_7, d5_8, d5_9, d5_10, d5_11, d5_12⟩, ⟨d6_7, d6_8, d6_9, d6_10, d6_11, d6_12⟩, ⟨d7_8, d7_9, d7_10, d7_11, d7_12⟩, ⟨d8_9, d8_10, d8_11, d8_12⟩, ⟨d9_10, d9_11, d9_12⟩, ⟨d10_11, d10_12⟩, d11_12, -⟩ := hd
      have s64 : size_chunk_nat .Mint64 = 8 := by decide
      have s32 : size_chunk_nat .Mint32 = 4 := by decide
      simp only [Disjoint, Sparse.RefineSg.spec, Sparse.RefineSg.fields, fieldLocs, List.getElem?_cons_zero,
        List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, s64, s32]
      repeat' apply And.intro
      all_goals first
        | (intro _ h; exact h.elim)
        | (left; dsimp only; intro h; first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
        | (right; dsimp only
           try simp (disch := decide) only [RefineCells.fofs_unsigned, intOfZ_zOfInt]
           omega)
    case len => simp [Sparse.RefineSg.encode]
    case wr =>
      intro p hp hw
      simp only [Sparse.RefineSg.encode, List.map, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      all_goals dsimp only
      all_goals refine ⟨by simp [arr4_eq, words_eq, sBytes4_eq, RefineCells.length_ints,
        RefineCells.length_words, RefineCells.length_intBytes, length_arr2, view, Sparse.RefineSg.len,
        List.length_drop, hl12], ?_⟩
      · exact k0.2.2
      · exact k1.2.2
      · exact k2.2.2
      · exact k6.2.2
      · exact k7.2.2
      · exact k8.2.2
      · exact k9.2.2
      · exact k10.2.2
      · exact k11.2.2
      · exact k12.2.2
    case cont =>
      intro p hp hw
      simp only [Sparse.RefineSg.encode, List.map, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false, List.getD] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (try simp at hw)
      · exact RefineCells.cont_int hM'.lab
      · exact RefineCells.cont_int hM'.ptn
      · exact RefineCells.cont_words hM'.asB
      · exact RefineCells.cont_int hM'.cst
      · exact RefineCells.cont_int hM'.aq
      · exact RefineCells.cont_int hM'.hits
      · exact RefineCells.cont_int hM'.hcl
      · exact cont_short hM'.vm1
      · exact cont_short hM'.vm2
      · exact tail_cont hhm hM'.stk (hM'.bm.trans hbm0)

end NautyVerified.Proofs.RefineSg
