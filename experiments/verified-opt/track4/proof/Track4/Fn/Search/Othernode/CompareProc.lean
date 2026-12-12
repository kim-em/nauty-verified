import Track4.Fn.Search.Othernode.Compare

/-!
# `othernode0`: index 47 to 76 in the process

`ocompare_proc`: `OAtD` (47) to `OAtC` (76), with the statics at
`compareCodes level code (st2 ctx level nc st)`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr statics_fc_load storeInt_val idx_addr'
  rbp_level st2)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)


/-! ## From index 47 to 76 in the process -/

theorem cmpCanon_eqlevFirst {n : Nat} (level code : Nat) (st : Search n) :
    (cmpCanon level code st).eqlevFirst = st.eqlevFirst := by
  rw [cmpCanon_eq]
  have hB : ∀ x : Search n, (cmpCanonB level code x).eqlevFirst = x.eqlevFirst := by
    intro x; unfold cmpCanonB; split <;> rfl
  rw [hB]; unfold cmpCanonA; repeat' split
  all_goals rfl

/-- At `L40232a` (index 76), after `compareCodes`: the statics hold
`compareCodes level code (st2 ctx level nc st)` with `code` the refinement's code, the `ret` slot
`level - 1`, `eax = code`, `ecx = eqlev_first`, `esi = getcanon = 1`. -/
def OAtC (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n)
    (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) : Prop :=
  let rs := Hex.GraphIso.Nauty.refine ctx level st.lab st.ptn st.active nc
  let st' := Hex.GraphIso.Nauty.compareCodes level rs.longcode (st2 ctx level nc st)
  ∃ (b : OP → Int) (chain : List TcNode) (nd : TcNode),
    chain[level - 1]? = some nd ∧ ChainOk S.M chain ∧
    chain.take (level - 1) = chain0.take (level - 1) ∧
    OBody E b (NautyStatics S ctx st' pre nsp chain ⋆ (Heap ⋆ Z)) s ∧
    OSaved E b ∧ b .nc = rs.numcells ∧ b .code = rs.longcode ∧
    BitVec.ofInt 32 (b .ret) = BitVec.ofNat 32 (level - 1) ∧
    s.regs.rsp.toBitVec = E.a ∧ s.df = false ∧
    s.regs.r14.toBitVec = nd.1 ∧ s.regs.r13.toBitVec = nd.2.1 ∧ s.regs.r15 = 0 ∧
    s.regs.r12 = E.t.regs.rdi ∧ s.regs.rbp = E.t.regs.rsi ∧
    s.regs.rbx.toBitVec.setWidth 32 = E.t.regs.rdx.toBitVec.setWidth 32 ∧
    s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 rs.longcode ∧
    s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 st'.eqlevFirst ∧
    s.regs.rsi.toBitVec.setWidth 32 = 1#32

section P
attribute [local instance] chunk019_layout

/-- **`qinvar` and `compareCodes`** (index 47 to 76). -/
theorem ocompare_proc (E : Env) {n : Nat} (S : SLoc) (ctx : Hex.GraphIso.Nauty.Ctx n)
    (st : Search n) (pre nsp : Bool) (chain0 : List TcNode) (level nc : Nat) (Z : Mem 64 → Prop)
    (s : MachineData) (os : OS) (G : Proc → Prop) (hl1 : 1 ≤ level) (hln : level ≤ n)
    (hrdx : E.t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hA : OAtD E S ctx st pre nsp chain0 level nc Z s) (hT : Tabs s)
    (hk : ∀ s', OAtC E S ctx st pre nsp chain0 level nc Z s' → Tabs s' →
      Eventually (Proc.step denseImage) G ⟨⟨s', chunk019.toExecutable.addrOf 76⟩, os, none⟩) :
    Eventually (Proc.step denseImage) G ⟨⟨s, chunk019.toExecutable.addrOf 47⟩, os, none⟩ := by
  obtain ⟨b, chain, nd, hnd, hok, htake, hB, hsv, hbnc, hq, hbc, hrsp, hdf, hr14, hr13, hr15,
    hr12, hrbp, hrbx⟩ := hA
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = Hex.GraphIso.Nauty.refine ctx level st.lab st.ptn st.active nc :=
    ⟨_, rfl⟩
  rw [← hrs] at hbnc hbc
  have hc : rs.longcode < 32768 := by
    have := visit_code_lt ctx level nc { st with numnodes := st.numnodes + 1 }
    rw [hrs]; exact Nat.lt_trans this (by decide)
  have hrbx' : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level := hrbx.trans hrdx
  refine run019 (oseg_q E b _ s hrsp hB hq) hT ?_
  rintro ⟨s1, pc1⟩ ⟨hpc1, hdm1, hrsp1, hdf1, hrax1, hb1, hp1, h121, h131, h141, h151⟩ hT1
  simp only at hpc1 hdm1 hrsp1 hdf1 hrax1 hb1 hp1 h121 h131 h141 h151 hT1
  subst hpc1
  have hB1 : OBody E b (NautyStatics S ctx (st2 ctx level nc st) pre nsp chain ⋆ (Heap ⋆ Z)) s1 := by
    unfold OBody; rw [hdm1]; exact hB
  rw [hbc, BitVec.ofInt_natCast] at hrax1
  refine run019 (oseg_cf E b s1 S ctx _ pre nsp chain (Heap ⋆ Z) level rs.longcode hl1 hln hc
    hrsp1 hrax1 (by rw [hb1]; exact hrbx') hB1) hT1 ?_
  rintro ⟨s2, pc2⟩ ⟨hpc2, v, hB2, hv, hrsp2, hdf2, hrcx2, hrax2, hb2, hp2, h122, h132, h142, h152⟩
    hT2
  simp only at hpc2 hB2 hrsp2 hdf2 hrcx2 hrax2 hb2 hp2 h122 h132 h142 h152 hT2
  subst hpc2
  refine run019 (oseg_cc E (setF b .ret v) s2 S ctx _ pre nsp chain (Heap ⋆ Z) level rs.longcode
    hl1 hln hc (by rw [hrsp2]; exact hrsp1) (by rw [hrax2]; exact hrax1)
    (by rw [hb2, hb1]; exact hrbx') (by rw [setF_self]; exact hv) hB2) hT2 ?_
  rintro ⟨s3, pc3⟩ ⟨hpc3, hB3, hrsp3, hdf3, hrsi3, hrcx3, hrax3, hb3, hp3, h123, h133, h143, h153⟩
    hT3
  simp only at hpc3 hB3 hrsp3 hdf3 hrsi3 hrcx3 hrax3 hb3 hp3 h123 h133 h143 h153 hT3
  subst hpc3
  refine hk s3 ⟨setF b .ret v, chain, nd, hnd, hok, htake, ?_, hsv.set _ (by decide),
    by rw [setF_ne _ _ (by decide)]; rw [← hrs]; exact hbnc, by rw [setF_ne _ _ (by decide), ← hrs]; exact hbc,
    by rw [setF_self]; exact hv, by rw [hrsp3, hrsp2]; exact hrsp1,
    by rw [hdf3, hdf2, hdf1]; exact hdf,
    by rw [h143, h142, h141]; exact hr14, by rw [h133, h132, h131]; exact hr13,
    by rw [h153, h152, h151]; exact hr15, by rw [h123, h122, h121]; exact hr12,
    by rw [hp3, hp2, hp1]; exact hrbp, by rw [hb3, hb2, hb1]; exact hrbx,
    by rw [hrax3, hrax2]; rw [hrs] at hrax1; exact hrax1,
    by rw [hrcx3, hrcx2, compareCodes_eq, cmpCanon_eqlevFirst, hrs],
    hrsi3⟩ hT3
  rw [compareCodes_eq, ← hrs]
  exact hB3

end P

end Track4.Search.Othernode
