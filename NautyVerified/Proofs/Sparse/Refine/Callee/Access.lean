import NautyVerified.Proofs.Sparse.Refine.Callee.Syntax
import NautyVerified.Proofs.Sparse.Refine.Trivial.Marks
import NautyVerified.Proofs.Sparse.Refine.Nontrivial.Scan
import NautyVerified.Proofs.Sparse.Distvals.Search
import NautyVerified.Proofs.Sparse.Isautom.Loops

/-!
# Reading and writing `refine_sg`'s arrays through the callees' locals

The outlined loops hold `work1`, `work3`, `work4` and the mark arrays in
pointer temporaries and the mark values in `short` temporaries. These are the
reads and stores of `Access`, `Clear` and `Trivial.Marks` with such a
temporary in place of the global. `epOf L i` is the address of `e[i]`:
`ep = e + v[x]` starts there (`ep_init`), `++ep` moves to `i + 1` (`ep_succ`)
and `*ep` reads the neighbour (`eval_ep`).
-/

namespace NautyVerified.Proofs.Sparse.Refine.Callee

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Source NautyVerified.Proofs.Sparse NautyVerified.Proofs.Sparse.Refine
open NautyVerified.Proofs.Set (sk pv)
open Hex.GraphIso.Nauty.Sparse (RefineSt Graph)

attribute [local instance] NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat} {L : Loc} {G : Hex.SparseGraph n} {t : RefineSt n} {S : Scr}

/-! ## The row pointer -/

/-- The address of `e[i]`. -/
def epOf (L : Loc) (i : Nat) : ptrofs := Ptrofs.add L.eo (Ptrofs.repr (zOfInt (4 * i)))

theorem ep_unsigned (L : Loc) {i : Nat} (h : intOfZ (Ptrofs.unsigned L.eo) + 4 * i < 2 ^ 64) :
    Ptrofs.unsigned (epOf L i) = elemOfs .Mint32 (intOfZ (Ptrofs.unsigned L.eo)) i := by
  apply intOfZ_injective
  rw [intOfZ_Ptrofs_unsigned, elemOfs, intOfZ_zOfInt]
  simp only [epOf, bvp_add, bvp_repr, intOfZ_zOfInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hb : ((bvp L.eo).toNat : Int) = intOfZ (Ptrofs.unsigned L.eo) := by
    rw [intOfZ_Ptrofs_unsigned]
  have h4 : ((4 * (i : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = 4 * i := by omega
  rw [h4]
  have hlt : (bvp L.eo).toNat + 4 * i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  push_cast
  have hc4 : csize .Mint32 = 4 := by decide
  rw [hc4]
  omega

/-! ## The callees' temporaries -/

/-- `refine_sg_hits`'s temporaries that the loops only read. -/
structure HT (le : temp_env) (L : Loc) (n st : Nat) : Prop where
  lab : PTree.get id.lab le = some (.Vptr L.bl L.lofs)
  ptn : PTree.get id.ptn le = some (.Vptr L.bp L.pofs)
  level : PTree.get id.level le = some (.Vint (ir L.level))
  n : PTree.get id.n le = some (.Vint (ir n))
  v : PTree.get id.v le = some (.Vptr L.bv L.vo)
  d : PTree.get id.d le = some (.Vptr L.bd L.dofs)
  e : PTree.get id.e le = some (.Vptr L.be L.eo)
  cst : PTree.get id.«cst» le = some (.Vptr L.b1 Ptrofs.zero)
  hts : PTree.get id.«hts» le = some (.Vptr L.b3 Ptrofs.zero)
  hcl : PTree.get id.«hcl» le = some (.Vptr L.b4 Ptrofs.zero)
  vm : PTree.get id.«vm» le = some (.Vptr L.mb1 Ptrofs.zero)
  mv : PTree.get id.«mv» le = some (.Vint (ir st))

/-- The temporaries `HT` reads. -/
def htArgs : List ident :=
  [id.lab, id.ptn, id.level, id.n, id.v, id.d, id.e, id.«cst», id.«hts», id.«hcl», id.«vm», id.«mv»]

theorem HT.frame {le le' : temp_env} {n st : Nat} (h : HT le L n st) {ws : List ident}
    (ho : ∀ x, x ∉ ws → PTree.get x le' = PTree.get x le) (hws : ∀ x ∈ ws, x ∉ htArgs) :
    HT le' L n st := by
  have g : ∀ x ∈ htArgs, PTree.get x le' = PTree.get x le := fun x hx =>
    ho x fun hm => hws x hm hx
  exact ⟨(g _ (by simp [htArgs])).trans h.lab, (g _ (by simp [htArgs])).trans h.ptn,
    (g _ (by simp [htArgs])).trans h.level, (g _ (by simp [htArgs])).trans h.n,
    (g _ (by simp [htArgs])).trans h.v, (g _ (by simp [htArgs])).trans h.d,
    (g _ (by simp [htArgs])).trans h.e, (g _ (by simp [htArgs])).trans h.cst,
    (g _ (by simp [htArgs])).trans h.hts, (g _ (by simp [htArgs])).trans h.hcl,
    (g _ (by simp [htArgs])).trans h.vm, (g _ (by simp [htArgs])).trans h.mv⟩

theorem HT.set {le : temp_env} {n st : Nat} (h : HT le L n st) {x : ident} (v : val)
    (hx : x ∉ htArgs) : HT (PTree.set x v le) L n st :=
  h.frame (ws := [x]) (fun y hy => temps_gso _ _ (fun e => hy (by simp [e]))) (by simpa using hx)

/-- `refine_sg_trivhits`'s temporaries that the loop only reads. -/
structure TT (le : temp_env) (L : Loc) (n st1 st2 : Nat) : Prop where
  lab : PTree.get id.lab le = some (.Vptr L.bl L.lofs)
  n : PTree.get id.n le = some (.Vint (ir n))
  v : PTree.get id.v le = some (.Vptr L.bv L.vo)
  d : PTree.get id.d le = some (.Vptr L.bd L.dofs)
  e : PTree.get id.e le = some (.Vptr L.be L.eo)
  cst : PTree.get id.«cst» le = some (.Vptr L.b1 Ptrofs.zero)
  hcl : PTree.get id.«hcl» le = some (.Vptr L.b4 Ptrofs.zero)
  vm1 : PTree.get id.«vm1» le = some (.Vptr L.mb1 Ptrofs.zero)
  mv1 : PTree.get id.«mv1» le = some (.Vint (ir st1))
  vm2 : PTree.get id.«vm2» le = some (.Vptr L.mb2 Ptrofs.zero)
  mv2 : PTree.get id.«mv2» le = some (.Vint (ir st2))

/-- The temporaries `TT` reads. -/
def ttArgs : List ident :=
  [id.lab, id.n, id.v, id.d, id.e, id.«cst», id.«hcl», id.«vm1», id.«mv1», id.«vm2», id.«mv2»]

theorem TT.frame {le le' : temp_env} {n st1 st2 : Nat} (h : TT le L n st1 st2) {ws : List ident}
    (ho : ∀ x, x ∉ ws → PTree.get x le' = PTree.get x le) (hws : ∀ x ∈ ws, x ∉ ttArgs) :
    TT le' L n st1 st2 := by
  have g : ∀ x ∈ ttArgs, PTree.get x le' = PTree.get x le := fun x hx =>
    ho x fun hm => hws x hm hx
  exact ⟨(g _ (by simp [ttArgs])).trans h.lab, (g _ (by simp [ttArgs])).trans h.n,
    (g _ (by simp [ttArgs])).trans h.v, (g _ (by simp [ttArgs])).trans h.d,
    (g _ (by simp [ttArgs])).trans h.e, (g _ (by simp [ttArgs])).trans h.cst,
    (g _ (by simp [ttArgs])).trans h.hcl, (g _ (by simp [ttArgs])).trans h.vm1,
    (g _ (by simp [ttArgs])).trans h.mv1, (g _ (by simp [ttArgs])).trans h.vm2,
    (g _ (by simp [ttArgs])).trans h.mv2⟩

theorem TT.set {le : temp_env} {n st1 st2 : Nat} (h : TT le L n st1 st2) {x : ident} (v : val)
    (hx : x ∉ ttArgs) : TT (PTree.set x v le) L n st1 st2 :=
  h.frame (ws := [x]) (fun y hy => temps_gso _ _ (fun e => hy (by simp [e]))) (by simpa using hx)

/-! ## Reads and stores through a pointer temporary -/

section
variable {le : temp_env} {m : mem} {f : function} {Q : Post}

theorem eval_ptmp {p : ident} {ty : Cfrontend.Ctypes.type} {w : val} (h : PTree.get p le = some w) :
    Exec.evalExpr sge empty_env le m (.Etempvar p ty) = some w := h

/-- `lab[a]` from the temporary `lab`. -/
theorem eval_labP (hok : Ok n L) (hm : Mem m L G t S) (hl : PTree.get id.lab le = some (.Vptr L.bl L.lofs))
    {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint) (hc : c < n) :
    Exec.evalExpr sge empty_env le m (ix id.lab a) = some (.Vint (ir t.lab[c]!)) :=
  eval_idx (pe := .Etempvar id.lab (tptr tint)) hm.lab (by have := hok.nlt; omega) hl rfl rfl rfl a c hc ha hty

/-- `ptn[a]` from the temporary `ptn`. -/
theorem eval_ptnP (hok : Ok n L) (hm : Mem m L G t S) (hp : PTree.get id.ptn le = some (.Vptr L.bp L.pofs))
    {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint) (hc : c < n) :
    Exec.evalExpr sge empty_env le m (ix id.ptn a) = some (.Vint (ir t.ptn[c]!)) :=
  eval_idx (pe := .Etempvar id.ptn (tptr tint)) hm.ptn (by have := hok.nlt; omega) hp rfl rfl rfl a c hc ha hty

/-- `cst[a]`, `CELLSTART` through `cst`. -/
theorem eval_cst (hm : Mem m L G t S) (hp : PTree.get id.«cst» le = some (.Vptr L.b1 Ptrofs.zero))
    {a : expr} {c : Nat} (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c)))
    (hty : typeof a = tint) (hc : c < L.c1) :
    Exec.evalExpr sge empty_env le m (ix id.«cst» a) = some (S.w1 c) :=
  eval_idx hm.w1 hm.d1.capLt (eval_ptmp hp) rfl rfl rfl a c hc ha hty

/-- `hts[a]`, `HITS` through `hts`. -/
theorem eval_hts (hok : Ok n L) (hm : Mem m L G t S)
    (hp : PTree.get id.«hts» le = some (.Vptr L.b3 Ptrofs.zero))
    {a : expr} {c : Nat} (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c)))
    (hty : typeof a = tint) (hc : c < n) :
    Exec.evalExpr sge empty_env le m (ix id.«hts» a) = some (.Vint (ir S.w3[c]!)) :=
  eval_idx hm.w3 (by have := hok.nlt; omega) (eval_ptmp hp) rfl rfl rfl a c hc ha hty

/-- `hts[a] = x`. -/
theorem wp_storeHts (hok : Ok n L) (hm : Mem m L G t S) (hsize : S.w3.size = n)
    (hp : PTree.get id.«hts» le = some (.Vptr L.b3 Ptrofs.zero)) {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < n) {rhs : expr} {x : Nat}
    (hrhs : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', Mem m' L G t { S with w3 := S.w3.set! c x } → Frame L m m' →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix id.«hts» a) rhs) Q empty_env le m := by
  obtain ⟨T, hT, htl⟩ := hm.hi
  refine wp_idx_store_far hm.w3 (by have := hok.nlt; omega) htl (Int.le_refl _) (eval_ptmp hp) rfl rfl rfl
    a c hc ha hty rhs tint hrty _ (.Vint (ir x)) hrhs rfl rfl ?_
  intro m' harr htl' hu hk hg
  refine hQ m' (hm.setW3 hok hu hk _ ?_ ⟨T, hT, htl'⟩)
    (Frame.ofOne hu hk hg (by simp [Loc.writes, Loc.wblocks]))
  rw [ints_set (by omega) x]; exact harr

/-- `hcl[a] = x`, `HITCELL` through `hcl`. -/
theorem wp_storeHcl (hok : Ok n L) (hm : Mem m L G t S)
    (hp : PTree.get id.«hcl» le = some (.Vptr L.b4 Ptrofs.zero)) {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < L.c4) {rhs : expr} {x : Nat}
    (hrhs : Exec.evalExpr sge empty_env le m rhs = some (.Vint (ir x))) (hrty : typeof rhs = tint)
    (hQ : ∀ m', Mem m' L G t { S with w4 := upd S.w4 c (.Vint (ir x)) } → Frame L m m' →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (ix id.«hcl» a) rhs) Q empty_env le m := by
  refine wp_idx_store hm.w4 hm.d4.capLt (eval_ptmp hp) rfl rfl rfl a c hc ha hty rhs tint hrty
    _ (.Vint (ir x)) hrhs rfl rfl ?_
  intro m' harr hu hk hg
  exact hQ m' (hm.setW4 hok hu hk _ harr) (Frame.ofOne hu hk hg (by simp [Loc.writes, Loc.wblocks]))

/-- `vm[a]` for `vm` holding the first mark array. -/
theorem eval_vm1 (hm : Mem m L G t S) {p : ident}
    (hp : PTree.get p le = some (.Vptr L.mb1 Ptrofs.zero)) {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < L.mc1) :
    Exec.evalExpr sge empty_env le m (sx p a) = some (.Vint (ir (S.mk1 c))) :=
  eval_idx hm.k1.arr hm.k1.dyn.capLt (eval_ptmp hp) rfl rfl rfl a c hc ha hty

/-- `vm[a] = mv`: `MARK1(a)` through the temporaries. -/
theorem wp_storeVm1 (hok : Ok n L) (hm : Mem m L G t S) {p q : ident}
    (hp : PTree.get p le = some (.Vptr L.mb1 Ptrofs.zero)) (hq : PTree.get q le = some (.Vint (ir S.st1)))
    {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < L.mc1)
    (hQ : ∀ m', Mem m' L G t { S with mk1 := Trivial.setMark S.mk1 c S.st1 } → Frame L m m' →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (sx p a) (.Etempvar q tshort)) Q empty_env le m := by
  have hM := hm.k1
  have hse := Search.sign_ext16_ir (a := (S.st1 : Int)) (by omega) (by have := hM.val32; omega)
  refine wp_idx_store (chunk := .Mint16signed) (bo := L.mb1) (ofs := Ptrofs.zero) hM.arr hM.dyn.capLt
    (eval_ptmp hp) rfl rfl rfl a c hc ha hty _ tshort rfl
    (.Vint (ir S.st1)) (.Vint (ir S.st1)) (eval_ptmp hq) (by rw [Search.cast_ss, hse])
    (by exact congrArg val.Vint hse) ?_
  intro m' harr hu hk hg
  refine hQ m' (hm.setMk1 hok hu hk _ (harr.congr fun i _ => ?_) (fun q hq => ?_) (Trivial.mc1_pos hok))
    (Frame.ofOne hu hk hg (by simp [Loc.writes, Loc.wblocks]))
  · simp only [upd, markVals, Trivial.setMark]; split <;> rfl
  · simp only [Trivial.setMark]
    split
    · have := hM.val1; exact ⟨by omega, Int.le_refl _⟩
    · exact hM.bounds q hq

/-- `vm2[a] = mv2`: `MARK2(a)` through the temporaries. -/
theorem wp_storeVm2 (hok : Ok n L) (hm : Mem m L G t S) {p q : ident}
    (hp : PTree.get p le = some (.Vptr L.mb2 Ptrofs.zero)) (hq : PTree.get q le = some (.Vint (ir S.st2)))
    {a : expr} {c : Nat}
    (ha : Exec.evalExpr sge empty_env le m a = some (.Vint (ir c))) (hty : typeof a = tint)
    (hc : c < L.mc2)
    (hQ : ∀ m', Mem m' L G t { S with mk2 := Trivial.setMark S.mk2 c S.st2 } → Frame L m m' →
      Q.normal E0 empty_env le m') :
    Wp xi sge f (.Sassign (sx p a) (.Etempvar q tshort)) Q empty_env le m := by
  have hM := hm.k2
  have hse := Search.sign_ext16_ir (a := (S.st2 : Int)) (by omega) (by have := hM.val32; omega)
  refine wp_idx_store (chunk := .Mint16signed) (bo := L.mb2) (ofs := Ptrofs.zero) hM.arr hM.dyn.capLt
    (eval_ptmp hp) rfl rfl rfl a c hc ha hty _ tshort rfl
    (.Vint (ir S.st2)) (.Vint (ir S.st2)) (eval_ptmp hq) (by rw [Search.cast_ss, hse])
    (by exact congrArg val.Vint hse) ?_
  intro m' harr hu hk hg
  refine hQ m' (hm.setMk2 hok hu hk _ (harr.congr fun i _ => ?_) (fun q hq => ?_) (Trivial.mc2_pos hok))
    (Frame.ofOne hu hk hg (by simp [Loc.writes, Loc.wblocks]))
  · simp only [upd, markVals, Trivial.setMark]; split <;> rfl
  · simp only [Trivial.setMark]
    split
    · have := hM.val1; exact ⟨by omega, Int.le_refl _⟩
    · exact hM.bounds q hq

/-- `*ep` at the address of `e[i]`. -/
theorem eval_ep (hm : Mem m L G t S) (hp : PTree.get id.«ep» le = some (.Vptr L.be (epOf L i)))
    (hi : i < G.neighbors.size) :
    Exec.evalExpr sge empty_env le m (.Ederef (pi id.«ep») tint) =
      some (.Vint (ir ((Graph.ofGraph G).neighbor i))) := by
  have harr := hm.graph.earr
  simp only [Exec.evalExpr, hp, Exec.derefLoc, Cfrontend.Ctypes.access_mode]
  rw [load_array harr hi (ep_unsigned L (by
    have hf := harr.fits
    have : (4 : Int) * i ≤ 4 * G.neighbors.size := by omega
    have hc4 : csize .Mint32 = 4 := by decide
    rw [hc4] at hf
    omega))]
  rfl

/-- `ep = e + v[x]`, for `v[x]` holding the row offset `off`. -/
theorem eval_setEp (he : PTree.get id.e le = some (.Vptr L.be L.eo)) {x : expr} {off : Nat}
    (hv : Exec.evalExpr sge empty_env le m (.Ederef (.Ebinop .Oadd (pv id.v) x (tptr tulong)) tulong) =
      some (.Vlong (lr off))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (pi id.e)
      (.Ederef (.Ebinop .Oadd (pv id.v) x (tptr tulong)) tulong) (tptr tint)) =
      some (.Vptr L.be (epOf L off)) := by
  rw [Exec.evalExpr, eval_ptmp he, hv]
  simp only [typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, hs]
  rw [BitVec.ofInt_mul]

/-- `ep + 1`. -/
theorem eval_epInc (hp : PTree.get id.«ep» le = some (.Vptr L.be (epOf L i))) :
    Exec.evalExpr sge empty_env le m (.Ebinop .Oadd (pi id.«ep») (ci 1 tint) (tptr tint)) =
      some (.Vptr L.be (epOf L (i + 1))) := by
  rw [Exec.evalExpr, eval_ptmp hp]
  simp only [Exec.evalExpr, typeof, cop]
  congr 2
  apply bvp_inj.1
  have hs : intOfZ (Cfrontend.Ctypes.sizeof sge.genv_cenv tint) = 4 := by decide
  simp only [epOf, bvp_add, bvp_mul, bvp_repr, bvp_of_ints, intOfZ_zOfInt, hs,
    toInt_ir (a := 1) ⟨by decide, by decide⟩]
  rw [show (4 * ((i + 1 : Nat) : Int)) = 4 * (i : Int) + 4 * 1 by push_cast; omega,
    BitVec.ofInt_add, BitVec.ofInt_mul 4 1, BitVec.add_assoc]

/-- `mv = vmark1_val`. -/
theorem eval_mvInit (hm : Mem m L G t S) :
    Exec.evalExpr sge empty_env le m (.Ecast (.Evar id.«nausparse:vmark1_val» tshort) tshort) =
      some (.Vint (ir S.st1)) := by
  rw [Exec.evalExpr, Trivial.eval_val1 hm]
  simp only [typeof, Search.cast_ss]
  rw [Search.sign_ext16_ir (by omega) (by have := hm.k1.val32; omega)]

/-- `mv2 = vmark2_val`. -/
theorem eval_mv2Init (hm : Mem m L G t S) :
    Exec.evalExpr sge empty_env le m (.Ecast (.Evar id.«nausparse:vmark2_val» tshort) tshort) =
      some (.Vint (ir S.st2)) := by
  rw [Exec.evalExpr, Trivial.eval_val2 hm]
  simp only [typeof, Search.cast_ss]
  rw [Search.sign_ext16_ir (by omega) (by have := hm.k2.val32; omega)]

end

end NautyVerified.Proofs.Sparse.Refine.Callee
