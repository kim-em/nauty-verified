import NautyVerified.Proofs.RefineCells.Temps

/-!
# The members' counts

`wp_members`: `for (i = cell1; i <= cell2; ++i)` computes each member's count
(`set1 = workset + wlo; set2 = GRAPHROW(g, lab[i], m) + wlo`, the SWAR `popLoop`
over `wn` words), stores it in `count[i]` and keeps `bmin`/`bmax`: the model's
`members`.
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.RefineCells (Par St Scan bit mash)

theorem mem_lr_mul (a b : Nat) : Lib.Integers.Int64.mul (lr a) (lr b) = lr (a * b) := by
  apply bv64_inj.1
  simp only [bv64_mul, bv64_repr, intOfZ_zOfInt, ← BitVec.ofInt_mul]

/-- As `Graph.mul_lr`. -/
theorem mem_mul_lr {a b : Nat} (ha : a < 2147483648) :
    Lib.Integers.Int64.mul (Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir a))) (lr b) =
      lr (a * b) := by
  have := cast_int_long_ir (a := a) ⟨by omega, by omega⟩
  rw [show Cfrontend.Cop.cast_int_long .Signed (ir a) =
    Lib.Integers.Int64.repr (Lib.Integers.Int.signed (ir a)) from rfl] at this
  rw [this, mem_lr_mul]

/-- As `Graph.add_ptrTo_long`. -/
theorem mem_add_ptrTo_long (ce : Cfrontend.Ctypes.composite_env) (ofs : ptrofs) (k : Nat) :
    Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ce tulong))
      (Ptrofs.of_int64 (lr k))) = ptrTo (intOfZ (Ptrofs.unsigned ofs)) 8 k := by
  apply bvp_inj.1
  have h8 : intOfZ (Cfrontend.Ctypes.sizeof ce tulong) = 8 := rfl
  rw [bvp_add, bvp_mul, bvp_repr, bvp_of_int64, bv64_repr, intOfZ_zOfInt, bvp_repr, intOfZ_zOfInt,
    h8, bvp_eq_ofInt ofs, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]

/-- `p + 1` for an `unsigned long *` at element `j` (as `Refine.add_ptr8`). -/
theorem mem_add_ptr8_one (ce : Cfrontend.Ctypes.composite_env) (base : Int) (j : Nat) :
    Ptrofs.add (ptrTo base 8 j) (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ce tulong))
      (Ptrofs.of_ints (ir 1))) = ptrTo base 8 (j + 1) := by
  have h := add_ptrTo_ptrTo base (Cfrontend.Ctypes.sizeof ce tulong) j 1 (by decide)
  rw [show intOfZ (Cfrontend.Ctypes.sizeof ce tulong) = 8 from rfl] at h
  exact h

variable {xi : ExternalCalls}

/-- The temporaries the members loop sets. -/
abbrev membersIds : List ident :=
  [dense.id.«i», dense.id.«bmin», dense.id.«bmax», dense.id.«set1», dense.id.«set2»,
   dense.id.«cnt», dense.id.«c1», dense.id.«x», dense.id.«nv_t», idOf 703, idOf 704, idOf 705]

/-- The temporaries the word loop sets. -/
abbrev memPopIds : List ident :=
  [dense.id.«c1», idOf 703, idOf 704, idOf 705, dense.id.«x», dense.id.«nv_t», dense.id.«set1»,
   dense.id.«set2», dense.id.«cnt»]

/-- The common-bit count of the first `j` words. -/
def memPops (wa wb : Nat → BitVec 64) (j : Nat) : Nat :=
  ((List.range j).map fun k => (wa k &&& wb k).cpop.toNat).sum

theorem memPops_succ (wa wb : Nat → BitVec 64) (j : Nat) :
    memPops wa wb (j + 1) = memPops wa wb j + (wa j &&& wb j).cpop.toNat := by
  simp [memPops, List.range_succ]

theorem memPops_le (wa wb : Nat → BitVec 64) : ∀ j, memPops wa wb j ≤ 64 * j
  | 0 => by simp [memPops]
  | j + 1 => by
    rw [memPops_succ]
    have := memPops_le wa wb j
    have := BitVec.toNat_cpop_le (wa j &&& wb j)
    omega

/-! ## The SWAR stages -/

def memP1 (y : BitVec 64) : BitVec 64 := y - ((y >>> 1) &&& 0x5555555555555555)
def memP2 (y : BitVec 64) : BitVec 64 := (y &&& 0x3333333333333333) + ((y >>> 2) &&& 0x3333333333333333)
def memP3 (y : BitVec 64) : BitVec 64 := (y + (y >>> 4)) &&& 0x0f0f0f0f0f0f0f0f

theorem memP_swar (y : BitVec 64) : (memP3 (memP2 (memP1 y)) * 0x0101010101010101) >>> 56 = swar y := rfl

theorem mem_eval_p1 {e : env} {le : temp_env} {m : mem} {y : BitVec 64}
    (hx : PTree.get dense.id.«x» le = some (.Vlong (w2l y))) :
    Exec.evalExpr ge e le m (.Ebinop .Osub
                (.Etempvar dense.id.«x» tulong)
                (.Ebinop .Oand
                  (.Ebinop .Oshr (.Etempvar dense.id.«x» tulong) (ci 1 tint) tulong)
                  (cl 6148914691236517205 tulong)
                  tulong)
                tulong) = some (.Vlong (w2l (memP1 y))) := by
  have h1 : Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 1)) Lib.Integers.Int64.iwordsize' = true := rfl
  simp only [Exec.evalExpr, hx, typeof, cop, h1, ite_true, sub_ll']
  congr 2
  apply bv64_inj.1
  rw [bv64_w2l, bv64_sub, bv64_and, bv64_shru, bv64_w2l]
  rfl

theorem mem_eval_p2 {e : env} {le : temp_env} {m : mem} {y : BitVec 64}
    (hx : PTree.get dense.id.«nv_t» le = some (.Vlong (w2l y))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd
              (.Ebinop .Oand (.Etempvar dense.id.«nv_t» tulong) (cl 3689348814741910323 tulong) tulong)
              (.Ebinop .Oand
                (.Ebinop .Oshr (.Etempvar dense.id.«nv_t» tulong) (ci 2 tint) tulong)
                (cl 3689348814741910323 tulong)
                tulong)
              tulong) = some (.Vlong (w2l (memP2 y))) := by
  have h1 : Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 2)) Lib.Integers.Int64.iwordsize' = true := rfl
  simp only [Exec.evalExpr, hx, typeof, cop, h1, ite_true]
  congr 2
  apply bv64_inj.1
  rw [bv64_w2l, bv64_add, bv64_and, bv64_and, bv64_shru, bv64_w2l]
  rfl

theorem mem_eval_p3 {e : env} {le : temp_env} {m : mem} {y : BitVec 64}
    (hx : PTree.get dense.id.«nv_t» le = some (.Vlong (w2l y))) :
    Exec.evalExpr ge e le m (.Ebinop .Oand
            (.Ebinop .Oadd
              (.Etempvar dense.id.«nv_t» tulong)
              (.Ebinop .Oshr (.Etempvar dense.id.«nv_t» tulong) (ci 4 tint) tulong)
              tulong)
            (cl 1085102592571150095 tulong)
            tulong) = some (.Vlong (w2l (memP3 y))) := by
  have h1 : Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 4)) Lib.Integers.Int64.iwordsize' = true := rfl
  simp only [Exec.evalExpr, hx, typeof, cop, h1, ite_true]
  congr 2
  apply bv64_inj.1
  rw [bv64_w2l, bv64_and, bv64_add, bv64_shru, bv64_w2l]
  rfl

theorem mem_eval_cnt {e : env} {le : temp_env} {m : mem} {y : BitVec 64} {c : Int}
    (hx : PTree.get dense.id.«nv_t» le = some (.Vlong (w2l y)))
    (hc : PTree.get dense.id.«cnt» le = some (.Vint (ir c))) :
    Exec.evalExpr ge e le m (.Ebinop .Oadd
          (tv dense.id.«cnt»)
          (.Ecast
            (.Ebinop .Oshr
              (.Ebinop .Omul (.Etempvar dense.id.«nv_t» tulong) (cl 72340172838076673 tulong) tulong)
              (ci 56 tint)
              tulong)
            tint)
          tint) = some (.Vint (ir (c + (((y * 0x0101010101010101) >>> 56).toNat : Int)))) := by
  have h1 : Lib.Integers.Int.ltu (Lib.Integers.Int.repr (zOfInt 56)) Lib.Integers.Int64.iwordsize' = true := rfl
  simp only [Exec.evalExpr, hx, hc, typeof, cop, h1, ite_true]
  rw [← ir_add]
  congr 3
  rw [← zOfInt_intOfZ (Int64.unsigned _), intOfZ_Int64_unsigned, bv64_shru, bv64_mul, bv64_w2l]
  rfl

theorem mem_w2l_and (a b : BitVec 64) : Int64.and (w2l a) (w2l b) = w2l (a &&& b) :=
  bv64_inj.1 (by rw [bv64_and, bv64_w2l, bv64_w2l, bv64_w2l])

/-- The structural steps: sequences and skips. -/
macro "mem_struct" : tactic => `(tactic| repeat (first
  | (apply wp_seq; try simp only [seqPost, Post.after])
  | (apply wp_skip; try simp only [seqPost, Post.after, E0_append, append_E0])))

theorem mem_popLoop {f : function} {Q : Post} {le : temp_env} {m : mem}
    {bA bB : block} {baseA baseB : Int} {oA oB : Nat} {wa wb : Nat → BitVec 64} {M k : Nat}
    (ha : ∀ j < M, Mem.loadv .Mint64 m (.Vptr bA (ptrTo baseA 8 (oA + j))) = some (.Vlong (w2l (wa j))))
    (hb : ∀ j < M, Mem.loadv .Mint64 m (.Vptr bB (ptrTo baseB 8 (oB + j))) = some (.Vlong (w2l (wb j))))
    (hs1 : PTree.get dense.id.«set1» le = some (.Vptr bA (ptrTo baseA 8 oA)))
    (hs2 : PTree.get dense.id.«set2» le = some (.Vptr bB (ptrTo baseB 8 oB)))
    (hc1 : PTree.get dense.id.«c1» le = some (.Vint (ir M)))
    (hc : PTree.get dense.id.«cnt» le = some (.Vint (ir k)))
    (hk : k + 64 * M < 2147483648)
    (hQ : ∀ le', PTree.get dense.id.«cnt» le' = some (.Vint (ir (k + memPops wa wb M : Nat))) →
      Frame memPopIds le le' → Q.normal E0 empty_env le' m) :
    Wp xi ge f popLoop Q empty_env le m := by
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ m' = m ∧ ∃ j, j ≤ M ∧ v = M - j ∧
      PTree.get dense.id.«c1» le' = some (.Vint (ir ((M - j : Nat) : Int))) ∧
      PTree.get dense.id.«set1» le' = some (.Vptr bA (ptrTo baseA 8 (oA + j))) ∧
      PTree.get dense.id.«set2» le' = some (.Vptr bB (ptrTo baseB 8 (oB + j))) ∧
      PTree.get dense.id.«cnt» le' = some (.Vint (ir ((k + memPops wa wb j : Nat) : Int))) ∧
      Frame memPopIds le le'
  refine wp_loop (I := I) (J := fun v t e' le' m' => ∃ v', v' < v ∧ I v' t e' le' m') ?_ ?_
    (n := M) ⟨rfl, rfl, rfl, 0, Nat.zero_le _, by simp, by simpa using hc1, by simpa using hs1,
      by simpa using hs2, by simpa [memPops] using hc, Frame.refl _ _⟩
  · rintro v t e' le' m' ⟨rfl, rfl, rfl, j, hj, rfl, hc1, hp1, hp2, hcn, ho⟩
    have hpj := memPops_le wa wb j
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, hc1, typeof, cop, ir_sub]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_if_eval
    simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss, typeof, cop]
    rw [ir_lt (a := ((M - j : Nat) : Int) - 1) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hjM : j = M
    · subst hjM
      rw [ite_eq_right (by simp)]
      apply wp_break
      apply hQ
      · simp (disch := decide) only [temps_gso]; simpa using hcn
      · exact (ho.set' (by simp) _).set' (by simp) _
    · rw [ite_eq_left (by simp; omega)]
      apply wp_skip
      have hjM' : j < M := by omega
      have hl1 := ha j hjM'
      have hl2 := hb j hjM'
      have hc1' : ((M - j : Nat) : Int) - 1 = ((M - (j + 1) : Nat) : Int) := by omega
      mem_struct
      apply wp_set_eval
      simp (disch := decide) only [Exec.evalExpr, temps_gso, hp1]
      mem_struct
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop, mem_add_ptr8_one]
      mem_struct
      apply wp_set_eval
      simp (disch := decide) only [Exec.evalExpr, temps_gso, hp2]
      mem_struct
      apply wp_set_eval
      simp only [Exec.evalExpr, temps_gss, typeof, cop, mem_add_ptr8_one]
      mem_struct
      apply wp_set_eval
      simp (disch := decide) only [Exec.evalExpr, temps_gss, temps_gso, typeof, cop, Exec.derefLoc,
        Cfrontend.Ctypes.access_mode, hl1, hl2, mem_w2l_and]
      mem_struct
      apply wp_set_eval
      rw [mem_eval_p1 (temps_gss _ _ _)]
      mem_struct
      apply wp_set_eval
      rw [mem_eval_p2 (temps_gss _ _ _)]
      mem_struct
      apply wp_set_eval
      rw [mem_eval_p3 (temps_gss _ _ _)]
      mem_struct
      apply wp_set_eval
      rw [mem_eval_cnt (temps_gss _ _ _) (by simp (disch := decide) only [temps_gso]; exact hcn)]
      simp only [E0_append]
      refine ⟨M - (j + 1), by omega, rfl, rfl, rfl, j + 1, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := decide) only [temps_gso, temps_gss, hc1']
      · simp (disch := decide) only [temps_gso, temps_gss, Nat.add_assoc]
      · simp (disch := decide) only [temps_gso, temps_gss, Nat.add_assoc]
      · rw [temps_gss, memP_swar, swar_cpop, memPops_succ]
        push_cast; rw [Int.add_assoc]
      · repeat (first | exact ho | refine Frame.set' ?_ (by decide) _)
  · rintro v t e' le' m' hJ
    apply wp_skip
    simpa using hJ

theorem mem_RO_loadv {m : mem} {b : block} {bs : Int} {w : Nat → BitVec 64} {K : Nat}
    (h : RO m b bs w K) {k : Nat} (hk : k < K) :
    Mem.loadv .Mint64 m (.Vptr b (ptrTo bs 8 k)) = some (.Vlong (w2l (w k))) := by
  show Mem.load _ _ _ _ = _
  have hf := h.fits
  have h0 := h.base_nonneg
  have h8 : csize .Mint64 = 8 := rfl
  have hu := unsigned_ptrTo (base := bs) (sz := 8) (k := k) (by omega) (by omega)
  rw [show Ptrofs.unsigned (ptrTo bs 8 k) = elemOfs .Mint64 bs k by
    unfold elemOfs; rw [h8, ← hu, zOfInt_intOfZ]]
  exact h.load k hk

theorem mem_add_ptr8 (ce : Cfrontend.Ctypes.composite_env) (bs : Int) (k j : Nat)
    (hj : (j : Int) < 2147483648) :
    Ptrofs.add (ptrTo bs 8 k) (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ce tulong))
      (Ptrofs.of_ints (ir j))) = ptrTo bs 8 (k + j) := by
  have h := add_ptrTo_ptrTo bs (Cfrontend.Ctypes.sizeof ce tulong) k j hj
  rw [show intOfZ (Cfrontend.Ctypes.sizeof ce tulong) = 8 from rfl] at h
  exact h

theorem mem_rowCount (P : Par) (v : Nat) :
    RefineCells.rowCount P v = memPops (fun k => P.ws (P.wlo + k)) (fun k => P.g (v * P.m + P.wlo + k)) P.wn :=
  rfl

/-- One member: its count, stored, and the running minimum and maximum. -/
theorem mem_member {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    {i : Nat} (hi : i < C.P.n) (hli : 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {bmin bmax : Nat} (hbn : bmin < 2147483648) (hbx : bmax < 2147483648)
    (hI : PTree.get dense.id.«i» le = some (.Vint (ir i)))
    (hbmin : PTree.get dense.id.«bmin» le = some (.Vint (ir bmin)))
    (hbmax : PTree.get dense.id.«bmax» le = some (.Vint (ir bmax)))
    (hQ : ∀ le' m', Frame membersIds le le' →
      PTree.get dense.id.«i» le' = some (.Vint (ir i)) →
      PTree.get dense.id.«bmin» le' = some (.Vint (ir
        (min bmin (RefineCells.rowCount C.P (s.lab i).toNat) : Nat))) →
      PTree.get dense.id.«bmax» le' = some (.Vint (ir
        (max bmax (RefineCells.rowCount C.P (s.lab i).toNat) : Nat))) →
      MemOk C m' { s with count := RefineCells.upd s.count i (RefineCells.rowCount C.P (s.lab i).toNat) } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f member Q empty_env le m := by
  have hm31 := hD.m_lt
  have hnm := hD.n_le
  have hwin := hD.window
  have hn31 : C.P.n < 2147483648 := by omega
  obtain ⟨v, hv⟩ : ∃ v : Nat, s.lab i = v := ⟨(s.lab i).toNat, by omega⟩
  have hvn : v < C.P.n := by omega
  have hvt : (s.lab i).toNat = v := by omega
  rw [hvt] at hQ
  mem_struct
  apply wp_set_eval
  simp (disch := decide) only [Exec.evalExpr, hF.ws, hF.wlo, typeof, cop]
  rw [add_ptrTo _ _ _ (by omega), show intOfZ (Cfrontend.Ctypes.sizeof ge.genv_cenv tulong) = 8 from rfl]
  mem_struct
  apply wp_set_eval
  let le1 := PTree.set dense.id.«set1» (.Vptr C.bws (ptrTo (base C.ows) 8 C.P.wlo)) le
  have hle := eval_ix (e := empty_env) (le := le1) (m := m) hM.lab hn31
    (p := dense.id.«lab») (by simp (disch := decide) only [le1, temps_gso]; exact hF.lab)
    (a := tv dense.id.«i») hi (by simp (disch := decide) only [Exec.evalExpr, le1, temps_gso]; exact hI) rfl
  have e3 : Exec.evalExpr ge empty_env le1 m
      (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) = some (.Vlong (lr (v : Int))) := by
    rw [Exec.evalExpr, hle]
    simp only [I32, typeof, cop, hv, cast_int_long_ir (a := (v : Int)) ⟨by omega, by omega⟩]
  have einner : Exec.evalExpr ge empty_env le1 m
      (.Ebinop .Oadd (.Ecast (pv dense.id.«g») (tptr tulong))
        (.Ebinop .Omul (tv dense.id.«m») (.Ecast (ix dense.id.«lab» (tv dense.id.«i»)) tulong) tulong)
        (tptr tulong)) =
      some (.Vptr C.bg (ptrTo (base C.og) 8 (C.P.m * v))) := by
    rw [Exec.evalExpr, show Exec.evalExpr ge empty_env le1 m (.Ecast (pv dense.id.«g») (tptr tulong)) =
      some (.Vptr C.bg C.og) by
        simp (disch := decide) only [Exec.evalExpr, le1, temps_gso, hF.g, typeof, cop],
      Exec.evalExpr, show Exec.evalExpr ge empty_env le1 m (tv dense.id.«m») = some (.Vint (ir C.P.m)) from by
        simp (disch := decide) only [Exec.evalExpr, le1, temps_gso, hF.m], e3]
    simp only [typeof, cop, mem_mul_lr (show C.P.m < 2147483648 by omega)]
    rw [show ((C.P.m : Int) * (v : Int)) = ((C.P.m * v : Nat) : Int) by push_cast; rfl,
      mem_add_ptrTo_long]
  rw [Exec.evalExpr, einner, show Exec.evalExpr ge empty_env le1 m (tv dense.id.«wlo») =
      some (.Vint (ir C.P.wlo)) from by simp (disch := decide) only [Exec.evalExpr, le1, temps_gso, hF.wlo]]
  simp only [typeof, cop]
  rw [mem_add_ptr8 _ _ _ _ (by omega)]
  mem_struct
  apply wp_set_eval
  simp only [Exec.evalExpr]
  mem_struct
  apply wp_set_eval
  simp (disch := decide) only [Exec.evalExpr, temps_gso, hF.wn]
  have hmv : C.P.m * v + C.P.m ≤ C.P.m * C.P.n := by
    have := Nat.mul_le_mul_left C.P.m (show v + 1 ≤ C.P.n by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have hwn64 : 64 * C.P.wn < 2147483648 := by omega
  refine mem_popLoop (bA := C.bws) (baseA := base C.ows) (oA := C.P.wlo)
    (wa := fun k => C.P.ws (C.P.wlo + k)) (bB := C.bg) (baseB := base C.og) (oB := C.P.m * v + C.P.wlo)
    (wb := fun k => C.P.g (v * C.P.m + C.P.wlo + k)) (M := C.P.wn) (k := 0)
    (fun j hj => mem_RO_loadv hM.ws (by omega)) (fun j hj => ?_) ?_ ?_ ?_ ?_ (by omega) ?_
  · rw [Nat.mul_comm v C.P.m]
    exact mem_RO_loadv hM.g (by omega)
  · simp (disch := decide) only [temps_gso, temps_gss]
  · simp (disch := decide) only [temps_gso, temps_gss]
  · simp (disch := decide) only [temps_gss]
  · simp (disch := decide) only [temps_gso, temps_gss]; rfl
  intro le2 hcnt hfr
  rw [Nat.zero_add, ← mem_rowCount] at hcnt
  dsimp only
  mem_struct
  have hfr2 : Frame memPopIds le le2 := Frame.trans
    (by repeat (first | exact Frame.refl _ _ | refine Frame.set' ?_ (by decide) _)) hfr
  have hF2 : Fix C le2 := hF.frame hfr2
  have hI2 : PTree.get dense.id.«i» le2 = some (.Vint (ir i)) := (hfr2.get (by decide)).trans hI
  have hbn2 : PTree.get dense.id.«bmin» le2 = some (.Vint (ir bmin)) := (hfr2.get (by decide)).trans hbmin
  have hbx2 : PTree.get dense.id.«bmax» le2 = some (.Vint (ir bmax)) := (hfr2.get (by decide)).trans hbmax
  have hc64 := rowCount_le C.P v
  generalize RefineCells.rowCount C.P v = c at hcnt hQ hc64
  refine wp_storeI hM.count hn31 hF2.count (a := tv dense.id.«i») hi hI2 rfl
    (rhs := tv dense.id.«cnt») hcnt rfl (fun m' hst harr => ?_)
  have hM' := hM.setCount hi hst harr
  dsimp only
  mem_struct
  apply wp_if_eval
  simp only [Exec.evalExpr, hcnt, hbn2, typeof, cop]
  rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  have hfr3 : Frame membersIds le le2 := hfr2.mono (by decide)
  by_cases h1 : c < bmin
  · simp only [Int.ofNat_lt.mpr h1, decide_true, ite_true]
    mem_struct
    apply wp_set_eval
    simp only [Exec.evalExpr, hcnt]
    mem_struct
    apply wp_if_eval
    simp (disch := decide) only [Exec.evalExpr, temps_gso, hcnt, hbx2, typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases h2 : bmax < c
    · simp only [Int.ofNat_lt.mpr h2, decide_true, ite_true]
      mem_struct
      apply wp_set_eval
      simp (disch := decide) only [Exec.evalExpr, temps_gso, hcnt]
      mem_struct
      refine hQ _ _ ((hfr3.set' (by decide) _).set' (by decide) _) ?_ ?_ ?_ hM'
      · simp (disch := decide) only [temps_gso]; exact hI2
      · simp (disch := decide) only [temps_gso, temps_gss]
        rw [Nat.min_eq_right (by omega)]
      · simp (disch := decide) only [temps_gss]
        rw [Nat.max_eq_right (by omega)]
    · simp only [show ¬ ((bmax : Int) < c) by omega, decide_false, Bool.false_eq_true, ite_false]
      mem_struct
      refine hQ _ _ (hfr3.set' (by decide) _) ?_ ?_ ?_ hM'
      · simp (disch := decide) only [temps_gso]; exact hI2
      · simp (disch := decide) only [temps_gss]
        rw [Nat.min_eq_right (by omega)]
      · simp (disch := decide) only [temps_gso]
        rw [Nat.max_eq_left (by omega)]; exact hbx2
  · simp only [show ¬ ((c : Int) < bmin) by omega, decide_false, Bool.false_eq_true, ite_false]
    mem_struct
    apply wp_if_eval
    simp only [Exec.evalExpr, hcnt, hbx2, typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases h2 : bmax < c
    · simp only [Int.ofNat_lt.mpr h2, decide_true, ite_true]
      mem_struct
      apply wp_set_eval
      simp only [Exec.evalExpr, hcnt]
      mem_struct
      refine hQ _ _ (hfr3.set' (by decide) _) ?_ ?_ ?_ hM'
      · simp (disch := decide) only [temps_gso]; exact hI2
      · simp (disch := decide) only [temps_gso]
        rw [Nat.min_eq_left (by omega)]; exact hbn2
      · simp (disch := decide) only [temps_gss]
        rw [Nat.max_eq_right (by omega)]
    · simp only [show ¬ ((bmax : Int) < c) by omega, decide_false, Bool.false_eq_true, ite_false]
      mem_struct
      refine hQ _ _ hfr3 hI2 ?_ ?_ hM'
      · rw [Nat.min_eq_left (by omega)]; exact hbn2
      · rw [Nat.max_eq_left (by omega)]; exact hbx2

theorem wp_members {f : function} {Q : Post} {le : temp_env} {m : mem} {C : Ctx} {s : St}
    (hF : Fix C le) (hM : MemOk C m s) (hD : Dims C.P)
    (hlab : ∀ i < C.P.n, 0 ≤ s.lab i ∧ s.lab i < C.P.n)
    {cell1 cell2 : Nat} (h12 : cell1 ≤ cell2) (h2 : cell2 < C.P.n)
    (hc1 : PTree.get dense.id.«cell1» le = some (.Vint (ir cell1)))
    (hc2 : PTree.get dense.id.«cell2» le = some (.Vint (ir cell2)))
    (hbmin : PTree.get dense.id.«bmin» le = some (.Vint (ir ((C.P.n + 1 : Nat) : Int))))
    (hbmax : PTree.get dense.id.«bmax» le = some (.Vint (ir 0)))
    (hQ : ∀ le' m', Frame membersIds le le' →
      PTree.get dense.id.«bmin» le' = some (.Vint (ir
        ((RefineCells.members C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0).2.1 : Int))) →
      PTree.get dense.id.«bmax» le' = some (.Vint (ir
        ((RefineCells.members C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0).2.2 : Int))) →
      MemOk C m' { s with count :=
        (RefineCells.members C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0).1 } →
      Q.normal E0 empty_env le' m') :
    Wp xi ge f (.Ssequence (sk (.Sset dense.id.«i» (tv dense.id.«cell1»))) membersLoop) Q empty_env le m := by
  have hm31 := hD.m_lt
  have hnm := hD.n_le
  have hwin := hD.window
  have hn31 : C.P.n < 2147483648 := by omega
  generalize hR : RefineCells.members C.P s.lab (cell2 + 1 - cell1) cell1 s.count (C.P.n + 1) 0 = R at hQ
  let I := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i cnt bmin bmax, cell1 ≤ i ∧ i ≤ cell2 + 1 ∧ v = cell2 + 1 - i ∧
      PTree.get dense.id.«i» le' = some (.Vint (ir (i : Nat))) ∧
      PTree.get dense.id.«bmin» le' = some (.Vint (ir (bmin : Nat))) ∧
      PTree.get dense.id.«bmax» le' = some (.Vint (ir (bmax : Nat))) ∧
      Frame membersIds le le' ∧ MemOk C m' { s with count := cnt } ∧
      bmin ≤ C.P.n + 1 ∧ bmax ≤ 64 * C.P.m ∧
      RefineCells.members C.P s.lab (cell2 + 1 - i) i cnt bmin bmax = R
  let J := fun (v : Nat) (t : trace) (e' : env) (le' : temp_env) (m' : mem) => t = E0 ∧
    e' = empty_env ∧ ∃ i cnt bmin bmax, cell1 ≤ i ∧ i ≤ cell2 ∧ v = cell2 + 1 - i ∧
      PTree.get dense.id.«i» le' = some (.Vint (ir (i : Nat))) ∧
      PTree.get dense.id.«bmin» le' = some (.Vint (ir (bmin : Nat))) ∧
      PTree.get dense.id.«bmax» le' = some (.Vint (ir (bmax : Nat))) ∧
      Frame membersIds le le' ∧ MemOk C m' { s with count := cnt } ∧
      bmin ≤ C.P.n + 1 ∧ bmax ≤ 64 * C.P.m ∧
      RefineCells.members C.P s.lab (cell2 - i) (i + 1) cnt bmin bmax = R
  mem_struct
  apply wp_set_eval
  simp only [Exec.evalExpr, hc1]
  refine wp_loop (I := I) (J := J) ?_ ?_ (n := cell2 + 1 - cell1)
    ⟨rfl, rfl, cell1, s.count, C.P.n + 1, 0, Nat.le_refl _, by omega, rfl, temps_gss _ _ _,
      by simp (disch := decide) only [temps_gso]; exact hbmin,
      by simp (disch := decide) only [temps_gso]; exact hbmax,
      (Frame.refl _ _).set' (by decide) _, hM, Nat.le_refl _, Nat.zero_le _, hR⟩
  · rintro v t e' le' m' ⟨rfl, rfl, i, cnt, bmin, bmax, h1i, hi2, rfl, hI, hbn, hbx, hfr, hM', hbn', hbx', heq⟩
    have hc2' : PTree.get dense.id.«cell2» le' = some (.Vint (ir cell2)) := (hfr.get (by decide)).trans hc2
    mem_struct
    apply wp_if_eval
    simp only [Exec.evalExpr, hI, hc2', typeof, cop]
    rw [ir_lt ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
    by_cases hle : i ≤ cell2
    · simp only [show ¬ ((cell2 : Int) < i) by omega, decide_false, Bool.not_false, ite_true]
      apply wp_skip
      dsimp only
      have hin : i < C.P.n := by omega
      have hc64 := rowCount_le C.P (s.lab i).toNat
      refine mem_member (s := { s with count := cnt }) (hF.frame hfr) hM' hD hin (hlab i hin)
        (bmin := bmin) (bmax := bmax) (by omega) (by omega) hI hbn hbx ?_
      intro le2 m2 hfr2 hI2 hbn2 hbx2 hM2
      dsimp only
      refine ⟨by simp, rfl, i, RefineCells.upd cnt i (RefineCells.rowCount C.P (s.lab i).toNat),
        min bmin (RefineCells.rowCount C.P (s.lab i).toNat),
        max bmax (RefineCells.rowCount C.P (s.lab i).toNat), h1i, hle, rfl, hI2, hbn2, hbx2,
        hfr.trans hfr2, hM2, by omega, ?_, ?_⟩
      · have := hD.window; omega
      · rw [← heq, show cell2 + 1 - i = (cell2 - i) + 1 by omega]
        rfl
    · obtain rfl : i = cell2 + 1 := by omega
      simp only [show ((cell2 : Int) < (cell2 + 1 : Nat)) by omega, decide_true, Bool.not_true,
        Bool.false_eq_true, ite_false]
      apply wp_break
      rw [Nat.sub_self] at heq
      simp only [RefineCells.members] at heq
      subst heq
      exact hQ le' m' hfr hbn hbx hM' 
  · rintro v t e' le' m' ⟨rfl, rfl, i, cnt, bmin, bmax, h1i, hi2, rfl, hI, hbn, hbx, hfr, hM', hbn', hbx', heq⟩
    mem_struct
    apply wp_set_eval
    simp only [Exec.evalExpr, hI, typeof, cop, ir_add]
    refine ⟨cell2 + 1 - (i + 1), by omega, ?_⟩
    refine ⟨by simp, rfl, i + 1, cnt, bmin, bmax, by omega, by omega, rfl, by simp, ?_, ?_,
      hfr.set' (by decide) _, hM', hbn', hbx', ?_⟩
    · simp (disch := decide) only [temps_gso]; exact hbn
    · simp (disch := decide) only [temps_gso]; exact hbx
    · rw [show cell2 + 1 - (i + 1) = cell2 - i by omega]; exact heq

end NautyVerified.Proofs.RefineCells
