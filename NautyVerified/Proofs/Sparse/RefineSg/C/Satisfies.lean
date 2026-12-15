import NautyVerified.Proofs.Sparse.RefineSg.C.Main

/-!
# `refine_sg_pure` satisfies its specification

`refineSgPure_body`: from the entry state of `pre_entry`'s `Start`, the body loads the
struct's fields, runs `CELLSTART` if `init` is set (`wp_init`) and the main loop
(`wp_main`), mashes `numcells` into `longcode`, stores `numcells`, `mv1`, `mv2` back and
returns `longcode`, certifying the call.

`refineSgPure_satisfies`: the function satisfies `RefineSg.funSpecB`, `funSpec` with the
written regions holding plain bytes on entry (as `RefineCells.refineCells_satisfies`).
-/

namespace NautyVerified.Proofs.RefineSg

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source
open NautyVerified.Hybrid.Footprint
open NautyVerified.Sparse.RefineSg (Par St)
open NautyVerified.Proofs.RefineCells (fofs fofs_unsigned toMem Frame)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The struct type of `a`. -/
abbrev sTy : type := .Tstruct sparse.id.«nv_sg» noattr

/-! ## Field offsets -/

kernel_rfl lf_lab : ∀ b, Exec.lvalOfField sge sTy sparse.id.«lab» (.Vptr b Ptrofs.zero) =
  some (b, fofs 0, .Full)
kernel_rfl lf_ptn : ∀ b, Exec.lvalOfField sge sTy sparse.id.«ptn» (.Vptr b Ptrofs.zero) =
  some (b, fofs 8, .Full)
kernel_rfl lf_active : ∀ b, Exec.lvalOfField sge sTy sparse.id.«active» (.Vptr b Ptrofs.zero) =
  some (b, fofs 16, .Full)
kernel_rfl lf_v : ∀ b, Exec.lvalOfField sge sTy sparse.id.«v» (.Vptr b Ptrofs.zero) =
  some (b, fofs 24, .Full)
kernel_rfl lf_d : ∀ b, Exec.lvalOfField sge sTy sparse.id.«d» (.Vptr b Ptrofs.zero) =
  some (b, fofs 32, .Full)
kernel_rfl lf_e : ∀ b, Exec.lvalOfField sge sTy sparse.id.«e» (.Vptr b Ptrofs.zero) =
  some (b, fofs 40, .Full)
kernel_rfl lf_cst : ∀ b, Exec.lvalOfField sge sTy sparse.id.«cst» (.Vptr b Ptrofs.zero) =
  some (b, fofs 48, .Full)
kernel_rfl lf_act : ∀ b, Exec.lvalOfField sge sTy sparse.id.«act» (.Vptr b Ptrofs.zero) =
  some (b, fofs 56, .Full)
kernel_rfl lf_hits : ∀ b, Exec.lvalOfField sge sTy sparse.id.«hits» (.Vptr b Ptrofs.zero) =
  some (b, fofs 64, .Full)
kernel_rfl lf_hcl : ∀ b, Exec.lvalOfField sge sTy sparse.id.«hcl» (.Vptr b Ptrofs.zero) =
  some (b, fofs 72, .Full)
kernel_rfl lf_stk : ∀ b, Exec.lvalOfField sge sTy sparse.id.«stk» (.Vptr b Ptrofs.zero) =
  some (b, fofs 160, .Full)
kernel_rfl lf_vm1 : ∀ b, Exec.lvalOfField sge sTy sparse.id.«vm1» (.Vptr b Ptrofs.zero) =
  some (b, fofs 80, .Full)
kernel_rfl lf_vm2 : ∀ b, Exec.lvalOfField sge sTy sparse.id.«vm2» (.Vptr b Ptrofs.zero) =
  some (b, fofs 88, .Full)
kernel_rfl lf_vm1sz : ∀ b, Exec.lvalOfField sge sTy sparse.id.«vm1sz» (.Vptr b Ptrofs.zero) =
  some (b, fofs 96, .Full)
kernel_rfl lf_vm2sz : ∀ b, Exec.lvalOfField sge sTy sparse.id.«vm2sz» (.Vptr b Ptrofs.zero) =
  some (b, fofs 104, .Full)
kernel_rfl lf_longcode : ∀ b, Exec.lvalOfField sge sTy sparse.id.«longcode» (.Vptr b Ptrofs.zero) =
  some (b, fofs 120, .Full)
kernel_rfl lf_level : ∀ b, Exec.lvalOfField sge sTy sparse.id.«level» (.Vptr b Ptrofs.zero) =
  some (b, fofs 128, .Full)
kernel_rfl lf_n : ∀ b, Exec.lvalOfField sge sTy sparse.id.«n» (.Vptr b Ptrofs.zero) =
  some (b, fofs 132, .Full)
kernel_rfl lf_nactive : ∀ b, Exec.lvalOfField sge sTy sparse.id.«nactive» (.Vptr b Ptrofs.zero) =
  some (b, fofs 140, .Full)
kernel_rfl lf_init : ∀ b, Exec.lvalOfField sge sTy sparse.id.«init» (.Vptr b Ptrofs.zero) =
  some (b, fofs 144, .Full)
kernel_rfl lf_numcells : ∀ b, Exec.lvalOfField sge sTy sparse.id.«numcells» (.Vptr b Ptrofs.zero) =
  some (b, fofs 148, .Full)
kernel_rfl lf_mv1 : ∀ b, Exec.lvalOfField sge sTy sparse.id.«mv1» (.Vptr b Ptrofs.zero) =
  some (b, fofs 152, .Full)
kernel_rfl lf_mv2 : ∀ b, Exec.lvalOfField sge sTy sparse.id.«mv2» (.Vptr b Ptrofs.zero) =
  some (b, fofs 156, .Full)

theorem eval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type}
    {c : memory_chunk} {k : Nat} {v : val}
    (ha : PTree.get sparse.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField sge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full))
    (hmode : access_mode ty = .By_value c) (hv : Mem.loadv c m (.Vptr b (fofs k)) = some v) :
    Exec.evalExpr sge e le m (fld X ty) = some v := by
  simp only [fld, Exec.evalExpr, ha, Exec.derefLoc, typeof,
    show access_mode sTy = .By_copy from rfl, hl, hmode, hv]

/-- An array field's value is its address. -/
theorem eval_fldA {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type}
    {k : Nat} (ha : PTree.get sparse.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField sge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full))
    (hmode : access_mode ty = .By_reference) :
    Exec.evalExpr sge e le m (fld X ty) = some (.Vptr b (fofs k)) := by
  simp only [fld, Exec.evalExpr, ha, Exec.derefLoc, typeof,
    show access_mode sTy = .By_copy from rfl, hl, hmode]

theorem lval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type} {k : Nat}
    (ha : PTree.get sparse.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField sge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full)) :
    Exec.evalLvalue sge e le m (fld X ty) = some (b, fofs k, .Full) := by
  simp only [fld, Exec.evalLvalue, Exec.evalExpr, ha, Exec.derefLoc, access_mode, typeof, hl]

theorem loadv_fofs {c : memory_chunk} {m : mem} {b : block} {k : Nat} (hk : k < 2 ^ 64) :
    Mem.loadv c m (.Vptr b (fofs k)) = Mem.load c m b (zOfInt k) := by
  simp only [Mem.loadv, fofs_unsigned hk]

theorem valid_access_agrees {m m' : mem} {ls : List Loc} (h : Agrees m ls m') {c : memory_chunk}
    {b : block} {o : Z} {p : permission} (hv : Mem.valid_access m c b o p) :
    Mem.valid_access m' c b o p := by
  obtain ⟨hr, hal⟩ := hv
  refine ⟨fun z hz => ?_, hal⟩
  have := hr z hz
  unfold Mem.perm at this ⊢
  rw [h.access]
  exact this

theorem cast_l (x : int64) (m : mem) : Cfrontend.Cop.sem_cast (.Vlong x) tlong tlong m = some (.Vlong x) := rfl
theorem cast_i (x : Lib.Integers.int) (m : mem) : Cfrontend.Cop.sem_cast (.Vint x) tint tint m = some (.Vint x) := rfl

open CompCert4Lean.Lib.Coqlib in
theorem norepet_of_nodup' {A : Type} : ∀ {l : List A}, l.Nodup → list_norepet l
  | [], _ => .nil _
  | _ :: _, h => .cons _ (List.nodup_cons.1 h).1 (norepet_of_nodup' (List.nodup_cons.1 h).2)

open CompCert4Lean.Lib.Coqlib in
theorem disjoint_of' {A : Type} {l1 l2 : List A} (h : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    list_disjoint l1 l2 := fun x y hx hy => h x hx y hy

/-! ## The stores into the struct's tail -/

/-- A 4-byte store into the struct's `numcells`/`mv1`/`mv2` keeps `MemOk`. -/
theorem MemOk.setT {C : Ctx} {m m' : mem} {s : St} (h : MemOk C m s) {o : Int} (h1 : 148 ≤ o) (h2 : o + 4 ≤ 160)
    {v : val} (hst : Mem.store .Mint32 m C.bs (zOfInt o) v = some m') : MemOk C m' s := by
  have hu := RefineCells.unch_of hst
  have hin := RefineCells.inW (ls := C.locs) (l := ⟨C.bs, otail, 12 + 4 * 80 + 8 * 64, true, false⟩)
    (by simp [Ctx.locs]) rfl (o := o) (sz := size_chunk_nat .Mint32)
    (by dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt]; omega)
    (by dsimp only; rw [fofs_unsigned (by decide), intOfZ_zOfInt,
          show size_chunk_nat .Mint32 = 4 by decide]; omega)
  exact ⟨h.agrees.store hst hin, h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.as.unch hu (by bne),
    RefineCells.actB_store h.asB hst (by bne), h.v.store hst (by bne), h.d.unch hu (by bne),
    h.e.unch hu (by bne), h.cst.unch hu (by bne), h.aq.unch hu (by bne), h.hits.unch hu (by bne),
    h.hcl.unch hu (by bne), h.vm1.unch hu (by bne), h.vm2.unch hu (by bne),
    h.stk.store_away hst (.inr (.inl (by rw [intOfZ_zOfInt]; show o + 4 ≤ 160; omega))),
    tail_store h.tail hst,
    bm_store h.bm hst (.inr (by rw [intOfZ_zOfInt, show size_chunk_nat .Mint32 = 4 by decide]; omega))⟩

theorem encode_ir (x : Int) :
    encode_val .Mint32 (.Vint (ir x)) = toMem (Sparse.RefineSg.sBytes 4 x) := by
  rw [RefineCells.encode_int32, bv32_ir, BitVec.toNat_ofInt]
  rfl

theorem tail_bytes {m m₁ m₂ m₃ : mem} {b : block} {x y z : Int}
    (h1 : Mem.store .Mint32 m b (zOfInt 148) (.Vint (ir x)) = some m₁)
    (h2 : Mem.store .Mint32 m₁ b (zOfInt 152) (.Vint (ir y)) = some m₂)
    (h3 : Mem.store .Mint32 m₂ b (zOfInt 156) (.Vint (ir z)) = some m₃) :
    Mem.loadbytes m₃ b (zOfInt 148) (zOfInt 12) =
      some (toMem (Sparse.RefineSg.sBytes 4 x ++ Sparse.RefineSg.sBytes 4 y ++ Sparse.RefineSg.sBytes 4 z)) := by
  have e1 : Mem.loadbytes m₃ b (zOfInt 148) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 x)) := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ h3 _ _ _ (.inr (.inr (.inl (by decide)))),
      Mem.loadbytes_store_other _ _ _ _ _ _ h2 _ _ _ (.inr (.inr (.inl (by decide)))), ← encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ h1
  have e2 : Mem.loadbytes m₃ b (zOfInt 152) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 y)) := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ h3 _ _ _ (.inr (.inr (.inl (by decide)))), ← encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ h2
  have e3 : Mem.loadbytes m₃ b (zOfInt 156) (zOfInt 4) = some (toMem (Sparse.RefineSg.sBytes 4 z)) := by
    rw [← encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ h3
  have e12 := Mem.loadbytes_concat _ _ _ _ _ _ _ e1 e2 (by decide) (by decide)
  have e123 := Mem.loadbytes_concat _ _ _ _ _ _ _ e12 e3 (by decide) (by decide)
  rw [toMem, List.map_append, List.map_append]
  exact e123

/-- The temporaries on entry. -/
def entryTemps (C : Ctx) : temp_env :=
  PTree.set sparse.id.«a» (.Vptr C.bs Ptrofs.zero) (create_undef_temps sparse.fn.refine_sg_pure.fn_temps)

set_option hygiene false in
/-- One field load `X = a->X;`. -/
macro "fldset" lf:ident ld:term : tactic => `(tactic| (
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_fld (b := C.bs) (by tget) ($lf _) rfl $ld]
  simp only [E0_append]))

set_option hygiene false in
/-- The array field load `stk = a->stk;`. -/
macro "fldsetA" lf:ident : tactic => `(tactic| (
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_fldA (b := C.bs) (by tget) ($lf _) rfl]
  simp only [E0_append]))

/-- The prologue's temporaries. -/
abbrev proIds : List ident := fixIds ++ stIds

set_option maxHeartbeats 2000000 in
theorem refineSgPure_body {Q : Post} {C : Ctx} {s s2 : St} (hS : Start C s s2)
    (hQ : ∀ m', (∀ g, Sparse.RefineSg.Cert g [.Vptr C.bs Ptrofs.zero] C.m0
        (.Vlong (lr (finSt s2).longcode)) m') →
      Q.ret E0 (.Vlong (lr (finSt s2).longcode)) m') :
    Wp xi sge sparse.fn.refine_sg_pure body Q empty_env (entryTemps C) C.m0 := by
  simp only [body, entryTemps]
  fldset lf_lab hS.f_lab
  fldset lf_ptn hS.f_ptn
  fldset lf_active hS.f_as
  fldset lf_v hS.f_v
  fldset lf_d hS.f_d
  fldset lf_e hS.f_e
  fldset lf_cst hS.f_cst
  fldset lf_act hS.f_aq
  fldset lf_hits hS.f_hits
  fldset lf_hcl hS.f_hcl
  fldsetA lf_stk
  fldset lf_vm1 hS.f_vm1
  fldset lf_vm2 hS.f_vm2
  fldset lf_vm1sz hS.f_vm1sz
  fldset lf_vm2sz hS.f_vm2sz
  fldset lf_level hS.f_level
  fldset lf_n hS.f_n
  fldset lf_nactive hS.f_nactive
  fldset lf_numcells hS.f_numcells
  fldset lf_mv1 hS.f_mv1
  fldset lf_mv2 hS.f_mv2
  fldset lf_longcode hS.f_longcode
  -- CELLSTART
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_init (C := C) (s := s) ⟨by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget⟩ hS.memOk hS.dims hS.inv
    (by obtain ⟨i, hi, hb⟩ := hS.f_init
        exact ⟨i, eval_fld (by tget) (lf_init _) rfl hi, hb⟩) ?_
  intro le2 m2 hfr hM2
  have hT2 : StT le2 (initSt C.P s) := StT.init (StT.frame (le := _) ⟨by tget, by tget, by tget, by tget, by tget⟩ hfr)
  -- the main loop
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_main (Fix.frame ⟨by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget⟩ hfr) hM2 hS.dims hT2 hS.inv hS.main ?_
  intro le3 m3 hF3 hM3 hT3 hI3
  -- longcode = MASH(longcode, numcells)
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  have hn31 : C.P.n < 2147483648 := by have := hS.dims.m_lt; have := hS.dims.n_le; omega
  refine wp_mashI hT3.longcode hI3.code (a := tv sparse.id.«numcells») (i := s2.numcells)
    (by simp only [Exec.evalExpr, hT3.numcells]) rfl (by have := hI3.nc; constructor <;> omega) ?_
  obtain ⟨m4, hst4⟩ := Mem.valid_access_store m3 .Mint32 C.bs (zOfInt 148) (.Vint (ir s2.numcells))
    (hM3.tail 148 (by simp))
  have hM4 := hM3.setT (by omega) (by omega) hst4
  obtain ⟨m5, hst5⟩ := Mem.valid_access_store m4 .Mint32 C.bs (zOfInt 152) (.Vint (ir s2.mv1))
    (hM4.tail 152 (by simp))
  have hM5 := hM4.setT (by omega) (by omega) hst5
  obtain ⟨m6, hst6⟩ := Mem.valid_access_store m5 .Mint32 C.bs (zOfInt 156) (.Vint (ir s2.mv2))
    (hM5.tail 156 (by simp))
  have hM6 := hM5.setT (by omega) (by omega) hst6
  -- numcells
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld (by tget; exact hF3.a) (lf_numcells _)]
  simp only [Exec.evalExpr]
  tget
  rw [hT3.numcells]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev,
    (show Ptrofs.unsigned (fofs 148) = zOfInt 148 from fofs_unsigned (by decide)), hst4, E0_append]
  -- mv1
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld (by tget; exact hF3.a) (lf_mv1 _)]
  simp only [Exec.evalExpr]
  tget
  rw [hT3.mv1]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev,
    (show Ptrofs.unsigned (fofs 152) = zOfInt 152 from fofs_unsigned (by decide)), hst5, E0_append]
  -- mv2
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld (by tget; exact hF3.a) (lf_mv2 _)]
  simp only [Exec.evalExpr]
  tget
  rw [hT3.mv2]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev,
    (show Ptrofs.unsigned (fofs 156) = zOfInt 156 from fofs_unsigned (by decide)), hst6, E0_append]
  -- return
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_return_some_eval
  simp only [Exec.evalExpr]
  tget
  simp only [typeof, sparse.fn.refine_sg_pure.fn_return_eq, cast_l,
    show blocks_of_env sge empty_env = [] from rfl, Mem.free_list, E0_append]
  exact hQ m6 fun g => hS.cert g m6 hM6.agrees hM6 (tail_bytes hst4 hst5 hst6)

/-! ## The function -/

theorem refineSgPure_satisfies :
    Satisfies xi sge (.Internal sparse.fn.refine_sg_pure) (Sparse.RefineSg.funSpecB sge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ C s s2, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s s2 ∧
      e = empty_env ∧ le = entryTemps C ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m ⟨hp, hB⟩
    obtain ⟨C, s, s2, rfl, hm, hS⟩ := pre_entry hp hB
    refine ⟨empty_env, entryTemps C, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, C, s, s2, rfl, hm, hS, rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup' (by decide)
    · exact disjoint_of' (by decide)
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨C, s, s2, rfl, rfl, hS, rfl, rfl, rfl⟩
    rw [sparse.fn.refine_sg_pure.fn_body_eq, body_eq]
    exact refineSgPure_body hS fun m' hc => ⟨rfl, hc _⟩
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (congrArg (fun g : function => g.fn_temps.length) heq) (by decide +kernel)
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.RefineSg
