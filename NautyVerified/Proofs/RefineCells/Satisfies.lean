import NautyVerified.Proofs.RefineCells.Entry

/-!
# `refine_cells` satisfies its specification

`refineCells_body`: from the entry state of `pre_entry`'s `Start`, the body loads
the struct's fields, sets `prev = 0`, runs the walk over the cell list (`wp_cells`), stores `hint` and `maxpos`
back and returns `longcode`, certifying the call.

`refineCells_satisfies`: the function satisfies `funSpecB`, which is `funSpec`
with the extra premise `WrittenBytes` (see `WrittenBytes`: the C cannot leave
the bytes `writeAll` stores in words of `active` holding `long` fragments).
-/

namespace NautyVerified.Proofs.RefineCells

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Values CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Memory CompCert4Lean.Common.Memdata CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Word NautyVerified.Source NautyVerified.Program
open NautyVerified.Hybrid.Footprint
open NautyVerified.RefineCells (Par St)

set_option linter.unusedSimpArgs false

variable {xi : ExternalCalls}

/-- The struct type of `a`. -/
abbrev sTy : type := .Tstruct dense.id.«nv_cells» noattr

/-! ## Field offsets -/

kernel_rfl lf_g : ∀ b, Exec.lvalOfField ge sTy dense.id.«g» (.Vptr b Ptrofs.zero) = some (b, fofs 0, .Full)
kernel_rfl lf_lab : ∀ b, Exec.lvalOfField ge sTy dense.id.«lab» (.Vptr b Ptrofs.zero) = some (b, fofs 8, .Full)
kernel_rfl lf_ptn : ∀ b, Exec.lvalOfField ge sTy dense.id.«ptn» (.Vptr b Ptrofs.zero) = some (b, fofs 16, .Full)
kernel_rfl lf_numcells : ∀ b, Exec.lvalOfField ge sTy dense.id.«numcells» (.Vptr b Ptrofs.zero) =
  some (b, fofs 24, .Full)
kernel_rfl lf_count : ∀ b, Exec.lvalOfField ge sTy dense.id.«count» (.Vptr b Ptrofs.zero) =
  some (b, fofs 32, .Full)
kernel_rfl lf_active : ∀ b, Exec.lvalOfField ge sTy dense.id.«active» (.Vptr b Ptrofs.zero) =
  some (b, fofs 40, .Full)
kernel_rfl lf_workset : ∀ b, Exec.lvalOfField ge sTy dense.id.«workset» (.Vptr b Ptrofs.zero) =
  some (b, fofs 48, .Full)
kernel_rfl lf_bucket : ∀ b, Exec.lvalOfField ge sTy dense.id.«bucket» (.Vptr b Ptrofs.zero) =
  some (b, fofs 56, .Full)
kernel_rfl lf_workperm : ∀ b, Exec.lvalOfField ge sTy dense.id.«workperm» (.Vptr b Ptrofs.zero) =
  some (b, fofs 64, .Full)
kernel_rfl lf_level : ∀ b, Exec.lvalOfField ge sTy dense.id.«level» (.Vptr b Ptrofs.zero) =
  some (b, fofs 72, .Full)
kernel_rfl lf_m : ∀ b, Exec.lvalOfField ge sTy dense.id.«m» (.Vptr b Ptrofs.zero) = some (b, fofs 76, .Full)
kernel_rfl lf_n : ∀ b, Exec.lvalOfField ge sTy dense.id.«n» (.Vptr b Ptrofs.zero) = some (b, fofs 80, .Full)
kernel_rfl lf_wlo : ∀ b, Exec.lvalOfField ge sTy dense.id.«wlo» (.Vptr b Ptrofs.zero) = some (b, fofs 84, .Full)
kernel_rfl lf_wn : ∀ b, Exec.lvalOfField ge sTy dense.id.«wn» (.Vptr b Ptrofs.zero) = some (b, fofs 88, .Full)
kernel_rfl lf_hint : ∀ b, Exec.lvalOfField ge sTy dense.id.«hint» (.Vptr b Ptrofs.zero) =
  some (b, fofs 92, .Full)
kernel_rfl lf_maxpos : ∀ b, Exec.lvalOfField ge sTy dense.id.«maxpos» (.Vptr b Ptrofs.zero) =
  some (b, fofs 96, .Full)
kernel_rfl lf_longcode : ∀ b, Exec.lvalOfField ge sTy dense.id.«longcode» (.Vptr b Ptrofs.zero) =
  some (b, fofs 104, .Full)

theorem eval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type}
    {c : memory_chunk} {k : Nat} {v : val}
    (ha : PTree.get dense.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField ge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full))
    (hmode : access_mode ty = .By_value c) (hv : Mem.loadv c m (.Vptr b (fofs k)) = some v) :
    Exec.evalExpr ge e le m (fld X ty) = some v := by
  simp only [fld, Exec.evalExpr, ha, Exec.derefLoc, typeof,
    show access_mode sTy = .By_copy from rfl, hl, hmode, hv]

theorem lval_fld {e : env} {le : temp_env} {m : mem} {b : block} {X : ident} {ty : type} {k : Nat}
    (ha : PTree.get dense.id.«a» le = some (.Vptr b Ptrofs.zero))
    (hl : Exec.lvalOfField ge sTy X (.Vptr b Ptrofs.zero) = some (b, fofs k, .Full)) :
    Exec.evalLvalue ge e le m (fld X ty) = some (b, fofs k, .Full) := by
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

/-! ## The stores into the struct -/

section
variable {C : Ctx}

/-- A 4-byte store into the struct's `hint`/`maxpos` region keeps `MemOk`. -/
theorem MemOk.setS {m m' : mem} {s : St} (h : MemOk C m s) {o : Nat} (h1 : 92 ≤ o) (h2 : o + 4 ≤ 100)
    {v : val} (hst : Mem.store .Mint32 m C.bs (zOfInt (o : Int)) v = some m') : MemOk C m' s := by
  have hu := unch_of hst
  have hin := inW (ls := C.locs) (l := ⟨C.bs, ohm, 8, true, false⟩) (by simp [Ctx.locs]) rfl
    (o := (o : Int)) (sz := size_chunk_nat .Mint32)
    (by dsimp only; rw [show ohm = fofs 92 from rfl, fofs_unsigned (by decide), intOfZ_zOfInt]; omega)
    (by dsimp only; rw [show ohm = fofs 92 from rfl, fofs_unsigned (by decide), intOfZ_zOfInt,
          show size_chunk_nat .Mint32 = 4 by decide]; omega)
  exact ⟨h.agrees.store hst hin, h.lab.unch hu (by bne), h.ptn.unch hu (by bne), h.nc.unch hu (by bne),
    h.count.unch hu (by bne), h.act.unch hu (by bne), actB_store h.actB hst (by bne),
    h.bucket.unch hu (by bne), h.wp.unch hu (by bne), h.g.store hst (by bne), h.ws.store hst (by bne),
    h.posp.unch hu (by bne)⟩

/-- `bucket + (n + 2)` is `posp`'s address. -/
theorem opp_addr {m : mem} {s : St} (h : MemOk C m s) (hD : Dims C.P) :
    Ptrofs.add C.obk (Ptrofs.mul (Ptrofs.repr (Cfrontend.Ctypes.sizeof ge.genv_cenv tint))
      (Ptrofs.of_ints (ir ((C.P.n + 2 : Nat) : Int)))) = C.opp := by
  have hn := hD.n_le
  have hm := hD.m_lt
  have hf := h.posp.fits
  have he := C.opp_eq
  have h4 : csize .Mint32 = 4 := rfl
  rw [h4] at hf
  unfold base at hf he
  have ha := addr_elem C.obk (Cfrontend.Ctypes.sizeof ge.genv_cenv tint) .Mint32 rfl rfl
    (i := C.P.n + 2) (by push_cast; omega) (by rw [h4]; push_cast; omega)
  apply ptrofs_eq_of_base
  unfold base
  rw [he, ha, elemOfs, intOfZ_zOfInt, h4]
  push_cast; rfl

end

theorem encode_ir (x : Int) :
    encode_val .Mint32 (.Vint (ir x)) = toMem (RefineCells.intBytes x) := by
  rw [encode_int32, bv32_ir, BitVec.toNat_ofInt]
  rfl

theorem hm_bytes {m m₁ m₂ : mem} {b : block} {x y : Int}
    (h1 : Mem.store .Mint32 m b (zOfInt 92) (.Vint (ir x)) = some m₁)
    (h2 : Mem.store .Mint32 m₁ b (zOfInt 96) (.Vint (ir y)) = some m₂) :
    Mem.loadbytes m₂ b (zOfInt 92) (zOfInt 8) =
      some (toMem (RefineCells.intBytes x ++ RefineCells.intBytes y)) := by
  have e1 : Mem.loadbytes m₂ b (zOfInt 92) (zOfInt 4) = some (toMem (RefineCells.intBytes x)) := by
    rw [Mem.loadbytes_store_other _ _ _ _ _ _ h2 _ _ _ (.inr (.inr (.inl (by decide)))),
      ← encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ h1
  have e2 : Mem.loadbytes m₂ b (zOfInt 96) (zOfInt 4) = some (toMem (RefineCells.intBytes y)) := by
    rw [← encode_ir]
    exact Mem.loadbytes_store_same _ _ _ _ _ _ h2
  have := Mem.loadbytes_concat _ _ _ _ _ _ _ e1 e2 (by decide) (by decide)
  rw [toMem, List.map_append]
  exact this

/-! ## The body -/

/-- The temporaries on entry. -/
def entryTemps (C : Ctx) : temp_env :=
  PTree.set dense.id.«a» (.Vptr C.bs Ptrofs.zero) (create_undef_temps dense.fn.refine_cells.fn_temps)

theorem cast_l (x : int64) (m : mem) : Cfrontend.Cop.sem_cast (.Vlong x) tlong tlong m = some (.Vlong x) := rfl
theorem cast_i (x : Lib.Integers.int) (m : mem) : Cfrontend.Cop.sem_cast (.Vint x) tint tint m = some (.Vint x) := rfl

set_option hygiene false in
/-- One field load `X = a->X;`. -/
macro "fldset" lf:ident ld:term : tactic => `(tactic| (
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  rw [eval_fld (b := C.bs) (by tget) ($lf _) rfl $ld]
  simp only [E0_append]))

set_option maxHeartbeats 1000000 in
theorem refineCells_body {Q : Post} {C : Ctx} {s sF : St} (hS : Start C s sF)
    (hQ : ∀ m', (∀ g, RefineCells.Cert g [.Vptr C.bs Ptrofs.zero] C.m0 (.Vlong (lr sF.longcode)) m') →
      Q.ret E0 (.Vlong (lr sF.longcode)) m') :
    Wp xi ge dense.fn.refine_cells body Q empty_env (entryTemps C) C.m0 := by
  simp only [body, entryTemps]
  fldset lf_g hS.f0
  fldset lf_lab hS.f1
  fldset lf_ptn hS.f2
  fldset lf_numcells hS.f3
  fldset lf_count hS.f4
  fldset lf_active hS.f5
  fldset lf_workset hS.f6
  fldset lf_bucket hS.f7
  fldset lf_workperm hS.f8
  fldset lf_level hS.f9
  fldset lf_m hS.f10
  fldset lf_n hS.f11
  fldset lf_wlo hS.f12
  fldset lf_wn hS.f13
  fldset lf_hint (by rw [loadv_fofs (by decide)]; exact hS.hint)
  fldset lf_maxpos (by rw [loadv_fofs (by decide)]; exact hS.maxpos)
  fldset lf_longcode hS.f14
  -- posp = bucket + (n + 2)
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  simp (disch := decide) only [Exec.evalExpr, temps_gso, temps_gss, typeof, cop, ir_add]
  rw [show ir ((C.P.n : Int) + 2) = ir ((C.P.n + 2 : Nat) : Int) by push_cast; rfl,
    opp_addr hS.memOk hS.dims]
  simp only [E0_append]
  -- prev = 0
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_set_eval
  simp only [Exec.evalExpr, E0_append]
  apply wp_seq; simp only [seqPost, Post.after]
  refine wp_cells (C := C) (s := s) (sF := sF) ⟨by tget, by tget, by tget, by tget, by tget, by tget,
    by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget, by tget⟩ hS.memOk hS.dims
    ⟨by tget, by tget, by tget⟩ hS.inv hS.lev (by tget; rfl) hS.cells ?_
  intro le' m' hF hM hT
  have hv1 := valid_access_agrees hM.agrees hS.wr92
  obtain ⟨m1, hst1⟩ := Mem.valid_access_store m' .Mint32 C.bs (zOfInt 92) (.Vint (ir sF.hint)) hv1
  have hv2 := Mem.store_valid_access_1 _ _ _ _ _ _ hst1 _ _ _ _ (valid_access_agrees hM.agrees hS.wr96)
  obtain ⟨m2, hst2⟩ := Mem.valid_access_store m1 .Mint32 C.bs (zOfInt 96) (.Vint (ir sF.maxpos)) hv2
  have hM1 : MemOk C m1 sF := hM.setS (o := 92) (by omega) (by omega) hst1
  have hM2 : MemOk C m2 sF := hM1.setS (o := 96) (by omega) (by omega) hst2
  -- hint
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld hF.a (lf_hint _), show Exec.evalExpr ge empty_env le' m' (tv dense.id.«hint») =
    some (.Vint (ir sF.hint)) from hT.hint]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev, (show Ptrofs.unsigned (fofs 92) = zOfInt 92 from fofs_unsigned (by decide)),
    hst1, E0_append]
  -- maxpos
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_assign_eval
  rw [lval_fld hF.a (lf_maxpos _), show Exec.evalExpr ge empty_env le' m1 (tv dense.id.«maxpos») =
    some (.Vint (ir sF.maxpos)) from hT.maxpos]
  simp only [typeof, cast_i, Exec.assignLoc, access_mode, Mem.storev, (show Ptrofs.unsigned (fofs 96) = zOfInt 96 from fofs_unsigned (by decide)),
    hst2, E0_append]
  -- return
  apply wp_seq; simp only [seqPost, Post.after]
  apply wp_skip; simp only [E0_append]
  apply wp_return_some_eval
  rw [show Exec.evalExpr ge empty_env le' m2 (.Etempvar dense.id.«longcode» tlong) =
    some (.Vlong (lr sF.longcode)) from hT.longcode]
  simp only [typeof, dense.fn.refine_cells.fn_return_eq, cast_l,
    show blocks_of_env ge empty_env = [] from rfl, Mem.free_list, E0_append]
  exact hQ m2 fun g => hS.cert g m2 hM2.agrees hM2 (hm_bytes hst1 hst2)

/-! ## The function -/

open CompCert4Lean.Lib.Coqlib in
theorem norepet_of_nodup' {A : Type} : ∀ {l : List A}, l.Nodup → list_norepet l
  | [], _ => .nil _
  | _ :: _, h => .cons _ (List.nodup_cons.1 h).1 (norepet_of_nodup' (List.nodup_cons.1 h).2)

open CompCert4Lean.Lib.Coqlib in
theorem disjoint_of' {A : Type} {l1 l2 : List A} (h : ∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) :
    list_disjoint l1 l2 := fun x y hx hy => h x hx y hy

/-- `funSpec` with the written regions holding plain bytes on entry. -/
def funSpecB (ge : genv) : FunSpec where
  pre args m := RefineCells.Pre args m ∧ WrittenBytes args m
  post := (RefineCells.funSpec ge).post

theorem refineCells_satisfies :
    Satisfies xi ge (.Internal dense.fn.refine_cells) (funSpecB ge) := by
  refine satisfies_internal (Entry := fun args m₀ e le m =>
    ∃ C s sF, args = [.Vptr C.bs Ptrofs.zero] ∧ C.m0 = m₀ ∧ Start C s sF ∧
      e = empty_env ∧ le = entryTemps C ∧ m = m₀) ?_ ?_ (record := ?_)
  · rintro args m ⟨hp, hB⟩
    obtain ⟨C, s, sF, rfl, hm, hS⟩ := pre_entry hp hB
    refine ⟨empty_env, entryTemps C, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, C, s, sF, rfl, hm, hS, rfl, rfl, rfl⟩
    · exact .nil _
    · exact norepet_of_nodup' (by decide)
    · exact disjoint_of' (by decide)
  · rintro args m₀ -
    rw [triple_iff_wp]
    rintro e le m ⟨C, s, sF, rfl, rfl, hS, rfl, rfl, rfl⟩
    rw [dense.fn.refine_cells.fn_body_eq, body_eq]
    exact refineCells_body hS fun m' hc => ⟨rfl, hc _⟩
  · intro R hR heq args m t v m' _ hpost
    simp only [recordedFunctions, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpost
    · exact absurd (congrArg (fun g : function => g.fn_temps.length) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)
    · exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) heq) (by decide +kernel)

end NautyVerified.Proofs.RefineCells
