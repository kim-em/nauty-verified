import NautyVerified.Proofs.Bestcell.Rows
import NautyVerified.Proofs.Bestcell.Clear
import NautyVerified.Proofs.Bestcell.Argmax
import NautyVerified.Proofs.Bestcell.Reps
import NautyVerified.Proofs.Refine.CellsArgs

/-!
# `bestcell_core` meets its specification

`coreSpec`: called on `&nv_bc_arg` with the struct holding the graph, `lab`, `ptn`, the arrays
`workperm` (`n` ints), `workset` (`M` words) and `bucket` (`n + 2` ints), and `level`, `m`,
`n` (`bcFields`), `bestcell_core` returns HexGraphIso's `bestcell ⟨g⟩ lab ptn level`
and changes only the three arrays (`Mod`). `bestcellCore_satisfies` proves it for the C
function: its nine loads (`wp_coreLoads`) set up `Frame`, then the scan runs as `bestcell`'s
body did.
-/

namespace NautyVerified.Proofs.Bestcell

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Values CompCert4Lean.Common.ExternalCalls CompCert4Lean.Common.Events
open CompCert4Lean.Common.Memory CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.Lib.Integers
open NautyVerified NautyVerified.Logic NautyVerified.Program NautyVerified.Word NautyVerified.Spec
open NautyVerified.Spec.Bestcell NautyVerified.Source
open NautyVerified.Proofs.Set (longs)
open NautyVerified.Proofs.Alloc (Keep)
open NautyVerified.Proofs.Graph (GraphAt)
open NautyVerified.Proofs.Updatecan (tv)
open NautyVerified.Proofs.Refine (FieldsAt)
open NautyVerified.Proofs.Set (sk)
open Hex.GraphIso.Nauty (VSet cells)

local notation "N" => Block.nvCellsArg

/-! ## The struct -/

kernel_rfl fieldB_g : Exec.lvalOfField ge bcTy dense.id.«g» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 0), .Full)
kernel_rfl fieldB_lab : Exec.lvalOfField ge bcTy dense.id.«lab» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 8), .Full)
kernel_rfl fieldB_ptn : Exec.lvalOfField ge bcTy dense.id.«ptn» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 16), .Full)
kernel_rfl fieldB_workperm : Exec.lvalOfField ge bcTy dense.id.«workperm» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 24), .Full)
kernel_rfl fieldB_workset : Exec.lvalOfField ge bcTy dense.id.«workset» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 32), .Full)
kernel_rfl fieldB_bucket : Exec.lvalOfField ge bcTy dense.id.«bucket» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 40), .Full)
kernel_rfl fieldB_level : Exec.lvalOfField ge bcTy dense.id.«level» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 48), .Full)
kernel_rfl fieldB_m : Exec.lvalOfField ge bcTy dense.id.«m» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 52), .Full)
kernel_rfl fieldB_n : Exec.lvalOfField ge bcTy dense.id.«n» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.repr (zOfInt 56), .Full)
kernel_rfl field_bc : Exec.lvalOfField ge Refine.argTy dense.id.«bc» (.Vptr N Ptrofs.zero) =
  some (N, Ptrofs.zero, .Full)

/-- What `bestcell` stores in `nv_bc_arg`, the last first. -/
def bcFields (n : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level M : Nat) (bP bS bB : block) : List (Nat × memory_chunk × val) :=
  [(56, .Mint32, .Vint (ir n)),
   (52, .Mint32, .Vint (ir M)),
   (48, .Mint32, .Vint (ir level)),
   (40, .Mint64, .Vptr bB Ptrofs.zero),
   (32, .Mint64, .Vptr bS Ptrofs.zero),
   (24, .Mint64, .Vptr bP Ptrofs.zero),
   (16, .Mint64, .Vptr bp pofs),
   (8, .Mint64, .Vptr bl lofs),
   (0, .Mint64, .Vptr bg gofs)]

/-- What `bestcell_core` needs of the memory the struct points into: the graph, `lab`, `ptn`
and the three arrays, which are pairwise distinct and apart from what is read. -/
structure CorePre {n : Nat} (m : mem) (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (grows : Array (VSet n)) (bl : block) (lofs : ptrofs) (lab : Array Nat) (bp : block)
    (pofs : ptrofs) (ptn : Array Nat) (level M : Nat) (bP bS bB : block) : Prop where
  graph : GraphAt m bg gofs gw grows M
  larr : ArrayAt m .Mint32 bl (intOfZ (Ptrofs.unsigned lofs)) (ints lab) n
  lsmall : ∀ j < n, lab[j]! < n
  parr : ArrayAt m .Mint32 bp (intOfZ (Ptrofs.unsigned pofs)) (ints ptn) n
  psize : ptn.size = n
  psmall : ∀ x < n, ptn[x]! < 2147483648
  plast : ptn[n - 1]! ≤ level
  levlt : level < 2147483648
  wpA : ∃ wv, ArrayAt m .Mint32 bP 0 wv n
  wsA : ∃ wsv, ArrayAt m .Mint64 bS 0 wsv M
  bkA : ∃ bv, ArrayAt m .Mint32 bB 0 bv (n + 2)
  dPS : bP ≠ bS
  dPB : bP ≠ bB
  dSB : bS ≠ bB
  owned : ∀ z, z = bP ∨ z = bS ∨ z = bB → z ≠ bg ∧ z ≠ bl ∧ z ≠ bp
  n0 : 0 < n
  nlt : n < 1073741824
  M1 : 0 < M
  Mlt : M < 33554432
  nM : n ≤ 64 * M

/-- `bestcell_core`'s specification: on `&nv_bc_arg` holding `bcFields`, it returns HexGraphIso's
`bestcell` and changes only `workperm`, `workset` and `bucket`, keeping their permissions. -/
def coreSpec {n : Nat} (bg : block) (gofs : ptrofs) (gw : Nat → Lib.Integers.int64)
    (grows : Array (VSet n)) (bl : block) (lofs : ptrofs) (lab : Array Nat) (bp : block)
    (pofs : ptrofs) (ptn : Array Nat) (level M : Nat) (bP bS bB : block) : FunSpec where
  pre args m := args = [.Vptr N Ptrofs.zero] ∧
    FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB) ∧
    CorePre m bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB
  post _ m t v m' := t = E0 ∧
    v = .Vlong (lr (Hex.GraphIso.Nauty.bestcell ⟨grows⟩ lab ptn level : Int)) ∧
    Mod m m' bP bS bB

/-! ## The loads -/

variable {xi : ExternalCalls}

/-- `a->f`, for `a` pointing at `nv_bc_arg`. -/
theorem eval_afld {le : temp_env} {m : mem} {fld : ident} {t : type} {o : Nat}
    {c : memory_chunk} {v : val}
    (ha : PTree.get id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge bcTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v) :
    Exec.evalExpr ge empty_env le m (afld fld t) = some v := by
  have hu : Ptrofs.unsigned (Ptrofs.repr (zOfInt o)) = zOfInt o := by
    apply intOfZ_injective
    rw [intOfZ_Ptrofs_unsigned, bvp_repr, intOfZ_zOfInt, BitVec.toNat_ofInt]; omega
  simp only [afld, Exec.evalExpr, ha, Exec.derefLoc]
  simp only [show Cfrontend.Ctypes.access_mode bcTy = .By_copy from rfl, typeof, hl, Exec.derefLoc,
    hmode, Mem.loadv, hu, hv]

/-- One load `x = a->f;`. -/
theorem wp_load1 {f : function} {Q : Post} {le : temp_env} {m : mem} {x fld : ident} {t : type}
    {o : Nat} {c : memory_chunk} {v : val} {rest : statement}
    (ha : PTree.get id.a le = some (.Vptr N Ptrofs.zero))
    (hl : Exec.lvalOfField ge bcTy fld (.Vptr N Ptrofs.zero) = some (N, Ptrofs.repr (zOfInt o), .Full))
    (ho : o < 2 ^ 63) (hmode : Cfrontend.Ctypes.access_mode t = .By_value c)
    (hv : Mem.load c m N (zOfInt o) = some v)
    (hQ : Wp xi ge f rest Q empty_env (PTree.set x v le) m) :
    Wp xi ge f (.Ssequence (sk (.Sset x (afld fld t))) rest) Q empty_env le m := by
  wp_step; wp_step; wp_step
  apply wp_set_eval
  rw [eval_afld ha hl ho hmode hv]
  simp only [seqPost, Post.after, E0_append]
  exact hQ

/-- `bestcell_core`'s temporaries on entry. -/
def coreEntry : temp_env :=
  PTree.set id.a (.Vptr N Ptrofs.zero) (create_undef_temps dense.fn.bestcell_core.fn_temps)

/-- `bestcell_core`'s temporaries after the loads. -/
def coreLoaded (n : Nat) (bg : block) (gofs : ptrofs) (bl : block) (lofs : ptrofs) (bp : block)
    (pofs : ptrofs) (level M : Nat) (bP bS bB : block) : temp_env :=
  PTree.set id.n (.Vint (ir n))
  (PTree.set id.m (.Vint (ir M))
  (PTree.set id.level (.Vint (ir level))
  (PTree.set id.bk (.Vptr bB Ptrofs.zero)
  (PTree.set id.ws (.Vptr bS Ptrofs.zero)
  (PTree.set id.wp (.Vptr bP Ptrofs.zero)
  (PTree.set id.ptn (.Vptr bp pofs)
  (PTree.set id.lab (.Vptr bl lofs)
  (PTree.set id.g (.Vptr bg gofs) coreEntry))))))))

/-- The nine loads: the temporaries then hold the fields `bestcell` stored. -/
theorem wp_coreLoads {f : function} {Q : Post} {m : mem} {rest : statement} {n : Nat}
    {bg : block} {gofs : ptrofs} {bl : block} {lofs : ptrofs} {bp : block} {pofs : ptrofs}
    {level M : Nat} {bP bS bB : block}
    (hf : FieldsAt m (bcFields n bg gofs bl lofs bp pofs level M bP bS bB))
    (hQ : Wp xi ge f rest Q empty_env (coreLoaded n bg gofs bl lofs bp pofs level M bP bS bB) m) :
    Wp xi ge f (coreLoads rest) Q empty_env coreEntry m := by
  have g : ∀ o c v, (o, c, v) ∈ bcFields n bg gofs bl lofs bp pofs level M bP bS bB →
      Mem.load c m N (zOfInt o) = some v := fun o c v h => hf _ h
  refine wp_load1 rfl fieldB_g (by decide) (by rfl) (g 0 .Mint64 (.Vptr bg gofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_lab (by decide) (by rfl) (g 8 .Mint64 (.Vptr bl lofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_ptn (by decide) (by rfl) (g 16 .Mint64 (.Vptr bp pofs) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_workperm (by decide) (by rfl) (g 24 .Mint64 (.Vptr bP Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_workset (by decide) (by rfl) (g 32 .Mint64 (.Vptr bS Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_bucket (by decide) (by rfl) (g 40 .Mint64 (.Vptr bB Ptrofs.zero) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_level (by decide) (by rfl) (g 48 .Mint32 (.Vint (ir level)) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_m (by decide) (by rfl) (g 52 .Mint32 (.Vint (ir M)) (by simp [bcFields])) ?_
  refine wp_load1 rfl fieldB_n (by decide) (by rfl) (g 56 .Mint32 (.Vint (ir n)) (by simp [bcFields])) ?_
  exact hQ

/-! ## The function -/

theorem bestcellCore_satisfies {n : Nat} (bg : block) (gofs : ptrofs)
    (gw : Nat → Lib.Integers.int64) (grows : Array (VSet n)) (bl : block) (lofs : ptrofs)
    (lab : Array Nat) (bp : block) (pofs : ptrofs) (ptn : Array Nat) (level M : Nat)
    (bP bS bB : block) :
    Satisfies xi ge (.Internal Source.dense.fn.bestcell_core)
      (coreSpec bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB) := by
  -- `bestcell_core`'s parameter is named as the recorded functions' are; it is none of them
  refine satisfies_internal (Entry := fun _ m₀ e le m =>
    e = empty_env ∧ le = coreEntry ∧ m = m₀) ?_ ?_ (record := by
      intro R hR eq
      simp only [recordedFunctions, List.mem_cons, List.mem_nil_iff, or_false] at hR
      rcases hR with rfl | rfl | rfl <;>
        exact absurd (congrArg (fun g : function => g.fn_temps.map Prod.fst) eq) (by decide +kernel))
  · rintro args m ⟨rfl, -⟩
    refine ⟨empty_env, coreEntry, m, ⟨?_, ?_, ?_, .nil _ _, rfl⟩, rfl, rfl, rfl⟩
    · exact .nil _
    · exact Nextelement.norepet_of_nodup (by decide)
    · exact Nextelement.disjoint_of (by decide)
  · rintro args m₀ ⟨rfl, hfl, hpre⟩
    rw [triple_iff_wp]
    rintro e le m ⟨rfl, rfl, rfl⟩
    rw [Source.dense.fn.bestcell_core.fn_body_eq, coreBody_eq]
    simp only [coreBody]
    refine wp_coreLoads hfl ?_
    have hn0 := hpre.n0
    have hnlt := hpre.nlt
    have hMlt := hpre.Mlt
    have hM1 := hpre.M1
    have hnM := hpre.nM
    let le1 := coreLoaded n bg gofs bl lofs bp pofs level M bP bS bB
    have hf : Frame m le1 bg gofs gw grows bl lofs lab bp pofs ptn level M bP bS bB :=
      { hg := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        hlab := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        hptn := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        hlev := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        hm := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        hn := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gss]
        wpP := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        wsP := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        bkP := by simp (config := {decide := true}) only [le1, coreLoaded, temps_gso, temps_gss]
        graph := hpre.graph, larr := hpre.larr, lsmall := hpre.lsmall, parr := hpre.parr
        psize := hpre.psize, psmall := hpre.psmall, plast := hpre.plast, levlt := hpre.levlt
        dPS := hpre.dPS, dPB := hpre.dPB, dSB := hpre.dSB, owned := hpre.owned
        n0 := hn0, nlt := hnlt, M1 := hM1, Mlt := hMlt, nM := hnM }
    obtain ⟨wv, hw⟩ := hpre.wpA
    obtain ⟨wsv, hws⟩ := hpre.wsA
    obtain ⟨bv, hb⟩ := hpre.bkA
    show Wp xi ge _ coreScan _ empty_env le1 m
    simp only [coreScan]
    -- `i = nnt = 0;`
    wp_step; wp_step; wp_step; wp_step; wp_step
    apply wp_set_eval
    simp only [Exec.evalExpr, typeof, cop]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gss]
    apply wp_set_eval
    simp only [Exec.evalExpr, temps_gso _ _ (show id.t9 ≠ id.nnt by decide), temps_gss, E0_append]
    let le2 := PTree.set id.i (.Vint (ir 0)) (PTree.set id.nnt (.Vint (ir 0))
      (PTree.set id.t9 (.Vint (ir 0)) le1))
    show Wp xi ge _ _ _ empty_env le2 m
    have hf2 := hf.temps (le' := le2) fun x hx => by
      simp only [le2]
      rw [temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        temps_gso _ _ (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    -- the starts of the nontrivial cells
    wp_step
    refine wp_starts hf2 hw (temps_gss _ _ _) (by simp only [le2]; rw [temps_gso _ _ (by decide),
      temps_gss]) ?_
    intro le3 m3 wv3 hw3 hwS hnnt3 hu3 hk3 ho3 hSlen
    generalize hSd : starts' ptn level n = S at hwS hnnt3 hSlen
    have hSn : ∀ k < S.length, S[k]! < n := fun k hk => by
      subst hSd
      rw [getElem!_pos _ k hk]
      exact (mem_starts hpre.psize hpre.plast _ _ _ (List.getElem_mem hk)).2.1
    have hSp : ∀ k < S.length, level < ptn[S[k]!]! := fun k hk => by
      subst hSd
      rw [getElem!_pos _ k hk]
      exact (mem_starts hpre.psize hpre.plast _ _ _ (List.getElem_mem hk)).2.2
    have hf3 := (hf2.unch (m' := m3) (hu3.mono fun _ hz => .inl hz)).temps ho3
    have hmod3 : Mod m m3 bP bS bB := hf.modP hu3 hk3
    -- `if (nnt == 0) return n;`
    simp only [E0_append]
    wp_step; wp_step; wp_step
    apply wp_if_eval
    simp only [Exec.evalExpr, hnnt3, typeof, cop]
    rw [ir_eq (a := (S.length : Int)) (b := 0) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    by_cases hS0 : S.length = 0
    · rw [ite_eq_left (by simp [hS0])]
      wp_step; wp_step
      apply wp_return_some_eval
      simp only [Exec.evalExpr, hf3.hn, typeof, cop, Source.dense.fn.bestcell_core.fn_return_eq,
        Nextelement.free_empty]
      exact ⟨rfl, by rw [bestcell_nil _ _ _ _ (by rw [← hSd] at hS0; exact hS0),
        cast_int_long_ir ⟨by omega, by omega⟩], hmod3⟩
    · rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
      apply wp_skip
      have hS1 : 1 ≤ S.length := by omega
      -- clear `bucket`
      have hb3 := hb.unch hu3 hf.dPB.symm
      wp_step
      refine wp_clear hf3.bkP hb3 (by omega) (K := S.length) (by omega) hnnt3 ?_
      intro le4 m4 bv4 hb4 hbv4 hu4 hk4 ho4
      have hf4 := (hf3.unch (m' := m4) (hu4.mono fun _ hz => .inr (.inr hz))).temps (le' := le4)
        fun x hx => ho4 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod4 : Mod m m4 bP bS bB := hmod3.trans (hf3.modB hu4 hk4)
      have hnnt4 : PTree.get id.nnt le4 = some (.Vint (ir (S.length : Int))) := by
        rw [ho4 _ (by decide) (by decide)]; exact hnnt3
      -- the representatives above the starts
      have hS2 : 2 * S.length ≤ n := by
        have h2 : 2 * (starts' ptn level n).length ≤ n - 0 :=
          starts_len2 hpre.psize hpre.plast n 0 (by omega)
        rw [hSd] at h2; omega
      wp_step
      refine wp_reps hf4 (hw3.unch hu4 hf.dPB) hwS hSn hS2 hnnt4 ?_
      intro le4' m4' hw4 hu4' hk4' ho4'
      have hf4' := (hf4.unch (m' := m4') (hu4'.mono fun _ hz => .inl hz)).temps (le' := le4')
        fun x hx => ho4' x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod4' : Mod m m4' bP bS bB := hmod4.trans (hf4.modP hu4' hk4')
      have hnnt4' : PTree.get id.nnt le4' = some (.Vint (ir (S.length : Int))) := by
        rw [ho4' _ (by decide)]; exact hnnt4
      have hwS4 : ∀ k < S.length, repW wv3 lab S S.length k = .Vint (ir (S[k]! : Int)) :=
        fun k hk => by rw [repW_lo _ _ _ _ hk]; exact hwS k hk
      have hwR4 : ∀ k < S.length, repW wv3 lab S S.length (S.length + k) =
          .Vint (ir (lab[S[k]!]! : Int)) := fun k hk => repW_hi _ _ _ hk
      simp only [E0_append]
      -- the joined-cell counts
      wp_step
      refine wp_rows hf4' hw4 hwS4 hSn hwR4 hS2
        (((hws.unch hu3 hf.dPS.symm).unch hu4 hf.dSB).unch hu4' hf.dPS.symm)
        (hb4.unch hu4' hf.dPB.symm) hbv4 hSlen hS1 hSp hnnt4' ?_
      intro le5 m5 bv5 hb5 hbv5 hu5 hk5S hk5B ho5
      have hf5 := (hf4'.unch (m' := m5) (hu5.mono fun _ hz => .inr hz)).temps (le' := le5)
        fun x hx => ho5 x (by
          unfold RowT PairT; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmod5 : Mod m m5 bP bS bB := hmod4'.trans
        ⟨hu5.mono fun _ hz => .inr hz,
          Keep.unch hu5 (by rintro (h | h); exact hf.dPS h; exact hf.dPB h), hk5S, hk5B⟩
      have hnnt5 : PTree.get id.nnt le5 = some (.Vint (ir (S.length : Int))) := by
        rw [ho5 _ (by unfold RowT PairT; decide) (by decide)]; exact hnnt4'
      -- the argmax
      simp only [E0_append]
      have hbnd := rows_bound (n := n) ⟨grows⟩ lab ptn level S.toArray S.length S.length hS1
      refine wp_argmax hf5 (hw4.unch hu5 (by
          rintro (h | h); exact hf.dPS h; exact hf.dPB h)) hwS4 hSlen hS1 hb5 hbv5
        (fun x => by have := hbnd x; split at this <;> omega) hnnt5 ?_
      refine ⟨rfl, ?_, hmod5⟩
      have hS0' : (startsOf (cells.go ptn level n (n - 0) 0)).length ≠ 0 := by
        rw [← hSd] at hS0; exact hS0
      rw [bestcell_eq _ _ _ _ hS0']
      rw [show startsOf (cells.go ptn level n (n - 0) 0) = S from hSd]
      have hSall : ∀ x, S[x]! < n := fun x => by
        by_cases hx : x < S.length
        · exact hSn x hx
        · rw [getElem!_neg S x hx]; exact hn0
      congr 1
      refine cast_int_long_ir ⟨?_, ?_⟩
      all_goals
        generalize Hex.GraphIso.Nauty.argmaxLoop _ _ _ _ = r
        have := hSall r
        omega

end NautyVerified.Proofs.Bestcell
