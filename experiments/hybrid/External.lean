import Mixed
import Injection
import CompiledCalls

namespace NautyVerified.Hybrid

variable [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree]

open CompCert4Lean CompCert4Lean.Common.Events CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Word NautyVerified.Proofs.Nextelement

/-- Bounds supplied by the dense source proof on each set scan. -/
def scanDomain (count pos : Lib.Integers.int) : Prop :=
  let n := (bv32 count).toNat
  let p := (bv32 pos).toInt
  0 < n ∧ 64*n < 2^31 ∧ -1 ≤ p ∧ p < 64*n

/-- A CompCert external call backed by the same Kraken execution used by the
    dense mixed semantics. Each word is read from the actual argument block. -/
inductive LeafExternal (oracle : MachineState → UInt64) : extcall_sem where
  | exec (ge b ofs count pos m ws last)
      (row : WordsAt m b ofs ws (bv32 count).toNat)
      (run : Run oracle
        ⟨marshal (fun i => bv64 (ws i)) (bv32 count).toNat (bv32 pos).toInt, leafExe.addrOf 0⟩ last)
      (domain : scanDomain count pos) :
      LeafExternal oracle ge [.Vptr b ofs, .Vint count, .Vint pos] m E0
        (.Vint (ir (last.data.regs.rax.toBitVec.setWidth 32).toInt)) m

omit [Kraken.WellFormedLayout KrakenPilot.leaf] [SentinelFree] in
private theorem moveRow {f : Val.meminj} {m m' b tb delta ofs ws n}
    (inj : Mem.inject f m m') (atBlock : f b = some (tb, delta)) (row : WordsAt m b ofs ws n) :
    WordsAt m' tb (Ptrofs.add ofs (Ptrofs.repr delta)) ws n := by
  intro i hi
  have load := load_injected_long inj atBlock (row i hi)
  have offset (x y : ptrofs) : Ptrofs.add (Ptrofs.add ofs x) y =
      Ptrofs.add (Ptrofs.add ofs y) x := by
    apply bvp_inj.mp
    simp only [bvp_add, BitVec.add_assoc, BitVec.add_comm (bvp x) (bvp y)]
  rw [offset]
  exact load

omit [SentinelFree] in
/-- The relocated row produces exactly the same Kraken result, even when
    CompCert injects the source block into a larger target allocation. -/
theorem leaf_external_inject {oracle ge args m t v endMem f m' args'}
    (ge' : Common.Globalenvs.Senv.t) (old : LeafExternal oracle ge args m t v endMem)
    (inj : Mem.inject f m m') (vals : Val.inject_list f args args') :
    LeafExternal oracle ge' args' m' t v m' := by
  cases old with
  | exec _ b ofs count pos _ ws last row run domain =>
    cases vals with | inject_list_cons _ _ _ _ hp rest =>
      cases hp with | inject_ptr _ _ tb _ delta atBlock eq =>
        subst_vars
        cases rest with | inject_list_cons _ _ _ _ hc rest =>
          cases hc
          cases rest with | inject_list_cons _ _ _ _ hv rest =>
            cases hv
            cases rest
            exact .exec _ _ _ _ _ _ ws last (moveRow inj atBlock row) run domain

omit [SentinelFree] in
/-- The memory injection, extension, receptiveness and determinacy laws that
    CompCert's verified compiler requires of an external function. -/
theorem leaf_external_properties (oracle : MachineState → UInt64) :
    extcall_properties (LeafExternal oracle) leafSignature := by
  constructor
  · intros; rename_i h; cases h; trivial
  · intros; rename_i h; cases h; exact .exec _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_›
  · intro _ _ _ _ _ _ _ h v; cases h; exact v
  · intro _ _ _ _ _ _ _ _ _ h _ v; cases h; exact v
  · intro _ _ _ _ _ _ _ _ _ _ h _ v _; cases h; exact v
  · intro ge args m t v endMem m' args' old ext vals
    cases old with
    | exec _ b ofs count pos _ ws last row run domain =>
      cases vals with | lessdef_list_cons _ _ _ _ hp rest =>
        cases hp
        cases rest with | lessdef_list_cons _ _ _ _ hc rest =>
          cases hc
          cases rest with | lessdef_list_cons _ _ _ _ hv rest =>
            cases hv
            cases rest
            refine ⟨_, m', .exec _ _ _ _ _ _ ws last ?_ run domain, .lessdef_refl _, ext, Mem.unchanged_on_refl _ _⟩
            intro i hi
            obtain ⟨v, load, less⟩ := Mem.load_extends _ _ _ _ _ _ ext (row i hi)
            cases less
            exact load
  · intro ge ge' args m t v endMem f m' args' _ old inj vals
    have moved := leaf_external_inject ge' old inj vals
    cases old
    exact ⟨f, _, m', moved, .inject_int _, inj, Mem.unchanged_on_refl _ _,
      Mem.unchanged_on_refl _ _, inject_incr_refl f, fun _ _ _ h h' => by simp_all⟩
  · intros; rename_i h; cases h; exact Nat.zero_le _
  · intro ge args m t v m' t' old eq
    cases old
    cases eq
    exact ⟨_, _, .exec _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_›⟩
  · intro ge args m t v m' u w m'' left right
    cases left with
    | exec _ b ofs count pos _ ws last row run domain =>
      cases right with
      | exec _ _ _ _ _ _ vs last' row' run' _ =>
        have eq := marshal_congr (bv32 pos).toInt (ws := fun i => bv64 (ws i))
          (vs := fun i => bv64 (vs i)) fun i hi => by
            have word := (row i hi).symm.trans (row' i hi)
            injection word with word
            injection word with word
            rw [word]
        rw [← eq] at run'
        cases run.unique run'
        exact ⟨.match_traces_E0, fun _ => ⟨rfl, rfl⟩⟩

/-- Every leaf recorded by the verified C search also runs under the
    CompCert external-call contract. -/
theorem external_of_leaf (oracle : MachineState → UInt64) {ge args m r}
    (cert : LeafResult ge args m r) (se : Common.Globalenvs.Senv.t) :
    LeafExternal oracle se args m E0 (.Vint (ir r)) m := by
  have step := mixedStep_of_leaf oracle Statement.xi cert .Kstop
  obtain ⟨_, b, ofs, n, pos, ws, rfl, lo, hi, positive, bound, row, _, _⟩ := cert
  generalize hv : (Vint (ir r)) = v at step ⊢
  cases step with
  | ordinary ok => exact False.elim (ok.1 rfl)
  | foreign _ _ _ _ _ _ last readable run =>
    have size : (bv32 (ir n)).toNat = n := by rw [toNat_ir (by omega) (by omega)]; simp
    have eq := marshal_congr (bv32 (ir pos)).toInt
      (ws := fun i => (readWord m b ofs i).getD 0) (vs := fun i => bv64 (ws i))
      (n := (bv32 (ir n)).toNat) fun i h => by simp [readWord, row i (size ▸ h)]
    rw [eq] at run
    refine .exec _ _ _ _ _ _ ws last (size.symm ▸ row) run ?_
    unfold scanDomain
    rw [size, toInt_ir (show InInt pos by unfold InInt; omega)]
    exact ⟨positive, bound, lo, hi⟩

end NautyVerified.Hybrid
