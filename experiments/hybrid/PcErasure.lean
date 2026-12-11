import RegisterMoves

namespace NautyVerified.Hybrid.PcAlignment

open CompCert4Lean Common.Values NautyVerified.Word

private theorem loword_preserves (place : block → BitVec 64) (v : val) (n : BitVec 64)
    (h : wordIn place v n) : wordIn place (Val.loword v) n := by
  cases v <;> try trivial
  rename_i x
  change n = bv64 x at h
  subst n
  change (bv64 x).setWidth 32 = bv32 (Lib.Integers.Int64.loword x)
  simp only [Lib.Integers.Int64.loword, bv32_repr, intOfZ_Int64_unsigned, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-- The erased coercion truncates an abstract long to an int. The same physical
    register satisfies the resulting low-32-bit representation. -/
theorem erased_step (xi : Common.ExternalCalls.ExternalCalls) (ge : X86.Asm.genv)
    (f : X86.Asm.function) (rs : X86.Asm.regset) (m : Common.Memory.mem)
    {b ofs} (pc : rs .PC = .Vptr b ofs)
    (fn : Common.Globalenvs.Genv.find_funct_ptr ge b = some (.Internal f))
    (op : X86.Asm.instruction)
    (ins : X86.Asm.find_instr (Lib.Integers.Ptrofs.unsigned ofs) f.fn_code = some op)
    (empty : (∃ label, op = .Plabel label) ∨ (∃ rd, op = .Pmovls_rr rd))
    (place : block → BitVec 64) (regs : Reg64s) (same : IntegerRegisters place rs regs) :
    ∃ rs', X86.Asm.step Build.config xi ge (.State rs m) Common.Events.E0 (.State rs' m) ∧
      rs' .PC = X86.Asm.nextinstr rs .PC ∧ IntegerRegisters place rs' regs := by
  rcases empty with ⟨label, rfl⟩ | ⟨rd, rfl⟩
  · refine ⟨_, .exec_step_internal _ _ _ _ _ _ _ _ pc fn ins rfl, rfl, ?_⟩
    exact same
  · refine ⟨_, .exec_step_internal _ _ _ _ _ _ _ _ pc fn ins rfl, rfl, ?_⟩
    intro r
    by_cases h : r = rd
    · subst r
      simpa [X86.Asm.nextinstr, X86.Asm.Pregmap.set, X86.Asm.Pregmap.get] using
        loword_preserves place (rs (.IR rd)) _ (same rd)
    · simpa [X86.Asm.nextinstr, X86.Asm.Pregmap.set, h] using same r

end NautyVerified.Hybrid.PcAlignment
