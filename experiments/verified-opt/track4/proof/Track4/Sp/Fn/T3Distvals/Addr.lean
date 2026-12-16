/-!
# `t3s_distvals`' address

Track 3's `t3s_distvals` (sparse iteration 9) is at `0x40f080`; `refine_sg`'s only
`call distvals` (rel32 at `0x40ada2`) targets it. The proof is
`Track4.Sp.Fn.Distvals.T3.t3s_distvals_spec` (`Sp/Fn/T3Distvals/Spec.lean`).
-/

namespace Track4.Sp.Fn

/-- `t3s_distvals` in the sparse image. -/
abbrev t3sDistvalsA : Int := 0x40f080

end Track4.Sp.Fn
