import VersoManual

open Verso.Genre Manual

set_option pp.rawOnError true
-- The manual is rendered only as HTML, whose code blocks fit 80 columns.
set_option verso.code.warnLineLength 80

#doc (Manual) "Optimizing under a theorem" =>
%%%
tag := "next"
file := "next"
%%%

A refinement theorem is also a contract for later changes. The theorems in
this manual relate the compiled C to a Lean function whose correctness is
already proved. Any change to the C that keeps the refinement proof
going keeps the correctness theorems too.

[lean-zip](https://github.com/kim-em/lean-zip) showed what this makes
possible. Its DEFLATE implementation is proved to round-trip, and AI agents
were left to optimize it autonomously. A change was kept only if the proof
still went through. The result
[beats the standard pure-Rust implementation](https://kim-em.github.io/blog/2026-7-24-why-lean-is-faster-than-rust/)
on both speed and compression. No human reviewed the optimizations; the
theorem still holding was enough.

The same approach now applies to nauty's C. Agents can rewrite hot loops,
change data layouts or restructure the search. Each change has to keep the
refinement to `HexGraphIso` proved, so the canonical labelling still decides
isomorphism, the generators still generate the automorphism group, and the
orbits are still the orbits.

The C compiler need not be the last word either.
[Kraken](https://github.com/AeneasVerif/kraken) gives x86-64 machine code a
semantics in Lean. As a pilot, the repository replaces nauty's `nextelement`
with 73 bytes of handwritten assembly. It proves that the dense `isautom`,
compiled by Clang and calling that assembly, returns exactly the Boolean
computed by `HexGraphIso`'s `isautom`. The assembly and the C proofs meet at
the same specification, `NextSpec`, quoted in the
{ref "refinement"}[refinement chapter]. Connecting a Kraken call contract to a
CompCert4Lean external call would let hand-tuned assembly replace hot paths
inside the whole-program theorem. The
[experiment's README](https://github.com/kim-em/nauty-verified/blob/main/experiments/kraken/README.md)
describes the pilot and the remaining step.
