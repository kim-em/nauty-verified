import NautyVerified.Proofs.IO.ReadSyntax
import NautyVerified.Proofs.Harness.Loop
import NautyVerified.Proofs.Harness.Syntax
import NautyVerified.Proofs.Harness.Graph

/-!
# The Clight of `nv_read_edges` (check39 CE3), in pieces

`c/opt/dense_main.c`'s static `nv_read_edges(st, g, m, ne)` (c_source.dense_main_read_edges)
is main's edge loop: for each of the `ne` edges it reads the two endpoints `a` and `b`, each by
the fast path of `nv_read` (`IO.fastP0`, the same rungs as `IO.fastP` without the tail; its loads
take the temporaries from 703 for `a` and from 715 for `b`) or, when that does not apply, by
`nv_read` on the cursor `(pos, len)` with bits 0..31 zero (`fallback`, through the temporaries
714 and 726), then makes the original `ADDONEEDGE(g, a, b, m)` (`addEdgeS a b; addEdgeS b a`).
`edges_body` pins the pieces to the generated Clight.
-/

namespace NautyVerified.Proofs.Harness

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Common.AST
open NautyVerified.Source
open NautyVerified.Proofs.IO (tvuchar tyIb fastP0 gtI packE unpack)

/-- The fast path's number: `x = (int)v; pos = pos + i + 1;` -/
abbrev takeS (x : ident) : statement :=
  .Ssequence (IO.sk (.Sset x (.Ecast (.Etempvar IO.R.v tulong) tint)))
    (IO.sk (.Sset IO.R.pos (.Ebinop .Oadd (.Ebinop .Oadd (.Etempvar IO.R.pos tlong) (.Etempvar IO.R.i tlong) tlong)
      (ci 1 tint) tlong)))

/-- The fallback: `st = nv_read((long)packE); x = (int)st; u = st; pos = (u >> 32) & 65535;
len = u >> 48;`, through the temporary `t`. -/
abbrev fallback (st u rd x t : ident) : statement :=
  .Ssequence
    (.Ssequence (IO.sk (.Scall (some t) (.Evar rd (tfun [tlong] tlong)) [.Ecast packE tlong]))
      (.Sset st (.Etempvar t tlong)))
    (.Ssequence (IO.sk (.Sset x (.Ecast (.Etempvar st tlong) tint)))
      (.Ssequence (IO.sk (.Sset u (.Ecast (.Etempvar st tlong) tulong)))
        (.Ssequence
          (IO.sk (.Sset IO.R.pos (.Ecast (.Ebinop .Oand (.Ebinop .Oshr (.Etempvar u tulong) (ci 32 tint) tulong)
            (cl 65535 tulong) tulong) tlong)))
          (IO.sk (.Sset IO.R.len (.Ecast (.Ebinop .Oshr (.Etempvar u tulong) (ci 48 tint) tulong) tlong))))))

/-- One endpoint `x`, then `k`: `i = 0;` the fast path (loads from `tb`), then
`if (i > 0) take else fallback`. -/
abbrev numE (st u q rd ib x : ident) (tb t : Nat) (k : statement) : statement :=
  .Ssequence (IO.sk (.Sset IO.R.i (.Ecast (ci 0 tint) tlong)))
    (.Ssequence (fastP0 q tb ib)
      (.Ssequence (IO.sk (.Sifthenelse gtI (takeS x) (fallback st u rd x (idOf t)))) k))

/-- The loop body: both endpoints, then `ADDONEEDGE(g, a, b, m)`. -/
abbrev edgesLoopBody (st u q rd ib : ident) : statement :=
  numE st u q rd ib dense.id.a 703 714
    (numE st u q rd ib dense.id.b 715 726
      (.Ssequence (addEdgeS dense.id.a dense.id.b) (addEdgeS dense.id.b dense.id.a)))

/-- `nv_read_edges`'s Clight. -/
def edgesBody (st u q rd ib : ident) : statement :=
  unpack st u (.Ssequence (forT dense.id.j (tv dense.id.ne) (edgesLoopBody st u q rd ib))
    (IO.sk (.Sreturn (some (.Ecast packE tlong)))))

theorem edges_body :
    dense.fn.«dense_main:nv_read_edges».fn_body =
      edgesBody dense.id.st dense.id.u dense.id.q dense.id.nv_read dense.id.nv_inbuf := by
  with_unfolding_all rfl

end NautyVerified.Proofs.Harness
