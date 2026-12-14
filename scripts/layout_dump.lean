import NautyVerified.Source.Dense
import NautyVerified.Source.Sparse

/-! Untrusted tooling for `scripts/build_gcc.py`: print CompCert's layout of every composite
of every translation unit, from the composite environment of the unit's `Csyntax`
program (the one the proofs are about). One line per composite,
`C unit id sizeof alignof`, and per member, `F unit id member offset` with `full` or
`bits pos width` for a bitfield. Identifiers are the frontend's, as in `c/csyntax/<unit>.json`. -/

open CompCert4Lean CompCert4Lean.Cfrontend.Ctypes CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

def memberId : member → Common.AST.ident
  | .Member_plain id _ => id
  | .Member_bitfield id _ _ _ _ _ => id

def dump (u : String) (p : Cfrontend.Csyntax.program) : IO Unit := do
  for d in p.prog_types do
    let .Composite id _ _ _ := d
    match PTree.get id p.prog_comp_env with
    | none => IO.println s!"MISSING {u} {posToNat id}"
    | some co =>
      IO.println s!"C {u} {posToNat id} {intOfZ co.co_sizeof} {intOfZ co.co_alignof}"
      let ms : List member := co.co_members
      for m in ms do
        match memberId m with
        | fid =>
          match field_offset p.prog_comp_env fid co.co_members with
          | .OK (ofs, .Full) => IO.println s!"F {u} {posToNat id} {posToNat fid} {intOfZ ofs} full"
          | .OK (ofs, .Bits _ _ pos w) =>
            IO.println s!"F {u} {posToNat id} {posToNat fid} {intOfZ ofs} bits {intOfZ pos} {intOfZ w}"
          | .Error _ => IO.println s!"ERROR {u} {posToNat id} {posToNat fid}"

open NautyVerified.Source in
def main : IO Unit := do
  dump "nauty" nauty.program
  dump "nautil" nautil.program
  dump "naugraph" naugraph.program
  dump "nausparse" nausparse.program
  dump "schreier" schreier.program
  dump "naurng" naurng.program
  dump "dense_main" dense_main.program
  dump "sparse_main" sparse_main.program
  dump "zalloc" zalloc.program
  dump "nv_io" nv_io.program
