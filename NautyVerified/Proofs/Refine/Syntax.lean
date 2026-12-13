import NautyVerified.Proofs.Set.Bit
import NautyVerified.Proofs.Alloc.Dyn

/-!
# `refine`, factored

The Clight of nauty's general `refine` (naugraph.c, `MAXM != 1`), in named
pieces; `body_eq` pins it to `dense.body.refine`. The pieces were cut out of
the printed body by `scripts/factor_clight.py` with `scripts/factor/refine.py`.

- `guard`: `*numcells < n` and the choice of `split1` (the hint, else the
  next active position after it, else the least active position);
- `step`: `DELELEMENT(active, split1)`, `split2`, the code, then `trivial` or
  `nontrivial`;
- `trivial`: the stores of `refine_trivial`'s arguments into the static struct `nv_triv_arg`
  (`trivArgs`), `active`'s words stored back to themselves, and the call of `refine_trivial`,
  the pass over all cells for a singleton splitter, outlined (`trivCall`);
- `nontrivial`: the splitter's vertex set (`fillWS`), its word window and
  code, then the call of `refine_cells` on the static struct `nv_cells_arg`
  (`cellsArgs`, `cellsCall`), the pass over all cells, outlined. `nv_cells_arg` and
  `nv_triv_arg` are the members of one static union `nv_arg`;
- `zeroThen`: the zeroing of `count`, `workperm` and `bucket` on entry;
- `buildList`: then the list of nonsingleton cells in `count` (`linkLoopG`);
- `copyLoop`: `lab[i] = workperm[i]` over a cell, used by the generic cell pass
  that `refine1` keeps inline;
- `finish`: the final code.
-/

namespace NautyVerified.Proofs.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Cfrontend.Ctypes
open NautyVerified.Source
open NautyVerified.Proofs.Set (sk pv setWord bitOf isElement addElementB delElementB)
open NautyVerified.Proofs.Alloc (dynalloc1)

abbrev tv (x : Common.AST.ident) : expr := .Etempvar x tint
abbrev pi (x : Common.AST.ident) : expr := .Etempvar x (tptr tint)

/-- `p[a]` for an `int *` temporary `p`. -/
abbrev ix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (pi p) a (tptr tint)) tint

/-- `p[a]` for an `int *` global `p`. -/
abbrev gix (p : Common.AST.ident) (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar p (tptr tint)) a (tptr tint)) tint

/-- `longcode = MASH(longcode, e)`. -/
abbrev mash (e : expr) : statement :=
  .Sset dense.id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor
    (.Etempvar dense.id.«longcode» tlong) (ci 27421 tint) tlong) e tlong) (ci 32767 tint) tlong)

/-- `for (x = y; ptn[x] > level; ++x) {}` -/
abbrev scanEnd (x y : Common.AST.ident) : statement :=
  .Ssequence (sk (.Sset x (tv y)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Ogt (ix dense.id.«ptn» (tv x)) (tv dense.id.«level») tint)
          .Sskip .Sbreak))
        .Sskip)
      (sk (.Sset x (.Ebinop .Oadd (tv x) (ci 1 tint) tint))))

/-- `posp[i] = v`: the end of the cell starting at `i`, kept in `bucket`'s upper half. -/
abbrev pospStore (i v : expr) : statement := .Sassign (ix dense.id.«posp» i) v

/-- `y = posp[x]`: the end of the cell starting at `x`. -/
abbrev pospLoad (y x : Common.AST.ident) : statement := .Sset y (ix dense.id.«posp» (tv x))

/-- `bucket + (n + 2)`. -/
abbrev pospE : expr :=
  .Ebinop .Oadd (.Evar dense.id.«naugraph:bucket» (tptr tint))
    (.Ebinop .Oadd (tv dense.id.«n») (ci 2 tint) tint) (tptr tint)

/-- `bytecount[x >> k & 0xFF]`. -/
abbrev byteAt (k : Int) : expr :=
  .Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:bytecount» (tarray tint 256))
    (.Ebinop .Oand (.Ebinop .Oshr (.Etempvar dense.id.«x» tulong) (ci k tint) tulong)
      (ci 255 tint) tulong) (tptr tint)) tint

/-- `bytecount[x & 0xFF]`. -/
abbrev byte0 : expr :=
  .Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:bytecount» (tarray tint 256))
    (.Ebinop .Oand (.Etempvar dense.id.«x» tulong) (ci 255 tint) tulong) (tptr tint)) tint

/-- `POPCOUNT(x)` from the `bytecount` table. -/
abbrev popcount : expr :=
  .Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd (.Ebinop .Oadd
    (.Ebinop .Oadd (byteAt 56) (byteAt 48) tint) (byteAt 40) tint) (byteAt 32) tint)
    (byteAt 24) tint) (byteAt 16) tint) (byteAt 8) tint) byte0 tint

/-- `for (c1 = w; --c1 >= 0;) if ((x = *set1++ & *set2++) != 0) cnt += POPCOUNT(x);`
over `w` words, with SimplExpr's temporaries `a b c d`. -/
abbrev popLoopG (w a b c d : Common.AST.ident) : statement :=
  .Ssequence (sk (.Sset dense.id.«c1» (tv w)))
    (.Sloop
      (.Ssequence
        (.Ssequence
          (.Ssequence (sk (.Sset a (.Ecast (.Ebinop .Osub (tv dense.id.«c1») (ci 1 tint) tint) tint)))
            (.Sset dense.id.«c1» (tv a)))
          (.Sifthenelse (.Ebinop .Oge (tv a) (ci 0 tint) tint) .Sskip .Sbreak))
        (.Ssequence
          (.Ssequence
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk (.Sset b (pv dense.id.«set1»)))
                    (.Sset dense.id.«set1» (.Ebinop .Oadd (pv b) (ci 1 tint) (tptr tulong))))
                  (.Sset c (pv dense.id.«set2»)))
                (.Sset dense.id.«set2» (.Ebinop .Oadd (pv c) (ci 1 tint) (tptr tulong))))
              (.Sset d (.Ecast (.Ebinop .Oand (.Ederef (pv b) tulong) (.Ederef (pv c) tulong) tulong)
                tulong)))
            (.Sset dense.id.«x» (.Etempvar d tulong)))
          (.Sifthenelse (.Ebinop .One (.Etempvar d tulong) (ci 0 tint) tint)
            (sk (.Sset dense.id.«cnt» (.Ebinop .Oadd (tv dense.id.«cnt») popcount tint))) .Sskip)))
      .Sskip)

/-- The word loop over all `m` words of a set. -/
abbrev popLoop (a b c d : Common.AST.ident) : statement := popLoopG dense.id.«m» a b c d

/-- `p + wlo`: the first word of the splitter's window. -/
abbrev winPtr (p : expr) : expr := .Ebinop .Oadd p (tv dense.id.«wlo») (tptr tulong)

/-- `workset[e] == 0`. -/
abbrev wsZero (e : expr) : expr :=
  .Ebinop .Oeq (.Ederef (.Ebinop .Oadd (.Evar dense.id.«naugraph:workset» (tptr tulong)) e (tptr tulong)) tulong)
    (ci 0 tint) tint

/-- `for (wlo = 0; workset[wlo] == 0; ++wlo) {}` -/
abbrev scanLo : statement :=
  .Ssequence (sk (.Sset dense.id.«wlo» (ci 0 tint)))
    (.Sloop (.Ssequence (sk (.Sifthenelse (wsZero (tv dense.id.«wlo»)) .Sskip .Sbreak)) .Sskip)
      (sk (.Sset dense.id.«wlo» (.Ebinop .Oadd (tv dense.id.«wlo») (ci 1 tint) tint))))

/-- `for (wn = m; workset[wn-1] == 0; --wn) {}` -/
abbrev scanHi : statement :=
  .Ssequence (sk (.Sset dense.id.«wn» (tv dense.id.«m»)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (wsZero (.Ebinop .Osub (tv dense.id.«wn») (ci 1 tint) tint)) .Sskip .Sbreak))
        .Sskip)
      (sk (.Sset dense.id.«wn» (.Ebinop .Osub (tv dense.id.«wn») (ci 1 tint) tint))))

/-- The splitter's word window `[wlo, wlo + wn)`, then `rest`:
`for (wlo = 0; …) {} for (wn = m; …) {} wn -= wlo;` -/
abbrev windowThen (rest : statement) : statement :=
  .Ssequence scanLo
    (.Ssequence scanHi
      (.Ssequence (sk (.Sset dense.id.«wn» (.Ebinop .Osub (tv dense.id.«wn») (tv dense.id.«wlo») tint))) rest))

abbrev guard : statement :=
  (.Ssequence
    (sk
      (.Sifthenelse
        (.Ebinop .Olt (.Ederef (pi dense.id.«numcells») tint) (tv dense.id.«n») tint)
        (.Ssequence
          (.Ssequence
            (sk (.Sset dense.id.«split1» (tv dense.id.«hint»)))
            (.Sifthenelse
              (isElement dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«split1»))
              (.Sset (idOf 710) (ci 1 tint))
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk
                      (.Scall
                        (some (idOf 711))
                        (.Evar dense.id.«nextelement» (tfun [(tptr tulong), tint, tint] tint))
                        [(pv dense.id.«active»), (tv dense.id.«m»), (tv dense.id.«split1»)]))
                    (.Sset (idOf 712) (.Ecast (tv (idOf 711)) tint)))
                  (.Sset dense.id.«split1» (tv (idOf 712))))
                (.Sset (idOf 710) (.Ecast (.Ebinop .Oge (tv (idOf 712)) (ci 0 tint) tint) tbool)))))
          (.Sifthenelse
            (tv (idOf 710))
            (sk (.Sset (idOf 709) (.Ecast (ci 1 tint) tbool)))
            (.Ssequence
              (.Ssequence
                (.Ssequence
                  (.Ssequence
                    (sk
                      (.Scall
                        (some (idOf 713))
                        (.Evar dense.id.«nextelement» (tfun [(tptr tulong), tint, tint] tint))
                        [(pv dense.id.«active»), (tv dense.id.«m»), (.Eunop .Oneg (ci 1 tint) tint)]))
                    (.Sset (idOf 714) (.Ecast (tv (idOf 713)) tint)))
                  (.Sset dense.id.«split1» (tv (idOf 714))))
                (.Sset (idOf 709) (.Ecast (.Ebinop .Oge (tv (idOf 714)) (ci 0 tint) tint) tbool)))
              (.Sset (idOf 709) (.Ecast (tv (idOf 709)) tbool)))))
        (.Sset (idOf 709) (ci 0 tint))))
    (.Sifthenelse (tv (idOf 709)) .Sskip .Sbreak))

abbrev fillWS : statement :=
  (.Ssequence
    (sk (.Sset dense.id.«i» (tv dense.id.«split1»)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«split2») tint) .Sskip .Sbreak))
        (sk
          (.Sassign
            (.Ederef
              (.Ebinop .Oadd
                (.Evar dense.id.«naugraph:workset» (tptr tulong))
                (.Ebinop .Oshr (ix dense.id.«lab» (tv dense.id.«i»)) (ci 6 tint) tint)
                (tptr tulong))
              tulong)
            (.Ebinop .Oor
              (.Ederef
                (.Ebinop .Oadd
                  (.Evar dense.id.«naugraph:workset» (tptr tulong))
                  (.Ebinop .Oshr (ix dense.id.«lab» (tv dense.id.«i»)) (ci 6 tint) tint)
                  (tptr tulong))
                tulong)
              (bitOf dense.id.«naugraph:bit» (ix dense.id.«lab» (tv dense.id.«i»)))
              tulong))))
      (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint)))))

abbrev copyLoop : statement :=
  (.Sloop
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .Ole (tv dense.id.«i») (tv dense.id.«cell2») tint) .Sskip .Sbreak))
      (sk (.Sassign (ix dense.id.«lab» (tv dense.id.«i»)) (gix dense.id.«naugraph:workperm» (tv dense.id.«i»)))))
    (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))


/-- `count[i] = v;` -/
abbrev cntStore (i v : expr) : statement := .Sassign (ix dense.id.«count» i) v

/-- The walk over the cells of `[x, …)` while `cond` that links each nonsingleton cell
other than the one starting at `base` after `prev`, with successor `nxt`: `refine`'s entry
builds the list with it, and the nontrivial pass re-links a split cell's fragments. -/
abbrev linkLoopG (x y : Common.AST.ident) (hd : statement → statement) (cond base nxt : expr) :
    statement :=
  .Sloop
    (.Ssequence (sk (.Sifthenelse cond .Sskip .Sbreak))
      (hd
        (sk (.Sifthenelse (.Ebinop .One (tv x) (tv y) tint)
          (sk (.Sifthenelse (.Ebinop .One (tv x) base tint)
            (.Ssequence (sk (cntStore (tv x) nxt))
              (.Ssequence (sk (cntStore (tv dense.id.«prev») (tv x)))
                (sk (.Sset dense.id.«prev» (tv x)))))
            .Sskip))
          .Sskip))))
    (sk (.Sset x (.Ebinop .Oadd (tv y) (ci 1 tint) tint)))

/-- The entry's walk finds each cell's end by scanning `ptn` and records it in `posp`. -/
abbrev entryHd (x y : Common.AST.ident) (r : statement) : statement :=
  .Ssequence (scanEnd y x) (.Ssequence (sk (pospStore (tv x) (tv y))) r)

/-- The re-link walk reads each fragment's end from `posp`. -/
abbrev relinkHd (x y : Common.AST.ident) (r : statement) : statement :=
  .Ssequence (sk (pospLoad y x)) r

/-- A singleton listed cell: unlink it unless it is cell `0`, and go on. -/
abbrev pruneG : statement :=
  sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«cell1») (tv dense.id.«cell2») tint)
    (.Ssequence
      (sk (.Sifthenelse (.Ebinop .One (tv dense.id.«cell1») (ci 0 tint) tint)
        (sk (cntStore (tv dense.id.«prev») (tv dense.id.«next»)))
        .Sskip))
      .Scontinue)
    .Sskip)

/-- `refine`'s entry builds the list. -/
abbrev buildList (rest : statement) : statement :=
  .Ssequence (sk (cntStore (ci 0 tint) (tv dense.id.«n»)))
    (.Ssequence (sk (.Sset dense.id.«prev» (ci 0 tint)))
      (.Ssequence
        (.Ssequence (sk (.Sset dense.id.«cell1» (ci 0 tint)))
          (linkLoopG dense.id.«cell1» dense.id.«cell2» (entryHd dense.id.«cell1» dense.id.«cell2»)
            (.Ebinop .Olt (tv dense.id.«cell1») (tv dense.id.«n») tint) (ci 0 tint) (tv dense.id.«n»)))
        rest))

/-- naugraph.c's static union `nv_arg` of the two argument structs. -/
abbrev argU : expr := .Evar dense.id.«naugraph:nv_arg» (Tunion dense.id.«nv_args» noattr)

/-- `nv_cells_arg`, the union's member `nv_arg.cells`. -/
abbrev cellsArg : expr := .Efield argU dense.id.«cells» (Tstruct dense.id.«nv_cells» noattr)

/-- `nv_triv_arg`, the union's member `nv_arg.triv`. -/
abbrev trivArg : expr := .Efield argU dense.id.«triv» (Tstruct dense.id.«nv_triv» noattr)

/-- `nv_cells_arg.f = e;` -/
abbrev setField (f : Common.AST.ident) (ty : type) (e : expr) : statement :=
  sk (.Sassign (.Efield cellsArg f ty) e)

/-- `nv_triv_arg.f = e;` -/
abbrev setFieldT (f : Common.AST.ident) (ty : type) (e : expr) : statement :=
  sk (.Sassign (.Efield trivArg f ty) e)

/-- The thirteen stores of `refine_trivial`'s arguments into `nv_triv_arg`, then `rest`. -/
abbrev trivArgs (rest : statement) : statement :=
  .Ssequence (setFieldT dense.id.«g» (tptr tulong) (.Etempvar dense.id.«g» (tptr tulong)))
  (.Ssequence (setFieldT dense.id.«lab» (tptr tint) (pi dense.id.«lab»))
  (.Ssequence (setFieldT dense.id.«ptn» (tptr tint) (pi dense.id.«ptn»))
  (.Ssequence (setFieldT dense.id.«numcells» (tptr tint) (pi dense.id.«numcells»))
  (.Ssequence (setFieldT dense.id.«count» (tptr tint) (pi dense.id.«count»))
  (.Ssequence (setFieldT dense.id.«active» (tptr tulong) (pv dense.id.«active»))
  (.Ssequence (setFieldT dense.id.«bucket» (tptr tint) (.Evar dense.id.«naugraph:bucket» (tptr tint)))
  (.Ssequence (setFieldT dense.id.«level» tint (tv dense.id.«level»))
  (.Ssequence (setFieldT dense.id.«m» tint (tv dense.id.«m»))
  (.Ssequence (setFieldT dense.id.«n» tint (tv dense.id.«n»))
  (.Ssequence (setFieldT dense.id.«split1» tint (tv dense.id.«split1»))
  (.Ssequence (setFieldT dense.id.«hint» tint (tv dense.id.«hint»))
  (.Ssequence (setFieldT dense.id.«longcode» tlong (.Etempvar dense.id.«longcode» tlong)) rest))))))))))))

/-- `longcode = refine_trivial(&nv_triv_arg); hint = nv_triv_arg.hint;`, through SimplExpr's
temporary `(idOf 715)`. -/
abbrev trivCall : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Scall (some (idOf 715))
        (.Evar dense.id.«refine_trivial» (tfun [tptr (Tstruct dense.id.«nv_triv» noattr)] tlong))
        [.Eaddrof trivArg (tptr (Tstruct dense.id.«nv_triv» noattr))]))
      (.Sset dense.id.«longcode» (.Etempvar (idOf 715) tlong)))
    (sk (.Sset dense.id.«hint» (.Efield trivArg dense.id.«hint» tint)))

/-- The seventeen stores of `refine_cells`'s arguments into `nv_cells_arg`, then `rest`. -/
abbrev cellsArgs (rest : statement) : statement :=
  .Ssequence (setField dense.id.«g» (tptr tulong) (.Etempvar dense.id.«g» (tptr tulong)))
  (.Ssequence (setField dense.id.«lab» (tptr tint) (pi dense.id.«lab»))
  (.Ssequence (setField dense.id.«ptn» (tptr tint) (pi dense.id.«ptn»))
  (.Ssequence (setField dense.id.«numcells» (tptr tint) (pi dense.id.«numcells»))
  (.Ssequence (setField dense.id.«count» (tptr tint) (pi dense.id.«count»))
  (.Ssequence (setField dense.id.«active» (tptr tulong) (pv dense.id.«active»))
  (.Ssequence (setField dense.id.«workset» (tptr tulong) (.Evar dense.id.«naugraph:workset» (tptr tulong)))
  (.Ssequence (setField dense.id.«bucket» (tptr tint) (.Evar dense.id.«naugraph:bucket» (tptr tint)))
  (.Ssequence (setField dense.id.«workperm» (tptr tint) (.Evar dense.id.«naugraph:workperm» (tptr tint)))
  (.Ssequence (setField dense.id.«level» tint (tv dense.id.«level»))
  (.Ssequence (setField dense.id.«m» tint (tv dense.id.«m»))
  (.Ssequence (setField dense.id.«n» tint (tv dense.id.«n»))
  (.Ssequence (setField dense.id.«wlo» tint (tv dense.id.«wlo»))
  (.Ssequence (setField dense.id.«wn» tint (tv dense.id.«wn»))
  (.Ssequence (setField dense.id.«hint» tint (tv dense.id.«hint»))
  (.Ssequence (setField dense.id.«maxpos» tint (tv dense.id.«maxpos»))
  (.Ssequence (setField dense.id.«longcode» tlong (.Etempvar dense.id.«longcode» tlong)) rest))))))))))))))))

/-- `longcode = refine_cells(&nv_cells_arg); hint = nv_cells_arg.hint;
maxpos = nv_cells_arg.maxpos;`, through SimplExpr's temporary `(idOf 717)`. -/
abbrev cellsCall : statement :=
  .Ssequence
    (.Ssequence
      (sk (.Scall (some (idOf 717))
        (.Evar dense.id.«refine_cells» (tfun [tptr (Tstruct dense.id.«nv_cells» noattr)] tlong))
        [.Eaddrof cellsArg (tptr (Tstruct dense.id.«nv_cells» noattr))]))
      (.Sset dense.id.«longcode» (.Etempvar (idOf 717) tlong)))
    (.Ssequence
      (sk (.Sset dense.id.«hint» (.Efield cellsArg dense.id.«hint» tint)))
      (sk (.Sset dense.id.«maxpos» (.Efield cellsArg dense.id.«maxpos» tint))))

/-- `for (i = 0; i < n; ++i) { count[i] = 0; workperm[i] = 0; bucket[i] = 0; bucket[n+2+i] = 0; }` -/
abbrev zeroLoop : statement :=
  .Ssequence (sk (.Sset dense.id.«i» (ci 0 tint)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«i») (tv dense.id.«n») tint) .Sskip .Sbreak))
        (.Ssequence (sk (.Sassign (ix dense.id.«count» (tv dense.id.«i»)) (ci 0 tint)))
          (.Ssequence (sk (.Sassign (gix dense.id.«naugraph:workperm» (tv dense.id.«i»)) (ci 0 tint)))
            (.Ssequence (sk (.Sassign (gix dense.id.«naugraph:bucket» (tv dense.id.«i»)) (ci 0 tint)))
              (sk (.Sassign (gix dense.id.«naugraph:bucket»
                (.Ebinop .Oadd (.Ebinop .Oadd (tv dense.id.«n») (ci 2 tint) tint) (tv dense.id.«i») tint))
                (ci 0 tint)))))))
      (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))

/-- The zeroing of the work arrays: `zeroLoop; bucket[n] = 0; bucket[n+1] = 0;` then `rest`. -/
abbrev zeroThen (rest : statement) : statement :=
  .Ssequence zeroLoop
    (.Ssequence (sk (.Sassign (gix dense.id.«naugraph:bucket» (tv dense.id.«n»)) (ci 0 tint)))
      (.Ssequence
        (sk (.Sassign (gix dense.id.«naugraph:bucket» (.Ebinop .Oadd (tv dense.id.«n») (ci 1 tint) tint))
          (ci 0 tint)))
        rest))

/-- `active[p]` for refine's `set *` parameter. -/
abbrev aix (a : expr) : expr :=
  .Ederef (.Ebinop .Oadd (.Etempvar dense.id.«active» (tptr tulong)) a (tptr tulong)) tulong

/-- `for (i = 0; i < m; ++i) active[i] = active[i];` -/
abbrev activeLoop : statement :=
  .Ssequence (sk (.Sset dense.id.«i» (ci 0 tint)))
    (.Sloop
      (.Ssequence
        (sk (.Sifthenelse (.Ebinop .Olt (tv dense.id.«i») (tv dense.id.«m») tint) .Sskip .Sbreak))
        (sk (.Sassign (aix (tv dense.id.«i»)) (aix (tv dense.id.«i»)))))
      (sk (.Sset dense.id.«i» (.Ebinop .Oadd (tv dense.id.«i») (ci 1 tint) tint))))

/-- The trivial-splitter pass, outlined: the stores into `nv_triv_arg`, `active`'s words
stored back to themselves, and the call of `refine_trivial` (`trivArgs`, `activeLoop`,
`trivCall`). -/
abbrev trivial : statement := trivArgs (.Ssequence activeLoop trivCall)

abbrev nontrivial : statement :=
  (.Ssequence
    (.Ssequence
      (sk
        (.Sset dense.id.«es_»
          (.Ebinop .Oadd
            (.Ecast (.Evar dense.id.«naugraph:workset» (tptr tulong)) (tptr tulong))
            (tv dense.id.«m»)
            (tptr tulong))))
      (.Sloop
        (.Ssequence
          (sk
            (.Sifthenelse
              (.Ebinop .Ogt
                (pv dense.id.«es_»)
                (.Ecast (.Evar dense.id.«naugraph:workset» (tptr tulong)) (tptr tulong))
                tint)
              .Sskip
              .Sbreak))
          (.Ssequence
            (.Ssequence
              (sk
                (.Sset
                  (idOf 716)
                  (.Ecast (.Ebinop .Osub (pv dense.id.«es_») (ci 1 tint) (tptr tulong)) (tptr tulong))))
              (.Sset dense.id.«es_» (pv (idOf 716))))
            (.Sassign (.Ederef (pv (idOf 716)) tulong) (ci 0 tint))))
        .Sskip))
    (.Ssequence fillWS
      (windowThen
        (.Ssequence
          (sk
            (mash
              (.Ebinop .Oadd (.Ebinop .Osub (tv dense.id.«split2») (tv dense.id.«split1») tint) (ci 1 tint) tint)))
          (cellsArgs (.Ssequence activeLoop cellsCall))))))


abbrev step : statement :=
  (.Ssequence
    (delElementB dense.id.«active» dense.id.«naugraph:bit» (tv dense.id.«split1»))
    (.Ssequence
      (scanEnd dense.id.«split2» dense.id.«split1»)
      (.Ssequence
        (sk (mash (.Ebinop .Oadd (tv dense.id.«split1») (tv dense.id.«split2») tint)))
        (sk (.Sifthenelse (.Ebinop .Oeq (tv dense.id.«split1») (tv dense.id.«split2») tint) trivial nontrivial)))))

abbrev mainLoop : statement :=
  (.Sloop (.Ssequence guard step) .Sskip)

abbrev finish : statement :=
  (.Ssequence
    (sk (mash (.Ederef (pi dense.id.«numcells») tint)))
    (sk
      (.Sassign
        (.Ederef (pi dense.id.«code») tint)
        (.Ecast (.Ebinop .Omod (.Etempvar dense.id.«longcode» tlong) (ci 32767 tint) tlong) tint))))

abbrev body : statement :=
  (.Ssequence
    (dynalloc1 dense.id.«naugraph:workperm_sz» dense.id.«naugraph:workperm» tint
      (tv dense.id.«n»)
      (idOf 703)
      (idOf 704)
      dense.id.«naugraph:__stringlit_3»
      7)
    (.Ssequence
      (dynalloc1 dense.id.«naugraph:workset_sz» dense.id.«naugraph:workset» tulong
        (tv dense.id.«m»)
        (idOf 705)
        (idOf 706)
        dense.id.«naugraph:__stringlit_3»
        7)
      (.Ssequence
        (dynalloc1 dense.id.«naugraph:bucket_sz» dense.id.«naugraph:bucket» tint
          (.Ebinop .Oadd (.Ebinop .Omul (ci 2 tint) (tv dense.id.«n») tint) (ci 2 tint) tint)
          (idOf 707)
          (idOf 708)
          dense.id.«naugraph:__stringlit_3»
          7)
        (zeroThen (.Ssequence (sk (.Sset dense.id.«posp» pospE)) (buildList
          (.Ssequence
            (sk (.Sset dense.id.«longcode» (.Ecast (.Ederef (pi dense.id.«numcells») tint) tlong)))
            (.Ssequence
              (sk (.Sset dense.id.«split1» (.Eunop .Oneg (ci 1 tint) tint)))
              (.Ssequence
                (sk (.Sset dense.id.«hint» (ci 0 tint)))
                (.Ssequence (sk (.Sset dense.id.«maxpos» (ci 0 tint))) (.Ssequence mainLoop finish)))))))))))

kernel_rfl body_eq : dense.body.refine = body

end NautyVerified.Proofs.Refine
