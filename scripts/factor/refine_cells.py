# Factoring of naugraph.c's `refine_cells` for scripts/factor_clight.py.
MACROS = [
  ('sk', ['s'], '(.Ssequence .Sskip ?s)'),
  ('tv', ['x'], '(.Etempvar ?x tint)'),
  ('pv', ['x'], '(.Etempvar ?x (tptr tulong))'),
  ('pi', ['x'], '(.Etempvar ?x (tptr tint))'),
  ('ix', ['p', 'a'], '(.Ederef (.Ebinop .Oadd (pi ?p) ?a (tptr tint)) tint)'),
  ('fld', ['f', 't'],
   '(.Efield (.Ederef (.Etempvar id.«a» (tptr (Tstruct id.«nv_cells» noattr))) (Tstruct id.«nv_cells» noattr)) ?f ?t)'),
  ('mashS', ['e'],
   '(.Sset id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor (.Etempvar id.«longcode» tlong) (ci 27421 tint) tlong) ?e tlong) (ci 32767 tint) tlong))'),
  ('nvBit', ['a'],
   '(.Ebinop .Oshr (.Ebinop .Oshl (.Ecast (ci 1 tint) tulong) (.Ebinop .Osub (ci 64 tint) (ci 1 tint) tint) tulong) (.Ebinop .Oand ?a (ci 63 tint) tint) tulong)'),
  ('aword', ['a'],
   '(.Ederef (.Ebinop .Oadd (pv id.«active») (.Ebinop .Oshr ?a (ci 6 tint) tint) (tptr tulong)) tulong)'),
  ('incr', ['i'], '(sk (.Sset ?i (.Ebinop .Oadd (tv ?i) (ci 1 tint) tint)))'),
  ('endLoop', ['y'],
   '(.Sloop (.Ssequence (sk (.Sifthenelse (.Ebinop .Ogt (ix id.«ptn» (tv ?y)) (tv id.«level») tint) .Sskip .Sbreak)) .Sskip) (incr ?y))'),
]
PIECES = [
  ('cellsLoop', 82), ('cellBody', 111), ('membersLoop', 124), ('member', 131),
  ('popLoop', 148), ('popBody', 159), ('splitS', 203), ('zeroLoop', 226), ('fillLoop', 244),
  ('scanLoop', 270), ('scanGroup', 280), ('placeLoop', 348), ('copyLoop', 370), ('fixS', 386),
  ('tailS', 395), ('relinkLoop', 407),
]
TOP = 'body'
