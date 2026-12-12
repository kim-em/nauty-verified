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
]
PIECES = [
  ('cellsLoop', 74), ('cellEnd', 86), ('cellBody', 103), ('membersLoop', 116), ('member', 123),
  ('popLoop', 140), ('popBody', 151), ('split', 195), ('zeroLoop', 210), ('fillLoop', 228),
  ('scanLoop', 254), ('scanGroup', 264), ('placeLoop', 328), ('copyLoop', 350), ('fix', 365),
]
TOP = 'body'
