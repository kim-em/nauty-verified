# Factoring of nausparse.c's `refine_sg_pure` for scripts/factor_clight.py.
MACROS = [
  ('sk', ['s'], '(.Ssequence .Sskip ?s)'),
  ('tv', ['x'], '(.Etempvar ?x tint)'),
  ('pv', ['x'], '(.Etempvar ?x (tptr tulong))'),
  ('pi', ['x'], '(.Etempvar ?x (tptr tint))'),
  ('ix', ['p', 'a'], '(.Ederef (.Ebinop .Oadd (pi ?p) ?a (tptr tint)) tint)'),
  ('sx', ['p', 'a'], '(.Ederef (.Ebinop .Oadd (.Etempvar ?p (tptr tshort)) ?a (tptr tshort)) tshort)'),
  ('wx', ['p', 'a'], '(.Ederef (.Ebinop .Oadd (pv ?p) ?a (tptr tulong)) tulong)'),
  ('fld', ['f', 't'],
   '(.Efield (.Ederef (.Etempvar id.«a» (tptr (Tstruct id.«nv_sg» noattr))) (Tstruct id.«nv_sg» noattr)) ?f ?t)'),
  ('mashS', ['e'],
   '(.Sset id.«longcode» (.Ebinop .Oand (.Ebinop .Oadd (.Ebinop .Oxor (.Etempvar id.«longcode» tlong) (ci 27421 tint) tlong) ?e tlong) (ci 32767 tint) tlong))'),
  ('nvBit', ['a'],
   '(.Ebinop .Oshr (.Ebinop .Oshl (.Ecast (ci 1 tint) tulong) (.Ebinop .Osub (ci 64 tint) (ci 1 tint) tint) tulong) (.Ebinop .Oand ?a (ci 63 tint) tint) tulong)'),
  ('aword', ['a'],
   '(.Ederef (.Ebinop .Oadd (pv id.«active») (.Ebinop .Oshr ?a (ci 6 tint) tint) (tptr tulong)) tulong)'),
  ('addA', ['a'], '(sk (.Sassign (aword ?a) (.Ebinop .Oor (aword ?a) (nvBit ?a) tulong)))'),
  ('isA', ['a'], '(.Ebinop .One (.Ebinop .Oand (aword ?a) (nvBit ?a) tulong) (ci 0 tint) tint)'),
  ('incr', ['i'], '(sk (.Sset ?i (.Ebinop .Oadd (tv ?i) (ci 1 tint) tint)))'),
]
PIECES = [
  ('startsLoop', 97), ('startRunLoop', 118), ('mainLoop', 134), ('firstLoop', 152),
  ('clear1Loop', 230), ('clear2Loop', 268), ('trivHitsLoop', 297), ('cellHitsLoop', 342),
  ('rowHitsLoop', 355), ('zeroLoop', 393), ('shellStartLoop', 428), ('shellPassesLoop', 440),
  ('shellPassLoop', 451), ('shellShiftLoop', 467), ('trivDivLoop', 506), ('trivScanLoop', 534),
  ('trivBackLoop', 574), ('ntDivLoop', 677), ('sameRunLoop', 701), ('divScanLoop', 737),
  ('cstLoop', 870), ('sortLoop', 950), ('insSortLoop', 978), ('insShiftLoop', 998),
  ('partLoop', 1374), ('scanLLoop', 1380), ('scanRLoop', 1418), ('swapLoop1', 1506),
  ('swapLoop2', 1560), ('fragsLoop', 1694), ('fragRunLoop', 1738),
  ('stepS', 147), ('selS', 174), ('reset1S', 218), ('reset2S', 256), ('hitsS', 254), ('trivHitsS', 255), ('shellS', 424), ('divS', 501),
  ('trivCellS', 513), ('ntCellS', 684), ('extraS', 925), ('partStepS', 1027), ('bigFixS', 1786),
]
TOP = 'body'
