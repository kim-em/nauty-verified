# Factoring of dense_main.c's `main` for scripts/factor_clight.py.
MACROS = [
  ('sk', ['s'], '(.Ssequence .Sskip ?s)'),
  ('tv', ['x'], '(.Etempvar ?x tint)'),
  ('pi', ['x'], '(.Etempvar ?x (tptr tint))'),
  ('pl', ['x'], '(.Etempvar ?x (tptr tulong))'),
  ('ix', ['p', 'a'], '(.Ederef (.Ebinop .Oadd (pi ?p) ?a (tptr tint)) tint)'),
  ('rdc', ['t', 'a'], '(.Scall (some ?t) (.Evar id.«nv_read» (tfun [tlong] tlong)) [?a])'),
  ('rdst', ['t'], '(.Ssequence (sk (rdc ?t (.Etempvar id.«st» tlong))) (.Sset id.«st» (.Etempvar ?t tlong)))'),
  ('putc', ['t', 'a', 'b'], '(.Scall (some ?t) (.Evar id.«nv_put» (tfun [tint, tlong] tint)) [?a, ?b])'),
  ('putop', ['t', 'b'], '(.Ssequence (sk (putc ?t (tv id.«op») ?b)) (.Sset id.«op» (.Etempvar ?t tint)))'),
  ('putints', ['t', 'p'], '(.Ssequence (sk (.Scall (some ?t) (.Evar id.«nv_put_ints» (tfun [tint, (tptr tint), tlong] tint)) [(tv id.«op»), (pi ?p), (tv id.«n»)])) (.Sset id.«op» (.Etempvar ?t tint)))'),
  ('flush', ['a'], '(.Scall none (.Evar id.«nv_flush» (tfun [tint] Tvoid)) [?a])'),
  ('za', ['t', 'e'], '(.Scall (some ?t) (.Evar id.«nauty_zalloc» (tfun [tulong] (tptr Tvoid))) [?e])'),
]
PIECES = [
  ('colourLoop', 81), ('emptyG', 109), ('edgeLoop', 133), ('cellLoop', 179), ('endLoop', 223),
  ('cgOut', 305),
  ('tInput', 66), ('tPart', 170), ('tOpts', 246), ('tCall', 262), ('tOut', 266), ('tStats', 320),
]
TOP = 'body'
