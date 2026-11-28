# Factoring of sparse_main.c's `main` for scripts/factor_clight.py.
import importlib.util, os
_s = importlib.util.spec_from_file_location('m', os.path.join(os.path.dirname(__file__), 'main.py'))
_m = importlib.util.module_from_spec(_s); _s.loader.exec_module(_m)
MACROS = _m.MACROS
PIECES = [
  ('colourLoop', 53), ('sgInit', 77), ('cgInit', 113), ('degLoop', 173), ('edgeLoop', 219),
  ('cellLoop', 243), ('endLoop', 287), ('labOut', 339), ('orbOut', 361), ('rowInner', 398),
  ('rowOut', 383),
]
TOP = 'body'
