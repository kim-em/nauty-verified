# Factoring of sparse_main.c's `main` for scripts/factor_clight.py.
import importlib.util, os
_s = importlib.util.spec_from_file_location('m', os.path.join(os.path.dirname(__file__), 'main.py'))
_m = importlib.util.module_from_spec(_s); _s.loader.exec_module(_m)
MACROS = _m.MACROS
PIECES = [
  ('maxLoop', 65), ('sgInit', 83), ('cgInit', 119), ('degLoop', 185),
  ('cellLoop', 235), ('endLoop', 279), ('rowOut', 361),
]
TOP = 'body'
