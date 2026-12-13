import sys
from pathlib import Path
R=Path('/local/home/kmorrsn/nauty-verified.worktrees/opt-track2')
sys.path.insert(0,str(R/'experiments/optimization'))
import c_guard
from c_source import sparse_candidate_source
w=R/'.lake/tmp/rg'
c_guard.regenerate(w, (R/'.lake/CompCert').resolve(), [R/'.lake/guard-headers'], False, units_list=["nausparse"], rewrites={"nausparse": sparse_candidate_source})
