import NautyVerified.Source.Link
import NautyVerified.Source.DenseKeys
import NautyVerified.Source.Nauty
import NautyVerified.Source.Nautil
import NautyVerified.Source.Schreier
import NautyVerified.Source.Naurng
import NautyVerified.Source.Zalloc
import NautyVerified.Source.NvIo
import NautyVerified.Source.Nausparse
import NautyVerified.Source.SparseMain

/-! # The sparse harness, linked: `sparse_main.c`, nauty's sparse sources, `zalloc.c` and `nv_io.c`

Numbered extending `denseStock`, the dense program's stock identifier table (see `c_link`), so the units both programs link
(`nauty.c`, `nautil.c`, `schreier.c`, `naurng.c`, `zalloc.c`) have the same
Clight in both: `sparse.fn.<f> = dense.fn.<f>` for each of their functions
(`Source/Shared.lean`). -/

namespace NautyVerified.Source

c_link sparse := sparse_main nauty nautil nausparse schreier naurng zalloc nv_io extending denseStock

end NautyVerified.Source
