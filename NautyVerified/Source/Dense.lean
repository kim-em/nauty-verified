import NautyVerified.Source.Link
import NautyVerified.Source.Nauty
import NautyVerified.Source.Nautil
import NautyVerified.Source.Naugraph
import NautyVerified.Source.Schreier
import NautyVerified.Source.Naurng
import NautyVerified.Source.DenseMain
import NautyVerified.Source.Zalloc
import NautyVerified.Source.DenseKeys

/-! # The dense harness, linked: `dense_main.c`, nauty's dense sources and `zalloc.c`

Numbered extending the stock identifier table `denseStock` (`Source/DenseKeys.lean`),
so a C candidate that changes a unit keeps every stock identifier and the
first SimplExpr temporary; on the stock sources this is the stock link. -/

namespace NautyVerified.Source

c_link dense := dense_main nauty nautil naugraph schreier naurng zalloc extending denseStock

end NautyVerified.Source
