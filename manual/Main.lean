import VersoManual
import NautyVerifiedManual
import NautyVerifiedManual.Theme

open Verso.Genre Manual

/-- Multi-page HTML only, one page per chapter. -/
def config : RenderConfig where
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 1
  extraHead := NautyVerifiedManual.Theme.head

/--
Renders the manual to static HTML: `lake env lean --run manual/Main.lean --output _out`.
The site lands in `_out/html-multi`.
-/
def main := manualMain (%doc NautyVerifiedManual) (config := config)
