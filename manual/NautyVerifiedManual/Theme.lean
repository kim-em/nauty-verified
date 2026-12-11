import VersoManual

/-!
Site-wide visual theme for the `NautyVerifiedManual` Verso site.

The theme layers navy-and-amber accents over the default Verso stylesheet:
navy (`#23476b`) for structure (headings, ToC, header bar) and amber
(`#d9822b`) for interaction (links on hover, current ToC entry, prev/next).
It is injected as a single `<style>` element into every page's `<head>` via
`config.extraHead` (see `Main.lean`); nothing here depends on the document
content, so it applies uniformly across the whole site.

The stylesheet follows the hex manual's theme, with its own palette.
-/

namespace NautyVerifiedManual.Theme

/-- The CSS for the site-wide theme, injected verbatim into each page's `<head>`. -/
def css : String :=
"/* === nauty-verified manual: custom theme === */
/* Green and orange accents over the default Verso theme */

:root {
  /* Headings */
  --verso-structure-color: #23476b;

  /* TOC sidebar */
  --verso-toc-background-color: #eff4f9;

  /* Selection highlight */
  --verso-selected-color: #fdebd3;

  /* Code syntax highlighting */
  --verso-code-keyword-color: #23476b;
  --verso-code-const-color: #3d4a5a;
}

/* ===== Header bar ===== */
header {
  background: linear-gradient(135deg, #23476b 0%, #2f5d8a 100%) !important;
  box-shadow: 0 2px 8px rgba(35, 71, 107, 0.3) !important;
}
.header-title, .header-title h1 {
  color: white !important;
}

/* ===== Section headings ===== */
h1, h2, h3 {
  color: #23476b;
}

/* Keep figures within the reading column on narrow screens. */
main img {
  max-width: 100%;
  height: auto;
}

/* ===== Links ===== */
a {
  color: #2f6f9f;
}
a:hover {
  color: #d9822b;
}

/* ===== TOC sidebar ===== */
#toc .split-toc .title a {
  color: #23476b;
}
#toc .split-toc .title .current a {
  color: #d9822b;
  font-weight: bold;
}

/* ===== Prev/next navigation ===== */
.prev-next-buttons a {
  color: #d9822b !important;
  font-weight: 600;
}
.prev-next-buttons a:hover {
  color: #b86a1d !important;
}
.prev-next-buttons .arrow {
  color: #d9822b;
}

/* ===== Definition / Theorem / Lemma boxes ===== */

/* Definitions: green accent */
section:has(> h2[id*='Definition']) {
  background: #f5f8fb;
  border-left: 4px solid #23476b;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Definition']) > h2 {
  margin-top: 0.3rem;
}

/* Theorems and Propositions: orange accent */
section:has(> h2[id*='Theorem']),
section:has(> h2[id*='Proposition']) {
  background: #fdf6ee;
  border-left: 4px solid #d9822b;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Theorem']) > h2,
section:has(> h2[id*='Proposition']) > h2 {
  margin-top: 0.3rem;
  color: #a85d12;
}

/* Lemmas and Corollaries: muted green accent */
section:has(> h2[id*='Lemma']),
section:has(> h2[id*='Corollary']) {
  background: #f5f8fb;
  border-left: 4px solid #7fa3c4;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Lemma']) > h2,
section:has(> h2[id*='Corollary']) > h2 {
  margin-top: 0.3rem;
}

/* Examples: warm neutral accent */
section:has(> h2[id*='Example']) {
  background: #faf9f6;
  border-left: 4px solid #c9b99a;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Example']) > h2 {
  margin-top: 0.3rem;
  color: #8a7a5a;
}

/* Remarks: subtle grey */
section:has(> h2[id*='Remark']) {
  background: #f8f8f8;
  border-left: 4px solid #b0b0b0;
  padding: 0.8rem 1.2rem;
  margin: 1.5rem 0;
  border-radius: 0 6px 6px 0;
}
section:has(> h2[id*='Remark']) > h2 {
  margin-top: 0.3rem;
  color: #666;
}

/* ===== Lean code blocks: more separation from prose ===== */
code.hl.lean.block {
  background: #f7f9fc !important;
  border-left: 3px solid #2f6f9f;
  padding: 0.75rem 1rem !important;
  border-radius: 4px;
  display: block;
  margin: 1.5rem 0;
  box-shadow: 0 1px 3px rgba(0,0,0,0.06);
  font-size: 0.88em;
  text-align: left;
  overflow-x: auto;
}

/* Plain code blocks (C sources, shell commands) */
main pre:not(.hl) {
  background: #f7f9fc;
  border-left: 3px solid #b9cde0;
  padding: 0.75rem 1rem;
  border-radius: 4px;
  margin: 1.5rem 0;
  font-size: 0.88em;
  overflow-x: auto;
}

/* Doc comments in code blocks */
.doc-comment.token {
  color: #2f6f9f !important;
}

/* ===== Display math breathing room ===== */
code.math.display {
  display: block;
  margin: 1.2rem 0;
}

/* ===== QED symbol: right-aligned ===== */
.qed-square {
  float: right;
  margin-left: 1em;
}

/* ===== Inline code ===== */
code.math.inline, code.math.display {
  color: #3a3a3a;
}

/* ===== Permalink widget ===== */
.permalink-widget a {
  color: #b9cde0 !important;
}
.permalink-widget a:hover {
  color: #d9822b !important;
}

/* ===== Search box ===== */
input[type='search'] {
  border-color: #b9cde0 !important;
}
input[type='search']:focus {
  border-color: #2f6f9f !important;
  outline-color: #2f6f9f;
}

/* ===== Home page title section ===== */
/* Verso places the front matter's prose inside .titlepage, so only the
   title and author line are centred. */
.titlepage {
  text-align: left;
  padding: 2rem 0 1.5rem;
  margin-bottom: 1.5rem;
  border-bottom: 2px solid #e6edf4;
}
.titlepage h1 {
  text-align: center;
  font-size: 2.4rem;
  letter-spacing: -0.02em;
  margin-bottom: 0.3rem;
}
.titlepage .authors {
  text-align: center;
  font-size: 1.15rem;
  color: #666;
  margin-bottom: 1.2rem;
}
.titlepage p {
  color: #333;
  line-height: 1.6;
}

/* The front page describes each chapter itself, so hide the generated
   contents list that follows it. */
.titlepage + section:has(> ol.section-toc) {
  display: none;
}

/* ===== Docstring blocks: distinguish declaration kinds ===== */
/* Verso renders each 'pull the signature and docstring from the code' block as
   a .namedocs box with a .label pill naming the kind ('def', 'theorem',
   'structure', 'type class'). CSS cannot select on that text, so Theme.js tags
   each box with a namedocs--<kind> class; the rules below colour the accent
   stripe and the label pill from that class. */

.namedocs--def {
  border-left: 4px solid #2f6f9f;
  background: #f5f8fb;
}
.namedocs--def > .label {
  background: #23476b;
  border-color: #23476b;
  color: #fff;
}

.namedocs--theorem {
  border-left: 4px solid #d9822b;
  background: #fdf6ee;
}
.namedocs--theorem > .label {
  background: #a85d12;
  border-color: #a85d12;
  color: #fff;
}

.namedocs--structure {
  border-left: 4px solid #7fa3c4;
  background: #f5f8fb;
}
.namedocs--structure > .label {
  background: #7fa3c4;
  border-color: #7fa3c4;
  color: #fff;
}

.namedocs--type-class {
  border-left: 4px solid #b08cc0;
  background: #faf8fc;
}
.namedocs--type-class > .label {
  background: #8a6a9a;
  border-color: #8a6a9a;
  color: #fff;
}
"

/-- Client-side script that tags each docstring box with a `namedocs--<kind>`
class read from its `.label` pill (`def`, `theorem`, `structure`, `type class`),
so the CSS above can colour defs and theorems differently. Pure CSS cannot do
this because the kind lives only in the label's text. -/
def js : String :=
"(function () {
  function tagKinds() {
    document.querySelectorAll('.namedocs').forEach(function (box) {
      var label = box.querySelector(':scope > .label');
      if (!label) return;
      var kind = label.textContent.trim().toLowerCase().split(' ').join('-');
      if (kind) box.classList.add('namedocs--' + kind);
    });
  }
  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', tagKinds);
  } else {
    tagKinds();
  }
})();
"

open Verso.Output in
/-- The theme's `<head>` contributions for `config.extraHead`: the stylesheet
plus the kind-tagging script. `escape := false` keeps CSS combinators like `>`
and `:has(...)` (and the script's `<`-free source) intact. -/
def head : Array Html :=
  #[.tag "style" #[] (.text false css),
    .tag "script" #[] (.text false js)]

end NautyVerifiedManual.Theme
